//! Separate module compilation, content-addressed [`ModuleCache`] execution,
//! and verified O(modules) bytecode linking.
//!
//! Each compiled module (including `prelude.kk`, all 16 `std_*.kk` modules,
//! and sibling `.kk` files in a multi-file [`Module`] tree) compiles
//! independently against its dependencies' [`ModuleInterface`]s into a
//! [`CompiledModule`] (`interface` + parameterized `init_lambda: Arc<Lambda>`).
//!
//! At link time, [`link_module_graph`] synthesizes a small, verified root
//! [`Lambda`] that calls each required dependency's `init_lambda` once in
//! topological order (sharing runtime `EffectId`s and top-level `mut` cells
//! across diamond imports within a single execution, while isolating top-level
//! `mut` cells freshly across runs) and passes the initialized export records
//! into the consumer's compiled bytecode.

use crate::{
    common::{
        Data,
        lambda::Lambda,
        opcode::Opcode,
        InferredType, Ty,
        Module, Source, Span, Spanned,
    },
    compat::*,
    compiler::{
        collect_top_level_uses_from_tree, compile_sst, elaborate, hidden_mod_name,
        interface::{
            grammar_rules_cost_capped, grammar_str_cost, CompiledModule,
            ExternalModuleGrammars, ModuleCache, ModuleGrammarSchemas, ModuleId, ModuleInterface,
            PortableModuleShape, DEP_PARAM_PREFIX, MAX_GRAMMAR_SCHEMA_BUDGET,
        },
        sst_contains_decimal, sst_contains_trait_or_impl,
        unify::{ExternalCheckOptions, ExternalDep, ExtractModuleSpec, TypedSideTable},
        Compiler, Desugarer, Expander, HoistMeta, Hoister, Lexer, MacroModule, Parser, Reader,
        Syntax, Unifier,
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        token::TokenTree,
        tree::{Base, Lambda as AstLambda, Pattern, AST, SST},
    },
    prelude::{prelude_source, tokens_std_needs, HOST_GLOBAL_PARAM_PREFIX},
};

/// Describes how a pre-compiled dependency module is exposed inside a consumer
/// unit's lexical scope.
pub(crate) enum DepBindingKind<'a> {
    /// Open referenced top-level value/effect bindings directly into root scope
    /// (`name = __kikko_dep_<tag>.<name>`) and import all types/effects/traits.
    OpenTopLevel {
        /// Span source attached to synthetic rebind statements (e.g. `<prelude>`
        /// or `<std>` so `Source::is_builtin_std()` and `inspect` recognize them).
        span_source: Arc<Source>,
        /// Optional explicit field allowlist (`None` = all `value_schemes`).
        only_fields: Option<Vec<String>>,
    },
    /// Bind a specific nested submodule field directly as a local name
    /// (e.g. `concurrency = __kikko_dep_concurrency.std.concurrency` for
    /// `std_supervisor.kk`).
    BindNestedAs {
        local_name: String,
        field_path: Vec<String>,
        span_source: Arc<Source>,
    },
    /// Bind the entire dependency module directly as the authenticated `std`
    /// root variable (`std = __kikko_dep_std`).
    StdRoot { span_source: Arc<Source> },
    /// Bind a sibling file module under its hidden `#mod` name (`<name>#mod`)
    /// so `use <name>.{...}` resolves identically to monolithic compilation.
    SiblingMod { sibling_name: &'a str },
}

/// A pre-compiled dependency supplied to [`compile_module_unit`] or
/// [`compile_user_with_deps`].
pub(crate) struct DepInput<'a> {
    pub param_name: String,
    pub interface: &'a ModuleInterface,
    pub kind: DepBindingKind<'a>,
}

/// A single initialization step in [`link_module_graph`].
pub(crate) enum LinkNode {
    /// Calls a cached `CompiledModule::init_lambda` with arguments loaded from
    /// previously computed local slots (`0` -> `()`, `1` -> `local[0]`,
    /// `N` -> `(local[0], ..., local[N-1])`).
    InitModule {
        lambda: Arc<Lambda>,
        arg_locals: Vec<u16>,
        /// `true` strictly when `lambda` was produced internally by the
        /// compiler (or retrieved from a compiler-verified `ModuleCache` entry)
        /// and already passed `verify_callable_detailed(0)`.
        preverified: bool,
    },
    /// Assembles a `Data::Record` from projections out of previously computed
    /// local slots (used to construct the `std` root record from the exact set
    /// of individually initialized `std.*` modules).
    BuildRecord(Vec<(String, u16, Vec<String>)>),
}

/// Output of [`inspect_user_with_deps`] consumed by `inspect`.
pub(crate) struct SeparateInspectOutput {
    pub sst: Spanned<SST>,
    pub meta: HoistMeta,
    pub env_schemes: HashMap<UniqueSymbol, crate::common::Scheme>,
    pub side_table: TypedSideTable,
    pub result: Result<InferredType, Syntax>,
}

fn intern_sym(symbols: &mut HashMap<String, SharedSymbol>, name: &str) -> SharedSymbol {
    if let Some(&s) = symbols.get(name) {
        s
    } else {
        let s = SharedSymbol(symbols.len());
        symbols.insert(name.to_owned(), s);
        s
    }
}

fn make_tuple_or_single_pat(
    syms: &[SharedSymbol],
    span: &Span,
) -> Spanned<Pattern<SharedSymbol>> {
    match syms.len() {
        0 => Spanned::new(Pattern::Wildcard, span.clone()),
        1 => Spanned::new(Pattern::Symbol(syms[0]), span.clone()),
        _ => Spanned::new(
            Pattern::Tuple(
                syms.iter()
                    .map(|&s| Spanned::new(Pattern::Symbol(s), span.clone()))
                    .collect(),
            ),
            span.clone(),
        ),
    }
}

/// Computes a deterministic fingerprint over host global names/types so cached
/// module IDs vary whenever host bindings change.
pub(crate) fn host_globals_fingerprint(
    global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
) -> Vec<u8> {
    if global_names.is_empty() && global_tys.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for name in global_names {
        out.extend_from_slice(&(name.len() as u32).to_le_bytes());
        out.extend_from_slice(name.as_bytes());
        if let Some(ty) = global_tys.get(name) {
            let s = format!("{}", ty);
            out.extend_from_slice(&(s.len() as u32).to_le_bytes());
            out.extend_from_slice(s.as_bytes());
        } else {
            out.extend_from_slice(&0u32.to_le_bytes());
        }
    }
    out
}

fn ast_pat_triggers_open_dep_runtime(
    pat: &Pattern<SharedSymbol>,
    view: &ElabNamesView<'_>,
    depth: usize,
) -> bool {
    if depth > 128 {
        return true;
    }
    match pat {
        Pattern::Lit(crate::common::Lit::Decimal(_)) => true,
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
        Pattern::Label(_, inner) | Pattern::As(_, inner) => {
            ast_pat_triggers_open_dep_runtime(&inner.item, view, depth + 1)
        }
        Pattern::Typed(inner, _) => {
            view.has_contracts
                || ast_pat_triggers_open_dep_runtime(&inner.item, view, depth + 1)
        }
        Pattern::Tuple(elems) => elems
            .iter()
            .any(|p| ast_pat_triggers_open_dep_runtime(&p.item, view, depth + 1)),
        Pattern::List { head, rest } => {
            head.iter()
                .any(|p| ast_pat_triggers_open_dep_runtime(&p.item, view, depth + 1))
                || rest
                    .as_ref()
                    .is_some_and(|r| ast_pat_triggers_open_dep_runtime(&r.item, view, depth + 1))
        }
        Pattern::Record { name, fields, .. } => {
            (view.has_contracts && name.is_some())
                || name
                    .as_ref()
                    .is_some_and(|n| view.contains_contract_name(n))
                || fields.iter().any(|(k, p)| {
                    view.contains_module_field_name(k)
                        || ast_pat_triggers_open_dep_runtime(&p.item, view, depth + 1)
                })
        }
        Pattern::Or(alts) => alts
            .iter()
            .any(|a| ast_pat_triggers_open_dep_runtime(&a.item, view, depth + 1)),
    }
}

fn ast_triggers_open_dep_runtime(
    ast: &AST,
    view: &ElabNamesView<'_>,
    depth: usize,
) -> bool {
    if depth > 128 {
        return true;
    }
    match ast {
        AST::Base(base) => match base {
            Base::Trait(_)
            | Base::Impl(_)
            | Base::Use(_)
            | Base::TypeUse(_)
            | Base::TypeDecl(_)
            | Base::TypeAscribe(_, _) => true,
            Base::BinOp(crate::construct::tree::BinOp::SmartMatch, _, _) => true,
            Base::Lit(crate::common::Lit::Decimal(_)) => true,
            Base::NominalRecord(name, fs) => {
                view.has_contracts
                    || view.contains_contract_name(name)
                    || fs
                        .iter()
                        .any(|(_, v)| ast_triggers_open_dep_runtime(&v.item, view, depth + 1))
            }
            Base::NominalRecordUpdate(name, base_expr, fs) => {
                view.has_contracts
                    || view.contains_contract_name(name)
                    || ast_triggers_open_dep_runtime(&base_expr.item, view, depth + 1)
                    || fs
                        .iter()
                        .any(|(_, v)| ast_triggers_open_dep_runtime(&v.item, view, depth + 1))
            }
            Base::Field(r, field) => {
                view.contains_module_field_name(field)
                    || ast_triggers_open_dep_runtime(&r.item, view, depth + 1)
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => xs
                .iter()
                .any(|x| ast_triggers_open_dep_runtime(&x.item, view, depth + 1)),
            Base::Record(fs) => fs
                .iter()
                .any(|(_, v)| ast_triggers_open_dep_runtime(&v.item, view, depth + 1)),
            Base::RecordUpdate(b, fs) => {
                ast_triggers_open_dep_runtime(&b.item, view, depth + 1)
                    || fs
                        .iter()
                        .any(|(_, v)| ast_triggers_open_dep_runtime(&v.item, view, depth + 1))
            }
            Base::Assign(pat, r) | Base::DeclareMut(pat, r) | Base::MutAssign(pat, r) => {
                ast_pat_triggers_open_dep_runtime(&pat.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&r.item, view, depth + 1)
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                ast_triggers_open_dep_runtime(&l.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&r.item, view, depth + 1)
            }
            Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => ast_triggers_open_dep_runtime(&r.item, view, depth + 1),
            Base::If(c, t, e) => {
                ast_triggers_open_dep_runtime(&c.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&t.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&e.item, view, depth + 1)
            }
            Base::Match(s, arms) => {
                ast_triggers_open_dep_runtime(&s.item, view, depth + 1)
                    || arms.iter().any(|a| {
                        ast_pat_triggers_open_dep_runtime(&a.pattern.item, view, depth + 1)
                            || a.guard.as_ref().is_some_and(|g| {
                                ast_triggers_open_dep_runtime(&g.item, view, depth + 1)
                            })
                            || ast_triggers_open_dep_runtime(&a.body.item, view, depth + 1)
                    })
            }
            Base::Handle { body, arms, .. } => {
                ast_triggers_open_dep_runtime(&body.item, view, depth + 1)
                    || arms.iter().any(|a| {
                        let eff_hit = match &a.kind {
                            crate::construct::tree::HandleArmKind::Effect(e) => {
                                ast_triggers_open_dep_runtime(&e.item, view, depth + 1)
                            }
                            _ => false,
                        };
                        eff_hit
                            || ast_pat_triggers_open_dep_runtime(
                                &a.pattern.item,
                                view,
                                depth + 1,
                            )
                            || a.guard.as_ref().is_some_and(|g| {
                                ast_triggers_open_dep_runtime(&g.item, view, depth + 1)
                            })
                            || ast_triggers_open_dep_runtime(&a.body.item, view, depth + 1)
                    })
            }
            Base::Restart { body, arms } => {
                ast_triggers_open_dep_runtime(&body.item, view, depth + 1)
                    || arms.iter().any(|a| {
                        ast_pat_triggers_open_dep_runtime(&a.pattern.item, view, depth + 1)
                            || ast_triggers_open_dep_runtime(&a.body.item, view, depth + 1)
                    })
            }
            Base::Label(_, _) => view.has_contracts,
            Base::Lit(_)
            | Base::Wildcard
            | Base::Symbol(_)
            | Base::Builtin(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Pub(_) => false,
        },
        AST::Lambda(l) => {
            ast_pat_triggers_open_dep_runtime(&l.arg.item, view, depth + 1)
                || ast_triggers_open_dep_runtime(&l.body.item, view, depth + 1)
        }
        AST::Sugar(sugar) => match sugar {
            crate::construct::tree::Sugar::Group(e) => {
                ast_triggers_open_dep_runtime(&e.item, view, depth + 1)
            }
            crate::construct::tree::Sugar::Comp(a, b) => {
                ast_triggers_open_dep_runtime(&a.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&b.item, view, depth + 1)
            }
            crate::construct::tree::Sugar::Form(xs)
            | crate::construct::tree::Sugar::PatternOr(xs) => xs
                .iter()
                .any(|x| ast_triggers_open_dep_runtime(&x.item, view, depth + 1)),
            crate::construct::tree::Sugar::Spread(e) => e
                .as_ref()
                .is_some_and(|x| ast_triggers_open_dep_runtime(&x.item, view, depth + 1)),
            crate::construct::tree::Sugar::As(p, _) => {
                ast_triggers_open_dep_runtime(&p.item, view, depth + 1)
            }
            _ => true,
        },
    }
}

fn ast_may_need_open_dep_runtime(
    ast: &AST,
    symbols: &HashMap<String, SharedSymbol>,
    view: &ElabNamesView<'_>,
) -> bool {
    if symbols.keys().any(|k| view.contains_open_name(k)) {
        return true;
    }
    ast_triggers_open_dep_runtime(ast, view, 0)
}

/// Builds the synthetic outer dependency + host-global wrapper around `body_ast`.
///
/// Returns:
/// - the wrapped `AST`
/// - indices into `deps` that were actually included as runtime parameters
///   (in exact parameter order)
/// - `external_shapes` for `Hoister`
/// - `external_deps` for `Unifier`
/// - `has_outer_lambda`: whether the returned AST is wrapped in `AST::Lambda`
#[allow(clippy::type_complexity)]
fn build_wrapped_ast<'a>(
    body_ast: Spanned<AST>,
    symbols: &mut HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
    host_global_names: &[String],
    force_outer_lambda: bool,
    allow_elide_trait_only_open_deps: bool,
) -> (
    Spanned<AST>,
    Vec<usize>,
    HashMap<String, (Arc<PortableModuleShape>, bool)>,
    Vec<ExternalDep<'a>>,
    bool,
    usize,
) {
    let body_span = body_ast.span.clone();
    let host_set: HashSet<&str> = if host_global_names.is_empty() {
        HashSet::new()
    } else {
        host_global_names.iter().map(|s| s.as_str()).collect()
    };

    let mut rebind_stmts: Vec<Spanned<AST>> = Vec::new();
    let mut active_dep_indices: Vec<usize> = Vec::new();
    let mut active_dep_param_syms: Vec<SharedSymbol> = Vec::new();
    let mut external_shapes: HashMap<String, (Arc<PortableModuleShape>, bool)> = HashMap::new();
    let mut external_deps: Vec<ExternalDep<'a>> = Vec::new();
    let elab_view = allow_elide_trait_only_open_deps.then(|| ElabNamesView::new(deps));
    let mut ast_needs_open_dep_runtime: Option<bool> = None;

    for (idx, dep) in deps.iter().enumerate() {
        match &dep.kind {
            DepBindingKind::OpenTopLevel {
                span_source,
                only_fields,
            } => {
                let synth_span = Span::point(span_source, 0);
                let mut needed_fields: Vec<String> = Vec::new();
                if let Some(allow) = only_fields {
                    if !symbols.is_empty() {
                        for f in allow {
                            if !host_set.contains(f.as_str())
                                && symbols.contains_key(f)
                                && dep.interface.value_schemes.contains_key(f)
                            {
                                needed_fields.push(f.clone());
                            }
                        }
                    }
                } else if symbols.len() < dep.interface.value_schemes.len() {
                    for name in symbols.keys() {
                        if !host_set.contains(name.as_str())
                            && dep.interface.value_schemes.contains_key(name)
                        {
                            needed_fields.push(name.clone());
                        }
                    }
                    if needed_fields.len() > 1 {
                        needed_fields.sort();
                    }
                } else {
                    for name in dep.interface.value_schemes.keys() {
                        if !host_set.contains(name.as_str()) && symbols.contains_key(name) {
                            needed_fields.push(name.clone());
                        }
                    }
                }

                // Always register compile-time open metadata (types, ADT ctors,
                // effects, aliases, traits) even when zero runtime values are needed.
                let user_mentioned_param = symbols.contains_key(&dep.param_name);
                let needed_value_names = if !user_mentioned_param && dep.interface.nested.is_empty()
                {
                    Some(needed_fields.iter().cloned().collect())
                } else {
                    None
                };
                external_deps.push(ExternalDep {
                    param_name: dep.param_name.clone(),
                    interface: dep.interface,
                    open_top_level: true,
                    is_std_root: false,
                    needed_value_names,
                });

                // Require runtime param if any value binding is referenced, or if
                // this dep exports traits/impls/contracts and we either run full
                // typecheck/codegen or the user AST may trigger elaboration.
                let needs_runtime = if !needed_fields.is_empty() {
                    true
                } else if !dep.interface.has_traits_or_contracts() {
                    false
                } else if let Some(ref view) = elab_view {
                    *ast_needs_open_dep_runtime.get_or_insert_with(|| {
                        ast_may_need_open_dep_runtime(&body_ast.item, symbols, view)
                    })
                } else {
                    true
                };
                let bind_shape_eagerly = !dep.interface.nested.is_empty()
                    && needed_fields
                        .iter()
                        .any(|f| dep.interface.nested.contains_key(f));
                if needs_runtime {
                    let param_sym = intern_sym(symbols, &dep.param_name);
                    active_dep_indices.push(idx);
                    active_dep_param_syms.push(param_sym);
                    external_shapes.insert(
                        dep.param_name.clone(),
                        (Arc::clone(&dep.interface.shape), bind_shape_eagerly),
                    );
                    for field in needed_fields {
                        let local_sym = intern_sym(symbols, &field);
                        let proj = Spanned::new(
                            AST::Base(Base::field(
                                Spanned::new(AST::Base(Base::Symbol(param_sym)), synth_span.clone()),
                                field,
                            )),
                            synth_span.clone(),
                        );
                        rebind_stmts.push(Spanned::new(
                            AST::Base(Base::assign(
                                Spanned::new(Pattern::Symbol(local_sym), synth_span.clone()),
                                proj,
                            )),
                            synth_span.clone(),
                        ));
                    }
                } else if dep.param_name.ends_with("prelude") {
                    external_shapes.insert(
                        dep.param_name.clone(),
                        (Arc::clone(&dep.interface.shape), false),
                    );
                }
            }
            DepBindingKind::BindNestedAs {
                local_name,
                field_path,
                span_source,
            } => {
                let synth_span = Span::point(span_source, 0);
                external_deps.push(ExternalDep {
                    param_name: dep.param_name.clone(),
                    interface: dep.interface,
                    open_top_level: true,
                    is_std_root: false,
                    needed_value_names: None,
                });
                let param_sym = intern_sym(symbols, &dep.param_name);
                active_dep_indices.push(idx);
                active_dep_param_syms.push(param_sym);
                external_shapes.insert(
                    dep.param_name.clone(),
                    (Arc::clone(&dep.interface.shape), true),
                );
                let local_sym = intern_sym(symbols, local_name);
                let mut expr = Spanned::new(AST::Base(Base::Symbol(param_sym)), synth_span.clone());
                for seg in field_path {
                    expr = Spanned::new(
                        AST::Base(Base::field(expr, seg.clone())),
                        synth_span.clone(),
                    );
                }
                rebind_stmts.push(Spanned::new(
                    AST::Base(Base::assign(
                        Spanned::new(Pattern::Symbol(local_sym), synth_span.clone()),
                        expr,
                    )),
                    synth_span,
                ));
            }
            DepBindingKind::StdRoot { span_source } => {
                let synth_span = Span::point(span_source, 0);
                external_deps.push(ExternalDep {
                    param_name: dep.param_name.clone(),
                    interface: dep.interface,
                    open_top_level: true,
                    is_std_root: true,
                    needed_value_names: None,
                });
                let needs_runtime = !host_set.contains("std") && symbols.contains_key("std");
                if needs_runtime {
                    let param_sym = intern_sym(symbols, &dep.param_name);
                    active_dep_indices.push(idx);
                    active_dep_param_syms.push(param_sym);
                    external_shapes.insert(
                        dep.param_name.clone(),
                        (Arc::clone(&dep.interface.shape), true),
                    );
                    let std_sym = intern_sym(symbols, "std");
                    rebind_stmts.push(Spanned::new(
                        AST::Base(Base::assign(
                            Spanned::new(Pattern::Symbol(std_sym), synth_span.clone()),
                            Spanned::new(AST::Base(Base::Symbol(param_sym)), synth_span.clone()),
                        )),
                        synth_span,
                    ));
                }
            }
            DepBindingKind::SiblingMod { sibling_name } => {
                let hidden = hidden_mod_name(sibling_name);
                let param_sym = intern_sym(symbols, &hidden);
                active_dep_indices.push(idx);
                active_dep_param_syms.push(param_sym);
                external_shapes.insert(hidden.clone(), (Arc::clone(&dep.interface.shape), true));
                external_deps.push(ExternalDep {
                    param_name: hidden,
                    interface: dep.interface,
                    open_top_level: false,
                    is_std_root: false,
                    needed_value_names: None,
                });
            }
        }
    }

    // Rebind host globals AFTER prelude/std so host globals shadow prelude cleanly.
    let mut host_param_syms: Vec<SharedSymbol> = Vec::with_capacity(host_global_names.len());
    let has_any_dep_or_open = !deps.is_empty();
    for gname in host_global_names {
        let param_name = if has_any_dep_or_open {
            format!("{}{}", HOST_GLOBAL_PARAM_PREFIX, gname)
        } else {
            gname.clone()
        };
        let param_sym = intern_sym(symbols, &param_name);
        host_param_syms.push(param_sym);
        if has_any_dep_or_open {
            let user_sym = intern_sym(symbols, gname);
            rebind_stmts.push(Spanned::new(
                AST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(user_sym), body_span.clone()),
                    Spanned::new(AST::Base(Base::Symbol(param_sym)), body_span.clone()),
                )),
                body_span.clone(),
            ));
        }
    }

    let rebind_count = rebind_stmts.len();
    let combined_body = if rebind_stmts.is_empty() {
        // Always wrap inside a `Block` when `force_outer_lambda` is true or
        // external params exist so `uncurry.rs` never collapses our synthetic
        // dependency parameter into a user lambda's argument list.
        if force_outer_lambda || !active_dep_param_syms.is_empty() || !host_param_syms.is_empty() {
            match body_ast.item {
                AST::Base(Base::Block(_)) => body_ast,
                other => Spanned::new(
                    AST::Base(Base::Block(vec![Spanned::new(other, body_span.clone())])),
                    body_span.clone(),
                ),
            }
        } else {
            body_ast
        }
    } else {
        rebind_stmts.extend(AST::into_block_stmts(body_ast));
        Spanned::new(AST::Base(Base::Block(rebind_stmts)), body_span.clone())
    };

    let has_deps = !active_dep_param_syms.is_empty();
    let has_globals = !host_param_syms.is_empty();
    let (wrapped, has_outer_lambda) = match (has_deps, has_globals) {
        (false, false) => {
            if force_outer_lambda {
                (
                    Spanned::new(
                        AST::Lambda(AstLambda::new(
                            Spanned::new(Pattern::Wildcard, body_span.clone()),
                            combined_body,
                        )),
                        body_span,
                    ),
                    true,
                )
            } else {
                (combined_body, false)
            }
        }
        (true, false) => {
            let pat = make_tuple_or_single_pat(&active_dep_param_syms, &body_span);
            (
                Spanned::new(AST::Lambda(AstLambda::new(pat, combined_body)), body_span),
                true,
            )
        }
        (false, true) => {
            let pat = make_tuple_or_single_pat(&host_param_syms, &body_span);
            (
                Spanned::new(AST::Lambda(AstLambda::new(pat, combined_body)), body_span),
                true,
            )
        }
        (true, true) => {
            let deps_pat = make_tuple_or_single_pat(&active_dep_param_syms, &body_span);
            let globals_pat = make_tuple_or_single_pat(&host_param_syms, &body_span);
            let outer_pat = Spanned::new(Pattern::Tuple(vec![deps_pat, globals_pat]), body_span.clone());
            (
                Spanned::new(
                    AST::Lambda(AstLambda::new(outer_pat, combined_body)),
                    body_span,
                ),
                true,
            )
        }
    };

    (
        wrapped,
        active_dep_indices,
        external_shapes,
        external_deps,
        has_outer_lambda,
        rebind_count,
    )
}

/// Extracts the inner callable [`Lambda`] from a root wrapper compiled from
/// `AST::Lambda(pat, body)` (whose root bytecode is `Con(0)` returning
/// `Data::Lambda(inner)`).
fn unwrap_compiled_closure_lambda(root: &Arc<Lambda>, span: &Span) -> Result<Arc<Lambda>, Syntax> {
    if let Some(Data::Lambda(inner)) = root.constants.first() {
        if inner.captures.is_empty() && inner.arity == 1 {
            return Ok(Arc::clone(inner));
        }
    }
    Err(Syntax::error(
        "Internal compiler error: expected compiled wrapper closure lambda",
        span,
    ))
}

/// Front-end output of [`compile_module_unit_front`] holding the extracted
/// [`ModuleInterface`] plus everything needed by [`finish_compiled_module_codegen`]
/// to lazily elaborate and compile `init_lambda` only when linked at runtime.
pub(crate) struct CompiledModuleFront {
    pub interface: ModuleInterface,
    pub codegen: CompiledModuleCodegen,
}

/// Deferred trait-elaboration and bytecode-generation state for a standalone
/// compiled module unit.
pub(crate) struct CompiledModuleCodegen {
    sst: Spanned<SST>,
    scope: crate::construct::scope::Scope,
    trait_plan: crate::compiler::unify::TraitPlan,
    float_spans: HashSet<crate::common::SpanKey>,
    next_sym: usize,
    parsed_span: Span,
}

/// Collects pre-compiled external grammar schemas from `deps` for [`Parser`]
/// under a shared [`MAX_GRAMMAR_SCHEMA_BUDGET`] cap.
pub(crate) fn external_grammars_from_deps(
    deps: &[DepInput<'_>],
    span: &Span,
) -> Result<ExternalModuleGrammars, Syntax> {
    let mut out = ExternalModuleGrammars::default();
    let mut budget = MAX_GRAMMAR_SCHEMA_BUDGET;
    for dep in deps {
        if !dep.interface.has_grammar_schemas() {
            continue;
        }
        match &dep.kind {
            DepBindingKind::OpenTopLevel { only_fields, .. } => {
                for (gname, rules) in &dep.interface.grammar_schemas {
                    if let Some(allow) = only_fields {
                        if !allow.iter().any(|f| f == gname) {
                            continue;
                        }
                    }
                    let cost = grammar_str_cost(gname)
                        .saturating_add(grammar_rules_cost_capped(rules, budget.saturating_add(1)));
                    if cost > budget {
                        return Err(Syntax::error(
                            "Grammar schema budget exceeded while importing dependency grammars",
                            span,
                        ));
                    }
                    budget -= cost;
                    out.open_grammars.insert(gname.clone(), Arc::clone(rules));
                }
                for (sub_name, sub_iface) in &dep.interface.nested {
                    if let Some(allow) = only_fields {
                        if !allow.iter().any(|f| f == sub_name) {
                            continue;
                        }
                    }
                    if sub_iface.has_grammar_schemas() {
                        let sub = ModuleGrammarSchemas::from_module_interface_budgeted(
                            sub_iface,
                            &mut budget,
                            0,
                            span,
                        )?;
                        if !sub.is_empty() {
                            out.open_modules.insert(sub_name.clone(), Arc::new(sub));
                        }
                    }
                }
            }
            DepBindingKind::BindNestedAs {
                local_name,
                field_path,
                ..
            } => {
                let mut cur = Some(dep.interface);
                for seg in field_path {
                    cur = cur.and_then(|iface| iface.nested.get(seg));
                }
                if let Some(target) = cur {
                    if target.has_grammar_schemas() {
                        let sub = ModuleGrammarSchemas::from_module_interface_budgeted(
                            target,
                            &mut budget,
                            0,
                            span,
                        )?;
                        if !sub.is_empty() {
                            out.open_modules.insert(local_name.clone(), Arc::new(sub));
                        }
                    }
                }
            }
            DepBindingKind::StdRoot { .. } => {
                let sub = ModuleGrammarSchemas::from_module_interface_budgeted(
                    dep.interface,
                    &mut budget,
                    0,
                    span,
                )?;
                if !sub.is_empty() {
                    out.open_modules.insert("std".to_string(), Arc::new(sub));
                }
            }
            DepBindingKind::SiblingMod { sibling_name } => {
                let sub = ModuleGrammarSchemas::from_module_interface_budgeted(
                    dep.interface,
                    &mut budget,
                    0,
                    span,
                )?;
                if !sub.is_empty() {
                    out.hidden_modules
                        .insert((*sibling_name).to_string(), Arc::new(sub));
                }
            }
        }
    }
    Ok(out)
}

/// Runs the front-end pipeline (lex, read, expand, parse, desugar, hoist, and
/// typecheck + interface extraction) for a standalone KikkoScript module
/// without running trait elaboration, bytecode generation, or CFG verification.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_unit_front(
    source: Arc<Source>,
    canonical_name: &str,
    as_file_module: bool,
    allow_user_macros: bool,
    is_builtin_std: bool,
    inherited_macros: &MacroModule,
    deps: &[DepInput<'_>],
    pre_read_tree: Option<Spanned<TokenTree>>,
) -> Result<CompiledModuleFront, Syntax> {
    let dep_ids: Vec<(&str, ModuleId)> = deps
        .iter()
        .map(|d| (d.param_name.as_str(), d.interface.id))
        .collect();
    let mod_id = ModuleId::compute(
        canonical_name,
        source.contents.as_bytes(),
        &dep_ids,
        as_file_module,
        allow_user_macros,
        is_builtin_std,
        &[],
    );

    let tree = match pre_read_tree {
        Some(t) => t,
        None => {
            let tokens = Lexer::lex(Arc::clone(&source))?;
            Reader::read(tokens)?
        }
    };
    let (expanded, exported_macros) =
        Expander::expand_with_options(tree, inherited_macros, as_file_module, allow_user_macros)?;

    let mut symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(deps, &expanded.span)?;
    let (parsed, parsed_grammars) = Parser::parse_with_symbols_and_grammars(
        expanded,
        &mut symbols,
        external_grammars,
        as_file_module,
    )?;
    let parsed_span = parsed.span.clone();

    let visibility = if as_file_module {
        crate::construct::tree::ModuleVisibility::PrivateByDefault
    } else {
        crate::construct::tree::ModuleVisibility::InternalOpen
    };
    let module_ast = Spanned::new(
        AST::Base(Base::Module(Box::new(parsed), visibility)),
        parsed_span.clone(),
    );

    let (wrapped_ast, active_dep_indices, external_shapes, external_deps, has_outer, _) =
        build_wrapped_ast(module_ast, &mut symbols, deps, &[], true, false);

    let dep_order: Vec<(String, ModuleId)> = active_dep_indices
        .iter()
        .map(|&i| (deps[i].param_name.clone(), deps[i].interface.id))
        .collect();
    let deps_all_pure = active_dep_indices
        .iter()
        .all(|&i| deps[i].interface.is_pure_init || deps[i].interface.is_builtin_std);

    let cst = Desugarer::desugar(wrapped_ast)?;
    let (sst, scope, meta, shape_opt) =
        Hoister::hoist_with_external_shapes(cst, symbols, external_shapes, has_outer)?;
    let mut shape = shape_opt.unwrap_or_default();
    shape.qualify_local_origins(&mod_id.to_hex());

    let check_out = Unifier::check_with_external_deps(
        &sst,
        &meta,
        ExternalCheckOptions {
            module_id: Some(mod_id),
            global_tys: &BTreeMap::new(),
            host_effect_sigs: &BTreeMap::new(),
            external_deps: &external_deps,
            has_synthetic_outer_lambda: has_outer,
            enable_side_table: false,
            extract_module: Some(ExtractModuleSpec {
                id: mod_id,
                canonical_name: canonical_name.to_string(),
                dep_order,
                macros: exported_macros,
                shape,
                grammar_schemas: parsed_grammars,
                is_builtin_std,
                deps_all_pure,
            }),
        },
    )?;

    let interface = check_out.module_interface.ok_or_else(|| {
        Syntax::error(
            "Internal compiler error: module unit did not produce a ModuleInterface",
            &parsed_span,
        )
    })?;

    Ok(CompiledModuleFront {
        interface,
        codegen: CompiledModuleCodegen {
            sst,
            scope,
            trait_plan: check_out.trait_plan,
            float_spans: check_out.float_spans,
            next_sym: check_out.next_synthetic_sym,
            parsed_span,
        },
    })
}

/// Finishes trait elaboration, bytecode compilation, and CFG verification for a
/// [`CompiledModuleCodegen`] produced by [`compile_module_unit_front`].
#[inline(never)]
pub(crate) fn finish_compiled_module_codegen(
    codegen: CompiledModuleCodegen,
) -> Result<Arc<Lambda>, Syntax> {
    let CompiledModuleCodegen {
        sst,
        scope,
        mut trait_plan,
        float_spans,
        mut next_sym,
        parsed_span,
    } = codegen;
    let (sst, scope) = if !trait_plan.is_empty() || sst_contains_trait_or_impl(&sst.item) {
        elaborate::elaborate_traits(sst, scope, &mut trait_plan, &mut next_sym)
    } else {
        (sst, scope)
    };
    let field_slots = Arc::new(trait_plan.field_slots);

    let compiled_root = Compiler::compile_with_hints(
        sst,
        scope,
        Arc::new(float_spans),
        field_slots,
    )?;
    let init_lambda = unwrap_compiled_closure_lambda(&compiled_root, &parsed_span)?;
    if let Err(msg) = init_lambda.verify_callable_detailed(0) {
        return Err(Syntax::error(
            &format!("Internal module verifier failure: {}", msg),
            &parsed_span,
        ));
    }
    Ok(init_lambda)
}

/// Compiles a standalone KikkoScript module (such as `prelude.kk`, an individual
/// `std_*.kk`, or a sibling `.kk` file in a multi-file package) against its
/// dependencies' [`ModuleInterface`]s into a self-contained [`CompiledModule`].
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_unit(
    source: Arc<Source>,
    canonical_name: &str,
    as_file_module: bool,
    allow_user_macros: bool,
    is_builtin_std: bool,
    inherited_macros: &MacroModule,
    deps: &[DepInput<'_>],
    pre_read_tree: Option<Spanned<TokenTree>>,
) -> Result<CompiledModule, Syntax> {
    let front = compile_module_unit_front(
        source,
        canonical_name,
        as_file_module,
        allow_user_macros,
        is_builtin_std,
        inherited_macros,
        deps,
        pre_read_tree,
    )?;
    let init_lambda = finish_compiled_module_codegen(front.codegen)?;
    Ok(CompiledModule {
        interface: front.interface,
        init_lambda,
    })
}

/// Synthesizes a verified executable [`Lambda`] that executes every [`LinkNode`]
/// in topological order (initializing each required [`CompiledModule`] once),
/// passes the requested dependency locals into `entry_lambda`, and returns its
/// result.
#[inline(never)]
pub(crate) fn link_module_graph(
    nodes: &[LinkNode],
    entry_lambda: Arc<Lambda>,
    entry_dep_locals: &[u16],
    host_global_count: usize,
    span: &Span,
) -> Result<Arc<Lambda>, Syntax> {
    if nodes.is_empty() && entry_dep_locals.is_empty() {
        if let Err(msg) = entry_lambda.verify_detailed() {
            return Err(Syntax::error(
                &format!("Internal verifier failure: {}", msg),
                span,
            ));
        }
        return Ok(entry_lambda);
    }

    // Only skip re-verification for `LinkNode::InitModule` lambdas carrying
    // internal compiler verification provenance (`preverified == true`).
    // Externally injected `ModuleCache::insert` entries always have
    // `preverified == false` and are verified in full here.
    let mut known_verified: BTreeSet<usize> = BTreeSet::new();
    for node in nodes {
        if let LinkNode::InitModule {
            lambda,
            preverified: true,
            ..
        } = node
        {
            known_verified.insert(Arc::as_ptr(lambda) as usize);
        }
    }

    let entry_inner = unwrap_compiled_closure_lambda(&entry_lambda, span)?;
    let has_globals = host_global_count > 0;
    let local_base: u16 = if has_globals { 1 } else { 0 };
    let total_locals = (local_base as usize)
        .checked_add(nodes.len())
        .and_then(|n| u16::try_from(n).ok())
        .ok_or_else(|| Syntax::error("Linked module graph exceeds local slot limit", span))?;

    let mut lam = Lambda::empty();
    lam.arity = if has_globals { 1 } else { 0 };
    lam.decls = total_locals as usize;
    lam.emit_span(span);

    if has_globals {
        // Save `globals_arg` (pushed by `Host::build_fiber`) into local 0.
        lam.emit(Opcode::Save);
        lam.emit_u16(0);
    }

    for (idx, node) in nodes.iter().enumerate() {
        let dest_slot = local_base + idx as u16;
        match node {
            LinkNode::InitModule {
                lambda,
                arg_locals,
                ..
            } => {
                let fn_idx = intern_const_u16(&mut lam, Data::Lambda(Arc::clone(lambda)), span)?;
                lam.emit(Opcode::Con);
                lam.emit_u16(fn_idx);
                emit_arg_from_locals(&mut lam, arg_locals, local_base, span)?;
                lam.emit(Opcode::Call);
            }
            LinkNode::BuildRecord(entries) => {
                let count = u16::try_from(entries.len()).map_err(|_| {
                    Syntax::error("Linked record exceeds field limit", span)
                })?;
                for (key, src_local, path) in entries {
                    let key_idx = intern_const_u16(&mut lam, Data::string(key.clone()), span)?;
                    lam.emit(Opcode::Con);
                    lam.emit_u16(key_idx);
                    lam.emit(Opcode::Load);
                    lam.emit_u16(local_base + *src_local);
                    for seg in path {
                        let seg_idx = intern_const_u16(&mut lam, Data::string(seg.clone()), span)?;
                        lam.emit(Opcode::Con);
                        lam.emit_u16(seg_idx);
                        lam.emit(Opcode::Field);
                    }
                }
                lam.emit(Opcode::Record);
                lam.emit_u16(count);
            }
        }
        lam.emit(Opcode::Save);
        lam.emit_u16(dest_slot);
    }

    // Push callee first (`entry_inner`), then argument:
    // - No globals: `deps_val`
    // - With globals: `(deps_val, globals_arg)` (matching `build_wrapped_ast`)
    let entry_idx = intern_const_u16(&mut lam, Data::Lambda(entry_inner), span)?;
    lam.emit(Opcode::Con);
    lam.emit_u16(entry_idx);
    emit_arg_from_locals(&mut lam, entry_dep_locals, local_base, span)?;
    if has_globals {
        lam.emit(Opcode::Move);
        lam.emit_u16(0);
        lam.emit(Opcode::Tuple);
        lam.emit_u16(2);
    }

    if has_globals {
        // Callable lambda taking `globals_arg`, tail-calling `entry_inner`
        // followed by `Return(total_locals)` for synchronous callee fallback.
        lam.emit(Opcode::TailCall);
        lam.emit_u16(total_locals);
        lam.emit(Opcode::Return);
        lam.emit_u16(total_locals);
        let linked_fn = Arc::new(lam);
        if let Err(msg) = linked_fn.verify_callable_detailed_skipping(0, &known_verified) {
            return Err(Syntax::error(
                &format!("Internal linker verifier failure: {}", msg),
                span,
            ));
        }
        known_verified.insert(Arc::as_ptr(&linked_fn) as usize);
        // Root boot lambda returning `Data::Lambda(linked_fn)` for `Host::build_fiber`.
        let mut root = Lambda::empty();
        root.arity = 0;
        root.decls = 0;
        root.emit_span(span);
        let idx = intern_const_u16(&mut root, Data::Lambda(linked_fn), span)?;
        root.emit(Opcode::Con);
        root.emit_u16(idx);
        let root_arc = Arc::new(root);
        if let Err(msg) = root_arc.verify_detailed_skipping(&known_verified) {
            return Err(Syntax::error(
                &format!("Internal root linker verifier failure: {}", msg),
                span,
            ));
        }
        Ok(root_arc)
    } else {
        // Root lambda (no `Return` / `TailCall` permitted): `Call` + fall off EOF.
        lam.emit(Opcode::Call);
        let root_arc = Arc::new(lam);
        if let Err(msg) = root_arc.verify_detailed_skipping(&known_verified) {
            return Err(Syntax::error(
                &format!("Internal root linker verifier failure: {}", msg),
                span,
            ));
        }
        Ok(root_arc)
    }
}

fn emit_arg_from_locals(
    lam: &mut Lambda,
    arg_locals: &[u16],
    local_base: u16,
    span: &Span,
) -> Result<(), Syntax> {
    match arg_locals.len() {
        0 => {
            let unit_idx = intern_const_u16(lam, Data::Unit, span)?;
            lam.emit(Opcode::Con);
            lam.emit_u16(unit_idx);
        }
        1 => {
            lam.emit(Opcode::Load);
            lam.emit_u16(local_base + arg_locals[0]);
        }
        n => {
            let count = u16::try_from(n)
                .map_err(|_| Syntax::error("Module dependency count exceeds u16::MAX", span))?;
            for &slot in arg_locals {
                lam.emit(Opcode::Load);
                lam.emit_u16(local_base + slot);
            }
            lam.emit(Opcode::Tuple);
            lam.emit_u16(count);
        }
    }
    Ok(())
}

/// Zero-allocation borrowed view across precomputed `ElabNamesSummary`s on
/// active dependencies, avoiding per-compilation `HashSet` allocations.
struct ElabNamesView<'a> {
    deps: &'a [DepInput<'a>],
    has_contracts: bool,
    has_any_name: bool,
}

impl<'a> ElabNamesView<'a> {
    fn new(deps: &'a [DepInput<'a>]) -> Self {
        let mut has_contracts = false;
        let mut has_any_name = false;
        for dep in deps {
            let s = &dep.interface.elab_summary;
            has_contracts |= s.has_contracts;
            if !s.open_names.is_empty()
                || !s.nested_field_names.is_empty()
                || !s.contract_names.is_empty()
                || matches!(dep.kind, DepBindingKind::BindNestedAs { .. })
            {
                has_any_name = true;
            }
        }
        Self {
            deps,
            has_contracts,
            has_any_name,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        !self.has_contracts && !self.has_any_name
    }

    #[inline]
    fn contains_open_name(&self, name: &str) -> bool {
        self.deps.iter().any(|dep| match &dep.kind {
            DepBindingKind::OpenTopLevel { .. } => {
                dep.interface.elab_summary.open_names.contains(name)
            }
            DepBindingKind::BindNestedAs { local_name, .. } => local_name == name,
            DepBindingKind::StdRoot { .. } | DepBindingKind::SiblingMod { .. } => false,
        })
    }

    #[inline]
    fn contains_module_field_name(&self, field: &str) -> bool {
        self.deps.iter().any(|dep| {
            let s = &dep.interface.elab_summary;
            match &dep.kind {
                DepBindingKind::OpenTopLevel { .. } => s.nested_field_names.contains(field),
                DepBindingKind::BindNestedAs { .. }
                | DepBindingKind::StdRoot { .. }
                | DepBindingKind::SiblingMod { .. } => {
                    s.open_names.contains(field) || s.nested_field_names.contains(field)
                }
            }
        })
    }

    #[inline]
    fn contains_contract_name(&self, name: &str) -> bool {
        self.deps
            .iter()
            .any(|dep| dep.interface.elab_summary.contract_names.contains(name))
    }
}

fn pat_uses_elab_names(pat: &Pattern<UniqueSymbol>, view: &ElabNamesView<'_>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
        Pattern::Label(_, inner) | Pattern::As(_, inner) => {
            pat_uses_elab_names(&inner.item, view)
        }
        Pattern::Tuple(elems) => elems.iter().any(|p| pat_uses_elab_names(&p.item, view)),
        Pattern::List { head, rest } => {
            head.iter().any(|p| pat_uses_elab_names(&p.item, view))
                || rest
                    .as_ref()
                    .is_some_and(|r| pat_uses_elab_names(&r.item, view))
        }
        Pattern::Record { name, fields, .. } => {
            (view.has_contracts && name.is_some())
                || name
                    .as_ref()
                    .is_some_and(|n| view.contains_contract_name(n))
                || fields.iter().any(|(k, p)| {
                    view.contains_module_field_name(k) || pat_uses_elab_names(&p.item, view)
                })
        }
        Pattern::Typed(inner, _) => view.has_contracts || pat_uses_elab_names(&inner.item, view),
        Pattern::Or(alts) => alts.iter().any(|a| pat_uses_elab_names(&a.item, view)),
    }
}

fn is_dep_rebind_rhs(sst: &SST, meta: &crate::compiler::hoist::HoistMeta) -> bool {
    let mut cur = sst;
    loop {
        match cur {
            SST::Base(Base::Field(base, _)) => cur = &base.item,
            SST::Base(Base::Symbol(sym)) => {
                return meta
                    .symbol_names
                    .get(sym)
                    .is_some_and(|n| n.starts_with(DEP_PARAM_PREFIX));
            }
            _ => return false,
        }
    }
}

fn sst_uses_elab_names(
    sst: &SST,
    imported_elab_syms: &HashSet<UniqueSymbol>,
    view: &ElabNamesView<'_>,
) -> bool {
    match sst {
        SST::Base(base) => match base {
            Base::Symbol(sym) => imported_elab_syms.contains(sym),
            Base::Field(r, field) => {
                view.contains_module_field_name(field)
                    || sst_uses_elab_names(&r.item, imported_elab_syms, view)
            }
            Base::BinOp(crate::construct::tree::BinOp::SmartMatch, _, _) => true,
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                sst_uses_elab_names(&l.item, imported_elab_syms, view)
                    || sst_uses_elab_names(&r.item, imported_elab_syms, view)
            }
            Base::NominalRecord(name, fs) => {
                view.has_contracts
                    || view.contains_contract_name(name)
                    || fs
                        .iter()
                        .any(|(_, v)| sst_uses_elab_names(&v.item, imported_elab_syms, view))
            }
            Base::NominalRecordUpdate(name, base, fs) => {
                view.has_contracts
                    || view.contains_contract_name(name)
                    || sst_uses_elab_names(&base.item, imported_elab_syms, view)
                    || fs
                        .iter()
                        .any(|(_, v)| sst_uses_elab_names(&v.item, imported_elab_syms, view))
            }
            Base::TypeAscribe(e, _) => {
                view.has_contracts || sst_uses_elab_names(&e.item, imported_elab_syms, view)
            }
            Base::TypeUse(_) => view.has_contracts,
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => xs
                .iter()
                .any(|x| sst_uses_elab_names(&x.item, imported_elab_syms, view)),
            Base::Record(fs) => fs
                .iter()
                .any(|(_, v)| sst_uses_elab_names(&v.item, imported_elab_syms, view)),
            Base::RecordUpdate(base, fs) => {
                sst_uses_elab_names(&base.item, imported_elab_syms, view)
                    || fs
                        .iter()
                        .any(|(_, v)| sst_uses_elab_names(&v.item, imported_elab_syms, view))
            }
            Base::Assign(pat, r) | Base::DeclareMut(pat, r) | Base::MutAssign(pat, r) => {
                pat_uses_elab_names(&pat.item, view)
                    || sst_uses_elab_names(&r.item, imported_elab_syms, view)
            }
            Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => sst_uses_elab_names(&r.item, imported_elab_syms, view),
            Base::If(c, t, e) => {
                sst_uses_elab_names(&c.item, imported_elab_syms, view)
                    || sst_uses_elab_names(&t.item, imported_elab_syms, view)
                    || sst_uses_elab_names(&e.item, imported_elab_syms, view)
            }
            Base::Match(scrut, arms) => {
                sst_uses_elab_names(&scrut.item, imported_elab_syms, view)
                    || arms.iter().any(|a| {
                        pat_uses_elab_names(&a.pattern.item, view)
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| sst_uses_elab_names(&g.item, imported_elab_syms, view))
                            || sst_uses_elab_names(&a.body.item, imported_elab_syms, view)
                    })
            }
            Base::Handle { body, arms, .. } => {
                sst_uses_elab_names(&body.item, imported_elab_syms, view)
                    || arms.iter().any(|a| {
                        let eff_hit = match &a.kind {
                            crate::construct::tree::HandleArmKind::Effect(e) => {
                                sst_uses_elab_names(&e.item, imported_elab_syms, view)
                            }
                            _ => false,
                        };
                        eff_hit
                            || pat_uses_elab_names(&a.pattern.item, view)
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| sst_uses_elab_names(&g.item, imported_elab_syms, view))
                            || sst_uses_elab_names(&a.body.item, imported_elab_syms, view)
                    })
            }
            Base::Restart { body, arms } => {
                sst_uses_elab_names(&body.item, imported_elab_syms, view)
                    || arms.iter().any(|a| {
                        pat_uses_elab_names(&a.pattern.item, view)
                            || sst_uses_elab_names(&a.body.item, imported_elab_syms, view)
                    })
            }
            Base::Label(_, _) => view.has_contracts,
            Base::Lit(_)
            | Base::Wildcard
            | Base::Builtin(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::TypeDecl(_)
            | Base::Trait(_)
            | Base::Impl(_)
            | Base::Use(_)
            | Base::Pub(_) => false,
        },
        SST::ScopedLambda(l) => {
            pat_uses_elab_names(&l.arg.item, view)
                || sst_uses_elab_names(&l.body.item, imported_elab_syms, view)
        }
        SST::ScopedDefer(l) => sst_uses_elab_names(&l.body.item, imported_elab_syms, view),
        SST::ScopedModule(m) => sst_uses_elab_names(&m.body.item, imported_elab_syms, view),
        SST::ScopedHandle(h) => {
            sst_uses_elab_names(&h.body.item, imported_elab_syms, view)
                || h.arms.iter().any(|a| {
                    let eff_hit = match &a.matcher {
                        crate::construct::tree::HandleArmMatch::Effect(e) => {
                            sst_uses_elab_names(&e.item, imported_elab_syms, view)
                        }
                        _ => false,
                    };
                    eff_hit
                        || pat_uses_elab_names(&a.pattern.item, view)
                        || a.guard
                            .as_ref()
                            .is_some_and(|g| sst_uses_elab_names(&g.item, imported_elab_syms, view))
                        || sst_uses_elab_names(&a.body.item, imported_elab_syms, view)
                })
        }
        SST::ScopedRestart(r) => {
            sst_uses_elab_names(&r.body.item, imported_elab_syms, view)
                || r.arms.iter().any(|a| {
                    pat_uses_elab_names(&a.pattern.item, view)
                        || sst_uses_elab_names(&a.body.item, imported_elab_syms, view)
                })
        }
    }
}

fn sst_references_external_trait_or_contract(
    sst: &SST,
    meta: &crate::compiler::hoist::HoistMeta,
    deps: &[DepInput<'_>],
    has_outer: bool,
    rebind_count: usize,
) -> bool {
    let view = ElabNamesView::new(deps);
    if view.is_empty() {
        return false;
    }
    let body = if has_outer {
        match sst {
            SST::ScopedLambda(l) => &l.body.item,
            other => other,
        }
    } else {
        sst
    };
    let mut imported_elab_syms: HashSet<UniqueSymbol> = HashSet::new();
    if rebind_count > 0 {
        if let SST::Base(Base::Block(stmts)) = body {
            let split = rebind_count.min(stmts.len());
            for stmt in &stmts[..split] {
                if let SST::Base(Base::Assign(pat, rhs)) = &stmt.item {
                    if let Pattern::Symbol(sym) = pat.item {
                        if is_dep_rebind_rhs(&rhs.item, meta)
                            && meta
                                .symbol_names
                                .get(&sym)
                                .is_some_and(|n| view.contains_open_name(n))
                        {
                            imported_elab_syms.insert(sym);
                        }
                    }
                }
            }
            return stmts[split..]
                .iter()
                .any(|stmt| sst_uses_elab_names(&stmt.item, &imported_elab_syms, &view));
        }
    }
    sst_uses_elab_names(body, &imported_elab_syms, &view)
}

fn intern_const_u16(lam: &mut Lambda, data: Data, span: &Span) -> Result<u16, Syntax> {
    let idx = lam.index_data(data);
    u16::try_from(idx)
        .map_err(|_| Syntax::error("Linked lambda constant pool exceeds u16::MAX", span))
}

type DepLinkBuilder<'a> = &'a dyn Fn(&[usize]) -> Result<(Vec<LinkNode>, Vec<u16>), Syntax>;

fn collect_pat_unique_syms(pat: &Pattern<UniqueSymbol>, out: &mut HashSet<UniqueSymbol>) {
    match pat {
        Pattern::Wildcard | Pattern::Lit(_) => {}
        Pattern::Symbol(s) => {
            out.insert(*s);
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pat_unique_syms(&inner.item, out);
        }
        Pattern::As(alias, inner) => {
            out.insert(alias.item);
            collect_pat_unique_syms(&inner.item, out);
        }
        Pattern::Tuple(elems) => {
            for e in elems {
                collect_pat_unique_syms(&e.item, out);
            }
        }
        Pattern::List { head, rest } => {
            for h in head {
                collect_pat_unique_syms(&h.item, out);
            }
            if let Some(r) = rest {
                collect_pat_unique_syms(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pat_unique_syms(&p.item, out);
            }
        }
        Pattern::Or(alts) => {
            for a in alts {
                collect_pat_unique_syms(&a.item, out);
            }
        }
    }
}

fn sst_references_any_symbol(sst: &SST, targets: &HashSet<UniqueSymbol>) -> bool {
    match sst {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => sl
            .scope
            .nonlocals
            .as_slice()
            .iter()
            .any(|s| targets.contains(s)),
        SST::ScopedModule(sm) => sm
            .scope
            .nonlocals
            .as_slice()
            .iter()
            .any(|s| targets.contains(s)),
        SST::ScopedHandle(sh) => {
            sh.body_scope
                .nonlocals
                .as_slice()
                .iter()
                .any(|s| targets.contains(s))
                || sh
                    .dispatch_scope
                    .nonlocals
                    .as_slice()
                    .iter()
                    .any(|s| targets.contains(s))
        }
        SST::ScopedRestart(sr) => {
            sr.body_scope
                .nonlocals
                .as_slice()
                .iter()
                .any(|s| targets.contains(s))
                || sr
                    .dispatch_scope
                    .nonlocals
                    .as_slice()
                    .iter()
                    .any(|s| targets.contains(s))
        }
        SST::Base(base) => match base {
            Base::Symbol(s) => targets.contains(s),
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => false,
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                    sst_references_any_symbol(&predicate.item, targets)
                }
                crate::construct::tree::TypeDeclBody::Record {
                    contract: Some(c), ..
                } => sst_references_any_symbol(&c.predicate.item, targets),
                _ => false,
            },
            Base::Impl(decl) => decl
                .methods
                .iter()
                .any(|(_, _, e)| sst_references_any_symbol(&e.item, targets)),
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().any(|x| sst_references_any_symbol(&x.item, targets))
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => fs
                .iter()
                .any(|(_, v)| sst_references_any_symbol(&v.item, targets)),
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                sst_references_any_symbol(&b.item, targets)
                    || fs
                        .iter()
                        .any(|(_, v)| sst_references_any_symbol(&v.item, targets))
            }
            Base::Field(r, _)
            | Base::Module(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => sst_references_any_symbol(&r.item, targets),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                sst_references_any_symbol(&a.item, targets)
                    || sst_references_any_symbol(&b.item, targets)
            }
            Base::If(c, t, e) => {
                sst_references_any_symbol(&c.item, targets)
                    || sst_references_any_symbol(&t.item, targets)
                    || sst_references_any_symbol(&e.item, targets)
            }
            Base::Match(s, arms) => {
                sst_references_any_symbol(&s.item, targets)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| sst_references_any_symbol(&g.item, targets))
                            || sst_references_any_symbol(&a.body.item, targets)
                    })
            }
            Base::Handle { body, arms, .. } => {
                sst_references_any_symbol(&body.item, targets)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(e)
                            if sst_references_any_symbol(&e.item, targets))
                            || a.guard
                                .as_ref()
                                .is_some_and(|g| sst_references_any_symbol(&g.item, targets))
                            || sst_references_any_symbol(&a.body.item, targets)
                    })
            }
            Base::Restart { body, arms } => {
                sst_references_any_symbol(&body.item, targets)
                    || arms
                        .iter()
                        .any(|a| sst_references_any_symbol(&a.body.item, targets))
            }
        },
    }
}

/// Drops pure-initialization dependency parameters (such as `prelude.kk`) after
/// trait/contract elaboration when zero runtime bindings, trait dictionaries,
/// or contract checks from those dependencies are referenced in the final SST.
///
/// This keeps self-contained scripts and `.kkb` artifacts free of unused
/// ~115 KiB prelude payloads and eliminates unnecessary prelude startup cost.
fn prune_unused_pure_deps(
    mut sst: Spanned<SST>,
    mut scope: crate::construct::scope::Scope,
    active_dep_indices: &mut Vec<usize>,
    deps: &[DepInput<'_>],
    has_outer: bool,
    has_globals: bool,
) -> (Spanned<SST>, crate::construct::scope::Scope) {
    if !has_outer || active_dep_indices.is_empty() {
        return (sst, scope);
    }
    if !active_dep_indices
        .iter()
        .all(|&i| deps[i].interface.is_pure_init || deps[i].interface.is_builtin_std)
    {
        return (sst, scope);
    }
    let SST::ScopedLambda(ref mut outer) = sst.item else {
        return (sst, scope);
    };
    let mut dep_syms = HashSet::new();
    if has_globals {
        let Pattern::Tuple(ref elems) = outer.arg.item else {
            return (sst, scope);
        };
        if elems.len() != 2 {
            return (sst, scope);
        }
        collect_pat_unique_syms(&elems[0].item, &mut dep_syms);
    } else {
        collect_pat_unique_syms(&outer.arg.item, &mut dep_syms);
    }
    if dep_syms.is_empty() || sst_references_any_symbol(&outer.body.item, &dep_syms) {
        return (sst, scope);
    }
    active_dep_indices.clear();
    if has_globals {
        if let SST::ScopedLambda(ref mut outer) = sst.item {
            if let crate::construct::tree::PatternParts::Tuple(mut elems) =
                core::mem::replace(&mut outer.arg.item, Pattern::Wildcard).into_parts()
            {
                let globals_pat = elems.pop().expect("checked len == 2");
                outer.arg = globals_pat;
            }
        }
        (sst, scope)
    } else {
        let crate::construct::tree::SstParts::ScopedLambda(outer) = sst.item.into_parts() else {
            unreachable!()
        };
        scope = outer.scope;
        (*outer.body, scope)
    }
}

/// Compiles or type-checks a user `AST` against pre-compiled [`CompiledModule`]
/// dependencies (`prelude`, requested `std.*`, optional sibling modules) and
/// optional host globals.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_unit_with_deps<'a>(
    user_ast: Spanned<AST>,
    mut symbols: HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
    dep_link_builder: DepLinkBuilder<'_>,
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    run_typecheck: bool,
) -> Result<(Arc<Lambda>, Option<InferredType>), Syntax> {
    let user_span = user_ast.span.clone();
    let (
        wrapped_ast,
        mut active_dep_indices,
        external_shapes,
        external_deps,
        has_outer,
        rebind_count,
    ) = build_wrapped_ast(
        user_ast,
        &mut symbols,
        deps,
        host_global_names,
        false,
        !run_typecheck,
    );
    let has_globals = !host_global_names.is_empty();

    let cst = Desugarer::desugar(wrapped_ast)?;
    let (sst, scope, meta, _) =
        Hoister::hoist_with_external_shapes(cst, symbols, external_shapes, has_outer)?;

    let ext_needs_traits = !run_typecheck
        && sst_references_external_trait_or_contract(&sst.item, &meta, deps, has_outer, rebind_count);

    let check_opts = || ExternalCheckOptions {
        module_id: None,
        global_tys,
        host_effect_sigs,
        external_deps: &external_deps,
        has_synthetic_outer_lambda: has_outer,
        enable_side_table: false,
        extract_module: None,
    };
    let prune = |sst, scope, active: &mut Vec<usize>| {
        prune_unused_pure_deps(sst, scope, active, deps, has_outer, has_globals)
    };

    let (entry_lambda, inferred) =
        if run_typecheck || sst_contains_trait_or_impl(&sst.item) || ext_needs_traits {
            let mut out = Unifier::check_with_external_deps(&sst, &meta, check_opts())?;
            let mut next_sym = out.next_synthetic_sym;
            let (sst, scope) = if !out.trait_plan.is_empty() || sst_contains_trait_or_impl(&sst.item) {
                elaborate::elaborate_traits(sst, scope, &mut out.trait_plan, &mut next_sym)
            } else {
                (sst, scope)
            };
            let field_slots = Arc::new(out.trait_plan.field_slots);
            let (sst, scope) = prune(sst, scope, &mut active_dep_indices);
            let lam =
                Compiler::compile_with_hints(sst, scope, Arc::new(out.float_spans), field_slots)?;
            (lam, run_typecheck.then_some(out.inferred))
        } else if sst_contains_decimal(&sst.item) {
            let float_spans = Unifier::check_with_external_deps(&sst, &meta, check_opts())
                .map(|o| o.float_spans)
                .unwrap_or_default();
            let (sst, scope) = prune(sst, scope, &mut active_dep_indices);
            let lam = Compiler::compile_with_float_spans(sst, scope, Arc::new(float_spans))?;
            (lam, None)
        } else {
            let (sst, scope) = prune(sst, scope, &mut active_dep_indices);
            (compile_sst(sst, scope)?, None)
        };

    let (nodes, entry_dep_locals) = dep_link_builder(&active_dep_indices)?;
    let linked = link_module_graph(
        &nodes,
        entry_lambda,
        &entry_dep_locals,
        host_global_names.len(),
        &user_span,
    )?;
    Ok((linked, inferred))
}

/// Type-checks a user `AST` against pre-compiled external dependencies without
/// compiling bytecode (used by `typecheck_with_prelude*` and `Host::check_source`).
#[inline(never)]
pub(crate) fn typecheck_unit_with_deps<'a>(
    user_ast: Spanned<AST>,
    mut symbols: HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
) -> Result<(InferredType, HashSet<crate::common::SpanKey>), Syntax> {
    let (wrapped_ast, _active, external_shapes, external_deps, has_outer, _) =
        build_wrapped_ast(user_ast, &mut symbols, deps, host_global_names, false, false);
    let cst = Desugarer::desugar(wrapped_ast)?;
    let (sst, _scope, meta, _) =
        Hoister::hoist_with_external_shapes(cst, symbols, external_shapes, has_outer)?;
    let out = Unifier::check_with_external_deps(
        &sst,
        &meta,
        ExternalCheckOptions {
            module_id: None,
            global_tys,
            host_effect_sigs,
            external_deps: &external_deps,
            has_synthetic_outer_lambda: has_outer,
            enable_side_table: false,
            extract_module: None,
        },
    )?;
    Ok((out.inferred, out.float_spans))
}

/// Runs the front-end inspection pipeline on a user `TokenTree` against
/// pre-compiled `prelude` + requested `std.*` interfaces, preserving partial
/// `env_schemes` and [`TypedSideTable`] on errors.
#[inline(never)]
pub(crate) fn inspect_unit_with_deps<'a>(
    user_ast: Spanned<AST>,
    mut symbols: HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
) -> Result<SeparateInspectOutput, Syntax> {
    let (wrapped_ast, _active, external_shapes, external_deps, has_outer, _) =
        build_wrapped_ast(user_ast, &mut symbols, deps, &[], false, false);
    let cst = Desugarer::desugar(wrapped_ast)?;
    let (sst, _scope, meta, _) =
        Hoister::hoist_with_external_shapes(cst, symbols, external_shapes, has_outer)?;
    let (result, env_schemes, side_table) =
        Unifier::check_for_inspect_with_external_deps(&sst, &meta, &external_deps, has_outer);
    let user_sst = if has_outer && matches!(sst.item, SST::ScopedLambda(_)) {
        match sst.item.into_parts() {
            crate::construct::tree::SstParts::ScopedLambda(sl) => *sl.body,
            _ => unreachable!(),
        }
    } else {
        sst
    };
    Ok(SeparateInspectOutput {
        sst: user_sst,
        meta,
        env_schemes,
        side_table,
        result,
    })
}

/// Pre-read representation of a multi-file [`Module`] tree so every `.kk` file
/// is lexed and read **once** (eliminating double-lexing during topological sort).
struct PreReadModule<'a> {
    module: &'a Module,
    tree: Spanned<TokenTree>,
    children: Vec<(String, PreReadModule<'a>)>,
    std_needs: crate::prelude::StdNeeds,
}

impl<'a> PreReadModule<'a> {
    fn read_tree(module: &'a Module, detect_std: bool) -> Result<Self, Syntax> {
        let tokens = Lexer::lex(Arc::clone(module.source()))?;
        let std_needs = if detect_std {
            tokens_std_needs(&tokens)
        } else {
            crate::prelude::StdNeeds::default()
        };
        let tree = Reader::read(tokens)?;
        let mut seen = HashSet::new();
        let mut children = Vec::with_capacity(module.children().len());
        for child in module.children() {
            let name = child.name().ok_or_else(|| {
                Syntax::error_no_note(&format!(
                    "Could not derive module name from path `{}`",
                    child.source().path_display()
                ))
            })?;
            if !seen.insert(name.clone()) {
                return Err(Syntax::error_no_note(&format!(
                    "Duplicate child module name `{}` (both `{}.kk` and `{}/main.kk` exist)",
                    name, name, name
                )));
            }
            children.push((name, Self::read_tree(child, detect_std)?));
        }
        Ok(PreReadModule {
            module,
            tree,
            children,
            std_needs,
        })
    }

    fn collect_uses(&self, out: &mut Vec<(String, Span)>) {
        out.extend(collect_top_level_uses_from_tree(&self.tree));
        for (_, child) in &self.children {
            child.collect_uses(out);
        }
    }

    fn total_std_needs(&self) -> crate::prelude::StdNeeds {
        let mut acc = self.std_needs;
        for (_, child) in &self.children {
            acc = acc.union(child.total_std_needs());
        }
        acc.with_transitive()
    }

    fn collect_all_idents(&self, out: &mut HashSet<String>) {
        collect_tree_idents(&self.tree.item, out);
        for (_, child) in &self.children {
            child.collect_all_idents(out);
        }
    }
}

fn collect_tree_idents(tree: &TokenTree, out: &mut HashSet<String>) {
    match tree {
        TokenTree::Block(lines) | TokenTree::Brace(lines) | TokenTree::NsBrace(_, lines) => {
            for line in lines {
                for tok in &line.item {
                    collect_tree_idents(&tok.item, out);
                }
            }
        }
        TokenTree::Set(items) | TokenTree::List(items) | TokenTree::Form(items) => {
            for tok in items {
                collect_tree_idents(&tok.item, out);
            }
        }
        TokenTree::Iden(s) | TokenTree::Label(s) => {
            out.insert(s.clone());
        }
        TokenTree::Op(_, _) | TokenTree::Lit(_) => {}
    }
}

/// Topologically orders sibling modules using Kahn's algorithm with
/// deterministic alphabetical tie-breaking, returning a clear circular-import
/// diagnostic if a cycle exists.
fn topo_sort_siblings(children: &[(String, PreReadModule<'_>)]) -> Result<Vec<usize>, Syntax> {
    let name_to_idx: HashMap<&str, usize> = children
        .iter()
        .enumerate()
        .map(|(i, (n, _))| (n.as_str(), i))
        .collect();
    let mut in_degree: Vec<usize> = vec![0; children.len()];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); children.len()];
    let mut use_spans: HashMap<usize, Span> = HashMap::new();

    for (idx, (name, node)) in children.iter().enumerate() {
        // Isolated external dependencies only depend on their own nested children,
        // never on outer consumer siblings.
        if node.module.is_isolated_scope() {
            continue;
        }
        let mut all_uses = Vec::new();
        node.collect_uses(&mut all_uses);
        let mut seen_deps = BTreeSet::new();
        for (dep, span) in all_uses {
            if dep != *name {
                if let Some(&dep_idx) = name_to_idx.get(dep.as_str()) {
                    // Non-root siblings can never depend on `root_only` (`[dev-dependencies]`).
                    if children[dep_idx].1.module.is_root_only() {
                        continue;
                    }
                    if seen_deps.insert(dep_idx) {
                        in_degree[idx] += 1;
                        dependents[dep_idx].push(idx);
                        use_spans.entry(idx).or_insert(span);
                    }
                }
            }
        }
    }

    let mut ready: BTreeSet<(String, usize)> = in_degree
        .iter()
        .enumerate()
        .filter(|(_, &d)| d == 0)
        .map(|(i, _)| (children[i].0.clone(), i))
        .collect();
    let mut ordered = Vec::with_capacity(children.len());

    while let Some((_, next_idx)) = ready.iter().next().cloned() {
        ready.remove(&(children[next_idx].0.clone(), next_idx));
        ordered.push(next_idx);
        for &dep_of in &dependents[next_idx] {
            in_degree[dep_of] -= 1;
            if in_degree[dep_of] == 0 {
                ready.insert((children[dep_of].0.clone(), dep_of));
            }
        }
    }

    if ordered.len() != children.len() {
        let mut cyclic: Vec<(String, usize)> = in_degree
            .iter()
            .enumerate()
            .filter(|(_, &d)| d > 0)
            .map(|(i, _)| (children[i].0.clone(), i))
            .collect();
        cyclic.sort_by(|a, b| a.0.cmp(&b.0));
        let names: Vec<&str> = cyclic.iter().map(|(n, _)| n.as_str()).collect();
        let message = format!(
            "Circular top-level `use` import between modules: {}",
            names.join(", ")
        );
        if let Some(span) = cyclic.first().and_then(|(_, idx)| use_spans.get(idx)) {
            return Err(Syntax::error(&message, span));
        }
        return Err(Syntax::error_no_note(&message));
    }

    Ok(ordered)
}

/// Tracks initialized runtime modules inside a single [`link_module_graph`] plan
/// so every [`ModuleId`] (prelude, each `std.*`, and each sibling `.kk` module
/// across diamond imports) runs its `init_lambda` **at most once**.
#[derive(Default)]
pub(crate) struct LinkGraphBuilder {
    nodes: Vec<LinkNode>,
    module_slots: HashMap<ModuleId, u16>,
    std_bundle_slot: Option<u16>,
    /// `Arc::as_ptr(&init_lambda) as usize` set for compiler-verified modules.
    verified_ptrs: HashSet<usize>,
}

impl LinkGraphBuilder {
    pub(crate) fn with_verified_ptrs(verified_ptrs: HashSet<usize>) -> Self {
        Self {
            nodes: Vec::new(),
            module_slots: HashMap::new(),
            std_bundle_slot: None,
            verified_ptrs,
        }
    }

    pub(crate) fn ensure_module(
        &mut self,
        compiled: &CompiledModule,
        all_by_id: &HashMap<ModuleId, Arc<CompiledModule>>,
        std_bundle_modules: Option<&[(crate::prelude::StdMod, Arc<CompiledModule>)]>,
        std_bundle_id: Option<ModuleId>,
    ) -> Result<u16, Syntax> {
        if let Some(&slot) = self.module_slots.get(&compiled.interface.id) {
            return Ok(slot);
        }
        let mut arg_locals = Vec::with_capacity(compiled.interface.dep_order.len());
        for (dep_name, dep_id) in &compiled.interface.dep_order {
            let is_std_bundle = std_bundle_id == Some(*dep_id)
                || dep_name.strip_prefix(DEP_PARAM_PREFIX) == Some("std");
            let slot = if is_std_bundle {
                self.ensure_std_bundle(
                    std_bundle_modules.unwrap_or(&[]),
                    all_by_id,
                )?
            } else if let Some(dep_mod) = all_by_id.get(dep_id) {
                self.ensure_module(dep_mod, all_by_id, std_bundle_modules, std_bundle_id)?
            } else {
                return Err(Syntax::error_no_note(&format!(
                    "Linker error: missing compiled module dependency `{}` required by `{}`",
                    dep_name, compiled.interface.canonical_name
                )));
            };
            arg_locals.push(slot);
        }
        let slot = u16::try_from(self.nodes.len()).map_err(|_| {
            Syntax::error_no_note("Linked module graph exceeds maximum 65,535 module slots")
        })?;
        let preverified = self
            .verified_ptrs
            .contains(&(Arc::as_ptr(&compiled.init_lambda) as usize));
        self.nodes.push(LinkNode::InitModule {
            lambda: Arc::clone(&compiled.init_lambda),
            arg_locals,
            preverified,
        });
        self.module_slots.insert(compiled.interface.id, slot);
        Ok(slot)
    }

    pub(crate) fn ensure_std_bundle(
        &mut self,
        std_mods: &[(crate::prelude::StdMod, Arc<CompiledModule>)],
        all_by_id: &HashMap<ModuleId, Arc<CompiledModule>>,
    ) -> Result<u16, Syntax> {
        if let Some(slot) = self.std_bundle_slot {
            return Ok(slot);
        }
        let mut entries = Vec::with_capacity(std_mods.len());
        for (which, compiled) in std_mods {
            let mod_slot = self.ensure_module(compiled, all_by_id, None, None)?;
            let sub_name = which.submod_name().to_string();
            entries.push((
                sub_name.clone(),
                mod_slot,
                vec!["std".to_string(), sub_name],
            ));
        }
        let slot = u16::try_from(self.nodes.len()).map_err(|_| {
            Syntax::error_no_note("Linked module graph exceeds maximum 65,535 module slots")
        })?;
        self.nodes.push(LinkNode::BuildRecord(entries));
        self.std_bundle_slot = Some(slot);
        Ok(slot)
    }

    pub(crate) fn finish(self) -> Vec<LinkNode> {
        self.nodes
    }
}

/// Compiles a multi-file [`Module`] tree using true separate module compilation
/// backed by an optional [`ModuleCache`], pre-compiled `prelude`, and
/// individually cached `std.*` modules.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_tree_separate(
    module: &Module,
    use_prelude: bool,
    allow_user_macros: bool,
    run_typecheck: bool,
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    cache: Option<&mut ModuleCache>,
) -> Result<(Arc<Lambda>, Option<InferredType>), Syntax> {
    let mut local_cache = ModuleCache::new();
    let cache = cache.unwrap_or(&mut local_cache);

    let pre_read = PreReadModule::read_tree(module, use_prelude)?;
    let total_std = pre_read.total_std_needs();
    let extra_fp = host_globals_fingerprint(host_global_names, global_tys);
    let _ = extra_fp;

    let mut all_by_id: HashMap<ModuleId, Arc<CompiledModule>> = HashMap::new();
    let mut verified_ptrs: HashSet<usize> = HashSet::new();
    let prelude_mod = if use_prelude {
        let p = crate::prelude::cached_prelude_module();
        verified_ptrs.insert(Arc::as_ptr(&p.init_lambda) as usize);
        all_by_id.insert(p.interface.id, Arc::clone(&p));
        Some(p)
    } else {
        None
    };

    let std_mods = if use_prelude && total_std.any() {
        let list = crate::prelude::cached_std_modules(total_std);
        for (_, m) in &list {
            verified_ptrs.insert(Arc::as_ptr(&m.init_lambda) as usize);
            all_by_id.insert(m.interface.id, Arc::clone(m));
        }
        list
    } else {
        Vec::new()
    };

    let std_bundle_iface = if !std_mods.is_empty() {
        Some(crate::prelude::build_std_bundle_interface(&std_mods))
    } else {
        None
    };

    let base_macros =
        crate::prelude::build_inherited_macros(prelude_mod.as_deref(), &std_mods);

    // Compile all child modules separately in topological order, caching each by
    // content-addressed `ModuleId`.
    let mut sibling_macros = base_macros.clone();
    let mut compiled_siblings: Vec<(String, Arc<CompiledModule>)> = Vec::new();
    compile_children_separate(
        &pre_read.children,
        "",
        use_prelude,
        allow_user_macros,
        &prelude_mod,
        &std_mods,
        &std_bundle_iface,
        &base_macros,
        &mut sibling_macros,
        &mut compiled_siblings,
        &mut all_by_id,
        &mut verified_ptrs,
        cache,
    )?;

    // Compile the root module against prelude + requested std.* + compiled siblings + host globals.
    let deps = build_dep_inputs(
        prelude_mod.as_deref(),
        &std_mods,
        std_bundle_iface.as_ref(),
        &compiled_siblings,
    );
    let (expanded_root, _) =
        Expander::expand_with_options(pre_read.tree, &sibling_macros, false, allow_user_macros)?;
    let mut root_symbols = HashMap::new();
    let external_grammars = external_grammars_from_deps(&deps, &expanded_root.span)?;
    let (root_ast, _) = Parser::parse_with_symbols_and_grammars(
        expanded_root,
        &mut root_symbols,
        external_grammars,
        false,
    )?;

    let std_bundle_id = std_bundle_iface.as_ref().map(|i| i.id);
    let dep_link_builder =
        |active_indices: &[usize]| -> Result<(Vec<LinkNode>, Vec<u16>), Syntax> {
            let mut builder = LinkGraphBuilder::with_verified_ptrs(verified_ptrs.clone());
            let mut entry_locals = Vec::with_capacity(active_indices.len());
            for &idx in active_indices {
                let dep_id = deps[idx].interface.id;
                let slot = if std_bundle_id == Some(dep_id) {
                    builder.ensure_std_bundle(&std_mods, &all_by_id)?
                } else if let Some(cm) = all_by_id.get(&dep_id) {
                    builder.ensure_module(cm, &all_by_id, Some(&std_mods), std_bundle_id)?
                } else {
                    return Err(Syntax::error_no_note(&format!(
                        "Linker error: missing compiled module dependency `{}`",
                        deps[idx].param_name
                    )));
                };
                entry_locals.push(slot);
            }
            Ok((builder.finish(), entry_locals))
        };

    compile_unit_with_deps(
        root_ast,
        root_symbols,
        &deps,
        &dep_link_builder,
        host_global_names,
        global_tys,
        host_effect_sigs,
        run_typecheck,
    )
}

#[allow(clippy::too_many_arguments, clippy::only_used_in_recursion)]
fn compile_children_separate(
    children: &[(String, PreReadModule<'_>)],
    path_prefix: &str,
    use_prelude: bool,
    allow_user_macros: bool,
    prelude_mod: &Option<Arc<CompiledModule>>,
    std_mods: &[(crate::prelude::StdMod, Arc<CompiledModule>)],
    std_bundle_iface: &Option<ModuleInterface>,
    base_macros: &MacroModule,
    inherited_macros: &mut MacroModule,
    visible_siblings: &mut Vec<(String, Arc<CompiledModule>)>,
    all_by_id: &mut HashMap<ModuleId, Arc<CompiledModule>>,
    verified_ptrs: &mut HashSet<usize>,
    cache: &mut ModuleCache,
) -> Result<(), Syntax> {
    if children.is_empty() {
        return Ok(());
    }
    let order = topo_sort_siblings(children)?;
    let mut root_only_siblings: Vec<(String, Arc<CompiledModule>)> = Vec::new();
    let mut root_only_macros: Vec<(String, MacroModule)> = Vec::new();
    // Phase 1: non-root_only isolated runtime deps; Phase 2: local siblings; Phase 3: root_only dev-deps.
    let mut phased_order: Vec<usize> = Vec::with_capacity(order.len());
    phased_order.extend(
        order
            .iter()
            .copied()
            .filter(|&i| children[i].1.module.is_isolated_scope() && !children[i].1.module.is_root_only()),
    );
    phased_order.extend(
        order
            .iter()
            .copied()
            .filter(|&i| !children[i].1.module.is_isolated_scope() && !children[i].1.module.is_root_only()),
    );
    phased_order.extend(
        order
            .iter()
            .copied()
            .filter(|&i| children[i].1.module.is_root_only()),
    );

    for idx in phased_order {
        let (ref name, ref node) = children[idx];
        let canonical = if path_prefix.is_empty() {
            name.clone()
        } else {
            format!("{}.{}", path_prefix, name)
        };

        // Isolated package dependencies start from clean prelude/std scope and
        // see only their own nested `node.children`, never outer consumer siblings.
        let mut inner_macros = if node.module.is_isolated_scope() {
            base_macros.clone()
        } else {
            inherited_macros.clone()
        };
        let mut inner_siblings = if node.module.is_isolated_scope() {
            Vec::new()
        } else {
            visible_siblings.clone()
        };
        if !node.children.is_empty() {
            compile_children_separate(
                &node.children,
                &canonical,
                use_prelude,
                allow_user_macros,
                prelude_mod,
                std_mods,
                std_bundle_iface,
                base_macros,
                &mut inner_macros,
                &mut inner_siblings,
                all_by_id,
                verified_ptrs,
                cache,
            )?;
        }

        // Filter visible siblings and `std.*` modules down to only those
        // potentially referenced by this module (plus transitive dependencies
        // of referenced siblings) so unrelated sibling edits never invalidate
        // this module's content-addressed `ModuleId`.
        let mut node_idents = HashSet::new();
        node.collect_all_idents(&mut node_idents);
        let mut needed_sib_ids: HashSet<ModuleId> = HashSet::new();
        for (sib_name, sib_mod) in &inner_siblings {
            if node_idents.contains(sib_name) {
                needed_sib_ids.insert(sib_mod.interface.id);
                // Pull in transitive sibling dependencies (e.g. if a macro from
                // `sib_mod` expands to references against its own dependencies).
                let mut stack: Vec<ModuleId> = sib_mod
                    .interface
                    .dep_order
                    .iter()
                    .map(|(_, id)| *id)
                    .collect();
                while let Some(dep_id) = stack.pop() {
                    if needed_sib_ids.insert(dep_id) {
                        if let Some(dm) = all_by_id.get(&dep_id) {
                            for (_, sub_id) in &dm.interface.dep_order {
                                stack.push(*sub_id);
                            }
                        }
                    }
                }
            }
        }
        let filtered_siblings: Vec<(String, Arc<CompiledModule>)> = inner_siblings
            .iter()
            .filter(|(sib_name, sib_mod)| {
                node_idents.contains(sib_name) || needed_sib_ids.contains(&sib_mod.interface.id)
            })
            .cloned()
            .collect();

        let node_std_needs = node.total_std_needs();
        let filtered_std_mods: Vec<(crate::prelude::StdMod, Arc<CompiledModule>)> =
            if use_prelude && node_std_needs.any() {
                let wanted = crate::prelude::cached_std_modules(node_std_needs);
                for (_, m) in &wanted {
                    verified_ptrs.insert(Arc::as_ptr(&m.init_lambda) as usize);
                    all_by_id
                        .entry(m.interface.id)
                        .or_insert_with(|| Arc::clone(m));
                }
                wanted
            } else {
                Vec::new()
            };
        let filtered_std_bundle = if !filtered_std_mods.is_empty() {
            Some(crate::prelude::build_std_bundle_interface(
                &filtered_std_mods,
            ))
        } else {
            None
        };

        let deps = build_dep_inputs(
            prelude_mod.as_deref(),
            &filtered_std_mods,
            filtered_std_bundle.as_ref(),
            &filtered_siblings,
        );
        let dep_ids: Vec<(&str, ModuleId)> = deps
            .iter()
            .map(|d| (d.param_name.as_str(), d.interface.id))
            .collect();
        let mod_id = ModuleId::compute(
            &canonical,
            node.module.source().contents.as_bytes(),
            &dep_ids,
            true,
            allow_user_macros,
            false,
            &[],
        );

        let (compiled, is_verified) = if let Some((hit, verified)) = cache.get_with_verified(&mod_id)
        {
            (hit, verified)
        } else {
            let built = Arc::new(compile_module_unit(
                Arc::clone(node.module.source()),
                &canonical,
                true,
                allow_user_macros,
                false,
                &inner_macros,
                &deps,
                Some(node.tree.clone()),
            )?);
            cache.insert_verified(Arc::clone(&built));
            (built, true)
        };
        if is_verified {
            verified_ptrs.insert(Arc::as_ptr(&compiled.init_lambda) as usize);
        }

        all_by_id.insert(compiled.interface.id, Arc::clone(&compiled));
        if node.module.is_root_only() {
            if !compiled.interface.macros.is_empty() {
                root_only_macros.push((name.clone(), compiled.interface.macros.clone()));
            }
            root_only_siblings.push((name.clone(), compiled));
        } else {
            if !compiled.interface.macros.is_empty() {
                inherited_macros
                    .hidden_submodules
                    .insert(name.clone(), compiled.interface.macros.clone());
            }
            visible_siblings.push((name.clone(), compiled));
        }
    }
    for (name, macs) in root_only_macros {
        inherited_macros.hidden_submodules.insert(name, macs);
    }
    visible_siblings.extend(root_only_siblings);
    Ok(())
}

/// Builds the ordered [`DepInput`] slice for a consumer unit given optional
/// prelude interface, individually loaded `std.*` modules, synthetic `std`
/// bundle, and visible sibling modules.
pub(crate) fn build_dep_inputs_with_prelude_iface<'a>(
    prelude_iface: Option<&'a ModuleInterface>,
    std_mods: &'a [(crate::prelude::StdMod, Arc<CompiledModule>)],
    std_bundle_iface: Option<&'a ModuleInterface>,
    siblings: &'a [(String, Arc<CompiledModule>)],
) -> Vec<DepInput<'a>> {
    let mut deps = Vec::new();
    if let Some(p_iface) = prelude_iface {
        deps.push(DepInput {
            param_name: format!("{}prelude", DEP_PARAM_PREFIX),
            interface: p_iface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: prelude_source(),
                only_fields: None,
            },
        });
    }
    for (which, m) in std_mods {
        // Expose top-level types and top-level effects (e.g. `Write`, `Exit`,
        // `Par-Map`, `Os-Args`, `Exec-Proc`, `Term-Enter-Raw`) directly into
        // root scope without rebinding `std` itself (handled by `StdRoot`).
        let top_non_std_fields: Vec<String> = m
            .interface
            .value_schemes
            .keys()
            .filter(|k| k.as_str() != "std")
            .cloned()
            .collect();
        deps.push(DepInput {
            param_name: format!("{}std_{}", DEP_PARAM_PREFIX, which.submod_name()),
            interface: &m.interface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: which.source(),
                only_fields: Some(top_non_std_fields),
            },
        });
    }
    if let Some(bundle) = std_bundle_iface {
        deps.push(DepInput {
            param_name: format!("{}std", DEP_PARAM_PREFIX),
            interface: bundle,
            kind: DepBindingKind::StdRoot {
                span_source: crate::prelude::empty_std_source(),
            },
        });
    }
    for (sib_name, sib_mod) in siblings {
        deps.push(DepInput {
            param_name: hidden_mod_name(sib_name),
            interface: &sib_mod.interface,
            kind: DepBindingKind::SiblingMod {
                sibling_name: sib_name.as_str(),
            },
        });
    }
    deps
}

/// Builds the ordered [`DepInput`] slice for a consumer unit given optional
/// prelude, individually loaded `std.*` modules, synthetic `std` bundle, and
/// visible sibling modules.
pub(crate) fn build_dep_inputs<'a>(
    prelude_mod: Option<&'a CompiledModule>,
    std_mods: &'a [(crate::prelude::StdMod, Arc<CompiledModule>)],
    std_bundle_iface: Option<&'a ModuleInterface>,
    siblings: &'a [(String, Arc<CompiledModule>)],
) -> Vec<DepInput<'a>> {
    build_dep_inputs_with_prelude_iface(
        prelude_mod.map(|p| &p.interface),
        std_mods,
        std_bundle_iface,
        siblings,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{common::Closure, vm::fiber::Fiber};

    #[test]
    fn open_dep_contracted_adt_ctor_enforces_contract_without_typecheck() {
        let dep_src = Source::source(
            r#"
type Pos = Int where x -> x > 0
type Boxed = | Mk-Box Pos
"#,
        );
        let dep_mod = compile_module_unit(
            Arc::clone(&dep_src),
            "boxdep",
            false,
            true,
            false,
            &MacroModule::default(),
            &[],
            None,
        )
        .expect("compile contracted ADT dep");

        let deps = [DepInput {
            param_name: format!("{}boxdep", DEP_PARAM_PREFIX),
            interface: &dep_mod.interface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: dep_src,
                only_fields: None,
            },
        }];

        let eval_unchecked = |src_text: &str| {
            let src = Source::source(src_text);
            let tokens = Lexer::lex(src).expect("lex");
            let tree = Reader::read(tokens).expect("read");
            let mut symbols = HashMap::new();
            let (ast, _) = Parser::parse_with_symbols_and_grammars(
                tree,
                &mut symbols,
                ExternalModuleGrammars::default(),
                false,
            )
            .expect("parse");
            let (lam, _) = compile_unit_with_deps(
                ast,
                symbols,
                &deps,
                &|active| {
                    let mut nodes = Vec::new();
                    let mut locals = Vec::new();
                    for &idx in active {
                        assert_eq!(idx, 0);
                        nodes.push(LinkNode::InitModule {
                            lambda: Arc::clone(&dep_mod.init_lambda),
                            arg_locals: Vec::new(),
                            preverified: true,
                        });
                        locals.push(0u16);
                    }
                    Ok((nodes, locals))
                },
                &[],
                &BTreeMap::new(),
                &BTreeMap::new(),
                false,
            )
            .expect("compile unchecked");
            Fiber::init(Closure::wrap(lam))
                .with_step_budget(100_000)
                .eval()
        };

        // Direct constructor application with invalid payload must fire the
        // runtime contract check even with `run_typecheck == false` and no `use`.
        let bad = eval_unchecked("Mk-Box -1");
        assert!(
            bad.is_err(),
            "contracted ADT constructor Mk-Box -1 must fail runtime contract under unchecked compile"
        );

        // First-class constructor value must also enforce the contract.
        let bad_fc = eval_unchecked("f = Mk-Box\nf -1");
        assert!(
            bad_fc.is_err(),
            "first-class contracted ADT constructor must fail runtime contract under unchecked compile"
        );

        // Valid payload succeeds.
        let ok = eval_unchecked("Mk-Box 7").expect("valid payload must succeed");
        assert_eq!(ok, Data::label("Mk-Box", Data::Integer(7)));
    }

    #[test]
    fn build_wrapped_ast_elides_prelude_on_simple_script_and_retains_on_cross_dep_constrained_field() {
        let prelude_iface = crate::prelude::cached_prelude_interface();
        let stream_mod = crate::prelude::cached_std_module(crate::prelude::StdMod::Stream);
        let std_bundle = crate::prelude::build_std_bundle_interface(&[(
            crate::prelude::StdMod::Stream,
            stream_mod,
        )]);

        let parse = |src_text: &str| {
            let src = Source::source(src_text);
            let tokens = Lexer::lex(src).expect("lex");
            let tree = Reader::read(tokens).expect("read");
            let mut symbols = HashMap::new();
            let (ast, _) = Parser::parse_with_symbols_and_grammars(
                tree,
                &mut symbols,
                ExternalModuleGrammars::default(),
                false,
            )
            .expect("parse");
            (ast, symbols)
        };

        // Single-dep simple arithmetic script still elides prelude under unchecked mode.
        let single_deps = [DepInput {
            param_name: format!("{}prelude", DEP_PARAM_PREFIX),
            interface: &prelude_iface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: prelude_source(),
                only_fields: None,
            },
        }];
        let (fast_ast, mut fast_syms) = parse("f = x -> x * 2\nf 21");
        let (_, fast_active, _, _, _, _) =
            build_wrapped_ast(fast_ast, &mut fast_syms, &single_deps, &[], false, true);
        assert!(
            fast_active.is_empty(),
            "single-dep simple script must still elide trait-only prelude dep"
        );

        // Cross-dep constrained field (`to-sum` on `std.stream`) retains prelude dep.
        let multi_deps = [
            DepInput {
                param_name: format!("{}prelude", DEP_PARAM_PREFIX),
                interface: &prelude_iface,
                kind: DepBindingKind::OpenTopLevel {
                    span_source: prelude_source(),
                    only_fields: None,
                },
            },
            DepInput {
                param_name: format!("{}std", DEP_PARAM_PREFIX),
                interface: &std_bundle,
                kind: DepBindingKind::StdRoot {
                    span_source: crate::prelude::empty_std_source(),
                },
            },
        ];
        let (stream_ast, mut stream_syms) =
            parse("std.stream.collect-raw std.stream.to-sum [1, 2, 3]");
        let (_, stream_active, _, _, _, _) =
            build_wrapped_ast(stream_ast, &mut stream_syms, &multi_deps, &[], false, true);
        assert!(
            stream_active.contains(&0),
            "cross-dep constrained field access must retain open prelude dep"
        );

        // Record destructuring on the LHS of `:=` (`do to-sum end := std.stream`)
        // must also retain the open prelude dep.
        let (mut_stream_ast, mut mut_stream_syms) = parse(
            "mut to-sum = std.stream.to-count\ndo to-sum end := std.stream\nstd.stream.collect-raw to-sum [1, 2, 3]",
        );
        let (_, mut_stream_active, _, _, _, _) = build_wrapped_ast(
            mut_stream_ast,
            &mut mut_stream_syms,
            &multi_deps,
            &[],
            false,
            true,
        );
        assert!(
            mut_stream_active.contains(&0),
            "record pattern on LHS of MutAssign referencing constrained field must retain prelude dep"
        );

        // Decimal literal on the LHS of `:=` must retain open prelude dep.
        let (mut_dec_ast, mut mut_dec_syms) = parse("mut x = 0\n(x, 1.5) := (1, 1.5)\nx");
        let (_, mut_dec_active, _, _, _, _) = build_wrapped_ast(
            mut_dec_ast,
            &mut mut_dec_syms,
            &single_deps,
            &[],
            false,
            true,
        );
        assert!(
            mut_dec_active.contains(&0),
            "decimal pattern on LHS of MutAssign must retain prelude dep"
        );

        // Typed pattern on the LHS of `:=` (`(x :: Pos) := -1`) must retain an
        // open dep exporting contracts and must be detected by `sst_uses_elab_names`.
        let contract_src = Source::source("type Pos = Int where x -> x > 0");
        let contract_mod = compile_module_unit(
            Arc::clone(&contract_src),
            "posdep",
            false,
            true,
            false,
            &MacroModule::default(),
            &[],
            None,
        )
        .expect("compile Pos dep");
        let contract_deps = [DepInput {
            param_name: format!("{}posdep", DEP_PARAM_PREFIX),
            interface: &contract_mod.interface,
            kind: DepBindingKind::OpenTopLevel {
                span_source: contract_src,
                only_fields: None,
            },
        }];
        let (mut_typed_ast, mut mut_typed_syms) = parse("mut x = 1\n(x :: Pos) := -1\nx");
        let (_, mut_typed_active, _, _, _, _) = build_wrapped_ast(
            mut_typed_ast,
            &mut mut_typed_syms,
            &contract_deps,
            &[],
            false,
            true,
        );
        assert!(
            mut_typed_active.contains(&0),
            "typed pattern on LHS of MutAssign must retain contract-exporting open dep"
        );

        // Direct unit check on `sst_uses_elab_names` for `Base::MutAssign(pat, rhs)`.
        let synth_src = Source::source("");
        let synth_span = Span::point(&synth_src, 0);
        let typed_mut_sst = SST::Base(Base::MutAssign(
            Box::new(Spanned::new(
                Pattern::Typed(
                    Box::new(Spanned::new(
                        Pattern::Symbol(UniqueSymbol(0)),
                        synth_span.clone(),
                    )),
                    Box::new(Spanned::new(
                        crate::construct::tree::TypeExpr::Named(String::from("Pos"), Vec::new()),
                        synth_span.clone(),
                    )),
                ),
                synth_span.clone(),
            )),
            Box::new(Spanned::new(
                SST::Base(Base::Lit(crate::common::Lit::Integer(-1))),
                synth_span.clone(),
            )),
        ));
        let contract_view = ElabNamesView::new(&contract_deps);
        assert!(
            sst_uses_elab_names(&typed_mut_sst, &HashSet::new(), &contract_view),
            "sst_uses_elab_names must walk typed pattern on LHS of Base::MutAssign"
        );

        let rec_mut_sst = SST::Base(Base::MutAssign(
            Box::new(Spanned::new(
                Pattern::Record {
                    name: None,
                    fields: vec![(
                        String::from("to-sum"),
                        Spanned::new(Pattern::Symbol(UniqueSymbol(0)), synth_span.clone()),
                    )],
                    open: true,
                },
                synth_span.clone(),
            )),
            Box::new(Spanned::new(
                SST::Base(Base::Symbol(UniqueSymbol(1))),
                synth_span,
            )),
        ));
        let stream_view = ElabNamesView::new(&multi_deps);
        assert!(
            sst_uses_elab_names(&rec_mut_sst, &HashSet::new(), &stream_view),
            "sst_uses_elab_names must walk record pattern on LHS of Base::MutAssign"
        );
    }
}
