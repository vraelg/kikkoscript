//! Separate module compilation, content-addressed [`ModuleCache`] execution,
//! and verified O(modules) bytecode linking.
//!
//! Each compiled module (including `prelude.kk`, all 20 `std-*.kk` modules,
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
        EffectRow, EffectTag, FieldRow, InferredType, RecordConstraint, RowVarId, Scheme, Ty,
        TyVarId,
        Module, Source, Span, Spanned,
    },
    compat::*,
    compiler::{
        collect_top_level_uses_from_tree, compile_sst, elaborate, hidden_mod_name,
        interface::{
            grammar_rules_cost_capped, grammar_str_cost, CompileKey, CompiledModule,
            ExternalModuleGrammars, InterfaceHash, ModuleCache, ModuleGrammarSchemas, ModuleId,
            ModuleInterface, PortableModuleShape, PortableTypeDef, PortableTypeExpr,
            DEP_PARAM_PREFIX, MAX_GRAMMAR_SCHEMA_BUDGET,
        },
        sst_contains_decimal, sst_contains_trait_or_impl,
        unify::{
            analyze_sst_mut_profile, ExternalCheckOptions, ExternalDep, ExtractModuleSpec,
            TypedSideTable,
        },
        Compiler, Desugarer, Expander, HoistMeta, Hoister, Lexer, MacroModule, Parser, Reader,
        Syntax, Unifier,
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        token::TokenTree,
        tree::{Base, Lambda as AstLambda, Pattern, AST, SST},
    },
    host::Edition,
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
    /// `std-supervisor.kk`).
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
            Base::BinOp(
                crate::construct::tree::BinOp::Equal | crate::construct::tree::BinOp::NotEqual,
                l,
                r,
            ) => {
                view.has_custom_eq_impls
                    || ast_triggers_open_dep_runtime(&l.item, view, depth + 1)
                    || ast_triggers_open_dep_runtime(&r.item, view, depth + 1)
            }
            Base::Lit(crate::common::Lit::Decimal(_)) => true,
            Base::NominalRecordDefaults(_, _) => true,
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
/// [`ModuleInterface`], top-level initialization effects, plus everything needed
/// by [`finish_compiled_module_codegen`] to lazily elaborate and compile
/// `init_lambda` only when linked at runtime.
pub(crate) struct CompiledModuleFront {
    pub interface: ModuleInterface,
    pub init_effects: BTreeSet<EffectTag>,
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
    external_adt_ctors: Option<crate::compiler::compile::ExternalAdtCtorMap>,
}

fn collect_iface_adt_ctors(
    iface: &ModuleInterface,
    root_sym: crate::construct::symbol::UniqueSymbol,
    path: &mut Vec<String>,
    out: &mut crate::compiler::compile::ExternalAdtCtorMap,
) {
    let mut meta = crate::compiler::compile::ModuleTypeMeta::default();
    for (type_name, (td, ctors)) in &iface.type_exports {
        meta.exported_types.insert(type_name.clone());
        if let PortableTypeDef::Adt(adt) = td {
            if adt.sealed || adt.is_opaque {
                continue;
            }
            let mut names: Vec<String> = adt.constructors.keys().cloned().collect();
            for (ctor, _) in ctors {
                if !names.contains(ctor) {
                    names.push(ctor.clone());
                }
            }
            if !names.is_empty() {
                meta.unsealed_adt_ctors.insert(type_name.clone(), names);
            }
        }
    }
    out.insert((root_sym, path.clone()), meta);
    for (sub_name, sub_iface) in &iface.nested {
        path.push(sub_name.clone());
        collect_iface_adt_ctors(sub_iface, root_sym, path, out);
        path.pop();
    }
}

fn collect_external_adt_ctors(
    sst: &SST,
    external_deps: &[ExternalDep<'_>],
    symbol_names: &HashMap<crate::construct::symbol::UniqueSymbol, String>,
) -> Option<crate::compiler::compile::ExternalAdtCtorMap> {
    if !crate::compiler::compile::sst_has_opaque_type_decl(sst) || external_deps.is_empty() {
        return None;
    }
    let mut by_param: HashMap<&str, &ModuleInterface> = HashMap::new();
    for dep in external_deps {
        by_param.insert(dep.param_name.as_str(), dep.interface);
    }
    let mut out = crate::compiler::compile::ExternalAdtCtorMap::new();
    let mut path = Vec::new();
    for (&sym, name) in symbol_names {
        if let Some(&iface) = by_param.get(name.as_str()) {
            path.clear();
            collect_iface_adt_ctors(iface, sym, &mut path, &mut out);
        }
    }
    if out.is_empty() {
        None
    } else {
        Some(out)
    }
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

fn find_pattern_sym_by_name(
    pat: &Pattern<crate::construct::symbol::UniqueSymbol>,
    symbol_names: &HashMap<crate::construct::symbol::UniqueSymbol, String>,
    target_name: &str,
) -> Option<crate::construct::symbol::UniqueSymbol> {
    match pat {
        Pattern::Symbol(s) => {
            if symbol_names.get(s).map(String::as_str) == Some(target_name) {
                Some(*s)
            } else {
                None
            }
        }
        Pattern::Tuple(ps) => ps
            .iter()
            .find_map(|p| find_pattern_sym_by_name(&p.item, symbol_names, target_name)),
        Pattern::Typed(inner, _) => find_pattern_sym_by_name(&inner.item, symbol_names, target_name),
        Pattern::As(alias, inner) => {
            if symbol_names.get(&alias.item).map(String::as_str) == Some(target_name) {
                Some(alias.item)
            } else {
                find_pattern_sym_by_name(&inner.item, symbol_names, target_name)
            }
        }
        _ => None,
    }
}

/// Walks the hoisted `ScopedModule` inside a separately compiled wrapper lambda
/// to check whether a sibling dependency parameter (`<sibling>#mod`) is actually
/// referenced anywhere in the module body, failing closed to `true` on
/// unexpected wrapper shape or traversal budget exhaustion.
fn sibling_dep_referenced_in_module(
    wrapped_sst: &Spanned<SST>,
    symbol_names: &HashMap<crate::construct::symbol::UniqueSymbol, String>,
    param_name: &str,
) -> bool {
    let SST::ScopedLambda(outer) = &wrapped_sst.item else {
        return true;
    };
    let Some(param_sym) = find_pattern_sym_by_name(&outer.arg.item, symbol_names, param_name)
        .or_else(|| {
            outer
                .extra_args
                .iter()
                .find_map(|p| find_pattern_sym_by_name(&p.item, symbol_names, param_name))
        })
    else {
        return true;
    };
    let SST::Base(Base::Block(stmts)) = &outer.body.item else {
        return true;
    };
    let Some(mod_stmt) = stmts.last() else {
        return true;
    };
    if !matches!(&mod_stmt.item, SST::ScopedModule(_)) {
        return true;
    }

    const MAX_WALK_STEPS: usize = 500_000;
    const MAX_WALK_DEPTH: usize = 256;
    let mut steps = MAX_WALK_STEPS;
    let mut stack: Vec<(&SST, usize)> = vec![(&mod_stmt.item, 0)];

    macro_rules! push_node {
        ($node:expr, $d:expr) => {{
            if steps == 0 || stack.len() >= steps {
                return true;
            }
            stack.push(($node, $d));
        }};
    }

    while let Some((node, depth)) = stack.pop() {
        if steps == 0 || depth > MAX_WALK_DEPTH {
            return true;
        }
        steps -= 1;
        let nd = depth + 1;
        match node {
            SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
                push_node!(&sl.body.item, nd);
            }
            SST::ScopedModule(sm) => {
                push_node!(&sm.body.item, nd);
            }
            SST::ScopedHandle(sh) => {
                push_node!(&sh.body.item, nd);
                for arm in &sh.arms {
                    if let crate::construct::tree::HandleArmMatch::Effect(ref eff) = arm.matcher {
                        push_node!(&eff.item, nd);
                    }
                    if let Some(ref g) = arm.guard {
                        push_node!(&g.item, nd);
                    }
                    push_node!(&arm.body.item, nd);
                }
            }
            SST::ScopedRestart(sr) => {
                push_node!(&sr.body.item, nd);
                for arm in &sr.arms {
                    push_node!(&arm.body.item, nd);
                }
            }
            SST::Base(base) => match base {
                Base::Symbol(s) if *s == param_sym => return true,
                Base::Field(recv, _) => {
                    push_node!(&recv.item, nd);
                }
                Base::Assign(_, rhs) | Base::DeclareMut(_, rhs) | Base::MutAssign(_, rhs) => {
                    push_node!(&rhs.item, nd);
                }
                Base::Call(f, a) | Base::BinOp(_, f, a) => {
                    push_node!(&f.item, nd);
                    push_node!(&a.item, nd);
                }
                Base::UnaryOp(_, e)
                | Base::TypeAscribe(e, _)
                | Base::Raise(e)
                | Base::Warn(e)
                | Base::Defer(e)
                | Base::Module(e, _) => {
                    push_node!(&e.item, nd);
                }
                Base::TypeUse(tu) => {
                    push_node!(&tu.0.item, nd);
                }
                Base::If(c, t, e) => {
                    push_node!(&c.item, nd);
                    push_node!(&t.item, nd);
                    push_node!(&e.item, nd);
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs {
                        push_node!(&x.item, nd);
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    for (_, v) in fs {
                        push_node!(&v.item, nd);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    push_node!(&b.item, nd);
                    for (_, v) in fs {
                        push_node!(&v.item, nd);
                    }
                }
                Base::Match(s, arms) => {
                    push_node!(&s.item, nd);
                    for a in arms {
                        if let Some(ref g) = a.guard {
                            push_node!(&g.item, nd);
                        }
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Handle { body, arms, .. } => {
                    push_node!(&body.item, nd);
                    for a in arms {
                        if let crate::construct::tree::HandleArmKind::Effect(ref eff) = a.kind {
                            push_node!(&eff.item, nd);
                        }
                        if let Some(ref g) = a.guard {
                            push_node!(&g.item, nd);
                        }
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Restart { body, arms } => {
                    push_node!(&body.item, nd);
                    for a in arms {
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Impl(impl_decl) => {
                    for (_, _, m) in &impl_decl.methods {
                        push_node!(&m.item, nd);
                    }
                }
                Base::TypeDecl(td) => match &td.body {
                    crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                        push_node!(&predicate.item, nd);
                    }
                    crate::construct::tree::TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        push_node!(&c.predicate.item, nd);
                    }
                    _ => {}
                },
                Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Lit(_)
                | Base::Builtin(_)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::Trait(_) => {}
            },
        }
    }
    false
}

/// Walks the hoisted module body inside a separately compiled unit to determine
/// whether any `std.<submod>` actually accessed through the bundled `std` root
/// carries `has_escaping_mut_factory`, failing closed to `bundle_iface`'s
/// aggregate flag if `std` is referenced as a bare first-class value or if
/// traversal budgets are exceeded.
fn std_bundle_dep_has_escaping_mut_factory(
    wrapped_sst: &Spanned<SST>,
    symbol_names: &HashMap<crate::construct::symbol::UniqueSymbol, String>,
    param_name: &str,
    bundle_iface: &ModuleInterface,
) -> bool {
    if !bundle_iface.has_escaping_mut_factory {
        return false;
    }
    let SST::ScopedLambda(outer) = &wrapped_sst.item else {
        return bundle_iface.has_escaping_mut_factory;
    };
    let SST::Base(Base::Block(stmts)) = &outer.body.item else {
        return bundle_iface.has_escaping_mut_factory;
    };
    let mut param_sym = None;
    let mut std_sym = None;
    for stmt in stmts {
        if let SST::Base(Base::Assign(pat, rhs)) = &stmt.item {
            if let (Pattern::Symbol(lhs_s), SST::Base(Base::Symbol(rhs_s))) = (&pat.item, &rhs.item)
            {
                if symbol_names.get(rhs_s).map(String::as_str) == Some(param_name) {
                    param_sym = Some(*rhs_s);
                    std_sym = Some(*lhs_s);
                    break;
                }
            }
        }
    }
    let (Some(param_sym), Some(std_sym)) = (param_sym, std_sym) else {
        return bundle_iface.has_escaping_mut_factory;
    };
    let Some(mod_stmt) = stmts.last() else {
        return bundle_iface.has_escaping_mut_factory;
    };
    if !matches!(&mod_stmt.item, SST::ScopedModule(_)) {
        return bundle_iface.has_escaping_mut_factory;
    }

    const MAX_WALK_STEPS: usize = 500_000;
    const MAX_WALK_DEPTH: usize = 256;
    let mut steps = MAX_WALK_STEPS;
    let mut used_submods: HashSet<&str> = HashSet::new();
    let mut stack: Vec<(&SST, usize)> = vec![(&mod_stmt.item, 0)];

    macro_rules! push_node {
        ($node:expr, $d:expr) => {{
            if steps == 0 || stack.len() >= steps {
                return bundle_iface.has_escaping_mut_factory;
            }
            stack.push(($node, $d));
        }};
    }

    while let Some((node, depth)) = stack.pop() {
        if steps == 0 || depth > MAX_WALK_DEPTH {
            return bundle_iface.has_escaping_mut_factory;
        }
        steps -= 1;
        let nd = depth + 1;
        match node {
            SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
                push_node!(&sl.body.item, nd);
            }
            SST::ScopedModule(sm) => {
                push_node!(&sm.body.item, nd);
            }
            SST::ScopedHandle(sh) => {
                push_node!(&sh.body.item, nd);
                for arm in &sh.arms {
                    if let crate::construct::tree::HandleArmMatch::Effect(ref eff) = arm.matcher {
                        push_node!(&eff.item, nd);
                    }
                    if let Some(ref g) = arm.guard {
                        push_node!(&g.item, nd);
                    }
                    push_node!(&arm.body.item, nd);
                }
            }
            SST::ScopedRestart(sr) => {
                push_node!(&sr.body.item, nd);
                for arm in &sr.arms {
                    push_node!(&arm.body.item, nd);
                }
            }
            SST::Base(base) => match base {
                Base::Symbol(s) if *s == std_sym || *s == param_sym => {
                    return bundle_iface.has_escaping_mut_factory;
                }
                Base::Field(recv, field) => {
                    if matches!(
                        &recv.item,
                        SST::Base(Base::Symbol(s)) if *s == std_sym || *s == param_sym
                    ) {
                        used_submods.insert(field.as_str());
                    } else {
                        push_node!(&recv.item, nd);
                    }
                }
                Base::Assign(_, rhs) | Base::DeclareMut(_, rhs) | Base::MutAssign(_, rhs) => {
                    push_node!(&rhs.item, nd);
                }
                Base::Call(f, a) | Base::BinOp(_, f, a) => {
                    push_node!(&f.item, nd);
                    push_node!(&a.item, nd);
                }
                Base::UnaryOp(_, e)
                | Base::TypeAscribe(e, _)
                | Base::Raise(e)
                | Base::Warn(e)
                | Base::Defer(e)
                | Base::Module(e, _) => {
                    push_node!(&e.item, nd);
                }
                Base::TypeUse(tu) => {
                    push_node!(&tu.0.item, nd);
                }
                Base::If(c, t, e) => {
                    push_node!(&c.item, nd);
                    push_node!(&t.item, nd);
                    push_node!(&e.item, nd);
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs {
                        push_node!(&x.item, nd);
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    for (_, v) in fs {
                        push_node!(&v.item, nd);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    push_node!(&b.item, nd);
                    for (_, v) in fs {
                        push_node!(&v.item, nd);
                    }
                }
                Base::Match(s, arms) => {
                    push_node!(&s.item, nd);
                    for a in arms {
                        if let Some(ref g) = a.guard {
                            push_node!(&g.item, nd);
                        }
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Handle { body, arms, .. } => {
                    push_node!(&body.item, nd);
                    for a in arms {
                        if let crate::construct::tree::HandleArmKind::Effect(ref eff) = a.kind {
                            push_node!(&eff.item, nd);
                        }
                        if let Some(ref g) = a.guard {
                            push_node!(&g.item, nd);
                        }
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Restart { body, arms } => {
                    push_node!(&body.item, nd);
                    for a in arms {
                        push_node!(&a.body.item, nd);
                    }
                }
                Base::Impl(impl_decl) => {
                    for (_, _, m) in &impl_decl.methods {
                        push_node!(&m.item, nd);
                    }
                }
                Base::TypeDecl(td) => match &td.body {
                    crate::construct::tree::TypeDeclBody::Contract { predicate, .. } => {
                        push_node!(&predicate.item, nd);
                    }
                    crate::construct::tree::TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        push_node!(&c.predicate.item, nd);
                    }
                    _ => {}
                },
                Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Lit(_)
                | Base::Builtin(_)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::Trait(_) => {}
            },
        }
    }

    used_submods.iter().any(|sub| {
        bundle_iface
            .nested
            .get(*sub)
            .is_none_or(|m| m.has_escaping_mut_factory)
    })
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
    let dep_iface_hashes: Vec<(&str, InterfaceHash)> = deps
        .iter()
        .map(|d| (d.param_name.as_str(), d.interface.interface_hash))
        .collect();
    let compile_key = CompileKey::compute(
        canonical_name,
        source.contents.as_bytes(),
        &dep_iface_hashes,
        as_file_module,
        allow_user_macros,
        is_builtin_std,
        &[],
    );
    let provenance_id = ModuleId::provenance_for(canonical_name, as_file_module, is_builtin_std);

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
    let deps_have_module_init_mut = active_dep_indices
        .iter()
        .any(|&i| !deps[i].interface.is_builtin_std && deps[i].interface.has_module_init_mut);

    let cst = Desugarer::desugar(wrapped_ast)?;
    let (sst, scope, meta, shape_opt) =
        Hoister::hoist_with_external_shapes(cst, symbols, external_shapes, has_outer)?;
    let mut shape = shape_opt.unwrap_or_default();
    shape.qualify_local_origins(&provenance_id.to_hex());

    let deps_have_escaping_mut_factory = active_dep_indices.iter().any(|&i| {
        let dep = &deps[i];
        if matches!(dep.kind, DepBindingKind::StdRoot { .. }) {
            std_bundle_dep_has_escaping_mut_factory(
                &sst,
                &meta.symbol_names,
                &dep.param_name,
                dep.interface,
            )
        } else if matches!(dep.kind, DepBindingKind::SiblingMod { .. }) {
            dep.interface.has_escaping_mut_factory
                && sibling_dep_referenced_in_module(&sst, &meta.symbol_names, &dep.param_name)
        } else {
            dep.interface.has_escaping_mut_factory
        }
    });

    let external_adt_ctors =
        collect_external_adt_ctors(&sst.item, &external_deps, &meta.symbol_names);

    let check_out = Unifier::check_with_external_deps(
        &sst,
        &meta,
        ExternalCheckOptions {
            module_id: Some(provenance_id),
            global_tys: &BTreeMap::new(),
            host_effect_sigs: &BTreeMap::new(),
            external_deps: &external_deps,
            has_synthetic_outer_lambda: has_outer,
            enable_side_table: false,
            extract_module: Some(ExtractModuleSpec {
                id: mod_id,
                compile_key,
                provenance_id,
                canonical_name: canonical_name.to_string(),
                dep_order,
                macros: exported_macros,
                shape,
                grammar_schemas: parsed_grammars,
                is_builtin_std,
                deps_all_pure,
                deps_have_escaping_mut_factory,
                deps_have_module_init_mut,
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
        init_effects: check_out.inferred.effects,
        codegen: CompiledModuleCodegen {
            sst,
            scope,
            trait_plan: check_out.trait_plan,
            float_spans: check_out.float_spans,
            next_sym: check_out.next_synthetic_sym,
            parsed_span,
            external_adt_ctors,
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
        external_adt_ctors,
    } = codegen;
    let (sst, scope) = if !trait_plan.is_empty() || sst_contains_trait_or_impl(&sst.item) {
        elaborate::elaborate_traits(sst, scope, &mut trait_plan, &mut next_sym)
    } else {
        (sst, scope)
    };
    let field_slots = Arc::new(trait_plan.field_slots);

    let compiled_root = Compiler::compile_with_hints_and_ext_adts(
        sst,
        scope,
        Arc::new(float_spans),
        field_slots,
        external_adt_ctors.as_ref(),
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
/// `std-*.kk`, or a sibling `.kk` file in a multi-file package) against its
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
        init_effects: front.init_effects,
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
    has_custom_eq_impls: bool,
    has_any_name: bool,
}

impl<'a> ElabNamesView<'a> {
    fn new(deps: &'a [DepInput<'a>]) -> Self {
        let mut has_contracts = false;
        let mut has_custom_eq_impls = false;
        let mut has_any_name = false;
        for dep in deps {
            let s = &dep.interface.elab_summary;
            has_contracts |= s.has_contracts;
            has_custom_eq_impls |= s.has_custom_eq_impls;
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
            has_custom_eq_impls,
            has_any_name,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        !self.has_contracts && !self.has_custom_eq_impls && !self.has_any_name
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
            Base::BinOp(
                crate::construct::tree::BinOp::Equal | crate::construct::tree::BinOp::NotEqual,
                l,
                r,
            ) => {
                view.has_custom_eq_impls
                    || sst_uses_elab_names(&l.item, imported_elab_syms, view)
                    || sst_uses_elab_names(&r.item, imported_elab_syms, view)
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                sst_uses_elab_names(&l.item, imported_elab_syms, view)
                    || sst_uses_elab_names(&r.item, imported_elab_syms, view)
            }
            Base::NominalRecordDefaults(_, _) => true,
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

pub(crate) type DepLinkOutput = (Vec<LinkNode>, Vec<u16>, BTreeSet<EffectTag>);

type DepLinkBuilder<'a> = &'a dyn Fn(&[usize]) -> Result<DepLinkOutput, Syntax>;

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
            Base::Record(fs) | Base::NominalRecord(_, fs) | Base::NominalRecordDefaults(_, fs) => {
                fs.iter()
                    .any(|(_, v)| sst_references_any_symbol(&v.item, targets))
            }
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
    symbols: HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
    dep_link_builder: DepLinkBuilder<'_>,
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    run_typecheck: bool,
) -> Result<(Arc<Lambda>, Option<InferredType>), Syntax> {
    let (linked, inferred, _) = compile_unit_with_deps_detailed(
        user_ast,
        symbols,
        deps,
        dep_link_builder,
        host_global_names,
        global_tys,
        host_effect_sigs,
        run_typecheck,
    )?;
    Ok((linked, inferred))
}

/// Single-pass variant of [`compile_unit_with_deps`] that additionally computes
/// whether top-level initialization of this entry unit or any linked dependency
/// allocates module-level mutable state (`has_module_init_mut`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_unit_with_deps_detailed<'a>(
    user_ast: Spanned<AST>,
    mut symbols: HashMap<String, SharedSymbol>,
    deps: &'a [DepInput<'a>],
    dep_link_builder: DepLinkBuilder<'_>,
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    run_typecheck: bool,
) -> Result<(Arc<Lambda>, Option<InferredType>, bool), Syntax> {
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

    let root_mut_profile = if has_outer {
        if let SST::ScopedLambda(outer) = &sst.item {
            analyze_sst_mut_profile(&outer.body.item, &outer.scope, &meta.mutable_symbols, false)
        } else {
            analyze_sst_mut_profile(&sst.item, &scope, &meta.mutable_symbols, false)
        }
    } else {
        analyze_sst_mut_profile(&sst.item, &scope, &meta.mutable_symbols, false)
    };
    let deps_have_module_init_mut = active_dep_indices
        .iter()
        .any(|&i| !deps[i].interface.is_builtin_std && deps[i].interface.has_module_init_mut);
    let deps_have_escaping_mut_factory = active_dep_indices.iter().any(|&i| {
        let dep = &deps[i];
        if matches!(dep.kind, DepBindingKind::StdRoot { .. }) {
            std_bundle_dep_has_escaping_mut_factory(
                &sst,
                &meta.symbol_names,
                &dep.param_name,
                dep.interface,
            )
        } else if matches!(dep.kind, DepBindingKind::SiblingMod { .. }) {
            dep.interface.has_escaping_mut_factory
                && sibling_dep_referenced_in_module(&sst, &meta.symbol_names, &dep.param_name)
        } else {
            dep.interface.has_escaping_mut_factory
        }
    });
    let has_module_init_mut = root_mut_profile.direct_init_mut
        || deps_have_module_init_mut
        || (root_mut_profile.init_executes_call
            && (root_mut_profile.has_escaping_mut_factory || deps_have_escaping_mut_factory));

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

    let external_adt_ctors =
        collect_external_adt_ctors(&sst.item, &external_deps, &meta.symbol_names);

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
            let lam = Compiler::compile_with_hints_and_ext_adts(
                sst,
                scope,
                Arc::new(out.float_spans),
                field_slots,
                external_adt_ctors.as_ref(),
            )?;
            (lam, run_typecheck.then_some(out.inferred))
        } else if sst_contains_decimal(&sst.item) {
            let float_spans = Unifier::check_with_external_deps(&sst, &meta, check_opts())
                .map(|o| o.float_spans)
                .unwrap_or_default();
            let (sst, scope) = prune(sst, scope, &mut active_dep_indices);
            let lam = Compiler::compile_with_float_spans_and_ext_adts(
                sst,
                scope,
                Arc::new(float_spans),
                external_adt_ctors.as_ref(),
            )?;
            (lam, None)
        } else {
            let (sst, scope) = prune(sst, scope, &mut active_dep_indices);
            let lam = if external_adt_ctors.is_some() {
                Compiler::compile_with_float_spans_and_ext_adts(
                    sst,
                    scope,
                    Arc::new(HashSet::new()),
                    external_adt_ctors.as_ref(),
                )?
            } else {
                compile_sst(sst, scope)?
            };
            (lam, None)
        };

    let (nodes, entry_dep_locals, linked_init_effects) = dep_link_builder(&active_dep_indices)?;
    let inferred = inferred.map(|mut inf| {
        if !linked_init_effects.is_empty() {
            inf.effects.extend(linked_init_effects);
            EffectTag::normalize_set(&mut inf.effects);
        }
        inf
    });
    let linked = link_module_graph(
        &nodes,
        entry_lambda,
        &entry_dep_locals,
        host_global_names.len(),
        &user_span,
    )?;
    Ok((linked, inferred, has_module_init_mut))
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
            if name.is_empty()
                || name.contains('.')
                || name.contains('/')
                || name.contains('\\')
                || name.contains('\0')
            {
                return Err(Syntax::error_no_note(&format!(
                    "Invalid child module name `{}`: module path segments must not be empty or contain `.`, `/`, `\\`, or NUL",
                    name
                )));
            }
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
        TokenTree::Block(lines) | TokenTree::Brace(lines) => {
            for line in lines {
                for tok in &line.item {
                    collect_tree_idents(&tok.item, out);
                }
            }
        }
        TokenTree::Set(items)
        | TokenTree::List(items)
        | TokenTree::Form(items)
        | TokenTree::FnForm(items) => {
            for tok in items {
                collect_tree_idents(&tok.item, out);
            }
        }
        TokenTree::Iden(s) | TokenTree::Label(s) => {
            out.insert(s.clone());
        }
        TokenTree::Op(_, _) | TokenTree::Lit(_) | TokenTree::Placeholder(_) => {}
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

    pub(crate) fn linked_module_ids(&self) -> impl Iterator<Item = &ModuleId> {
        self.module_slots.keys()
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
    let (lambda, inferred, _) = compile_module_tree_separate_detailed(
        module,
        use_prelude,
        allow_user_macros,
        run_typecheck,
        host_global_names,
        global_tys,
        host_effect_sigs,
        cache,
    )?;
    Ok((lambda, inferred))
}

/// Single-pass variant of [`compile_module_tree_separate`] that also returns
/// `has_module_init_mut` across the root unit and all linked dependencies.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_module_tree_separate_detailed(
    module: &Module,
    use_prelude: bool,
    allow_user_macros: bool,
    run_typecheck: bool,
    host_global_names: &[String],
    global_tys: &BTreeMap<String, Ty>,
    host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    cache: Option<&mut ModuleCache>,
) -> Result<(Arc<Lambda>, Option<InferredType>, bool), Syntax> {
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
    // early-cutoff `CompileKey` and indexing linked implementations by `ModuleId`.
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
    let dep_link_builder = |active_indices: &[usize]| -> Result<DepLinkOutput, Syntax> {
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
            let mut linked_init_effects = BTreeSet::new();
            for id in builder.linked_module_ids() {
                if let Some(cm) = all_by_id.get(id) {
                    if !cm.interface.is_builtin_std {
                        linked_init_effects.extend(cm.init_effects.iter().cloned());
                    }
                }
            }
            Ok((builder.finish(), entry_locals, linked_init_effects))
        };

    compile_unit_with_deps_detailed(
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

fn rebind_dep_order_for_deps(
    cached_dep_order: &[(String, ModuleId)],
    deps: &[DepInput<'_>],
) -> Option<Vec<(String, ModuleId)>> {
    let mut dep_id_by_param: HashMap<&str, ModuleId> = HashMap::new();
    for d in deps {
        dep_id_by_param.insert(d.param_name.as_str(), d.interface.id);
    }
    let mut rebound = Vec::with_capacity(cached_dep_order.len());
    for (param_name, _) in cached_dep_order {
        let cur_id = *dep_id_by_param.get(param_name.as_str())?;
        rebound.push((param_name.clone(), cur_id));
    }
    Some(rebound)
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
        let dep_iface_hashes: Vec<(&str, InterfaceHash)> = deps
            .iter()
            .map(|d| (d.param_name.as_str(), d.interface.interface_hash))
            .collect();
        let compile_key = CompileKey::compute(
            &canonical,
            node.module.source().contents.as_bytes(),
            &dep_iface_hashes,
            true,
            allow_user_macros,
            false,
            &[],
        );

        let cached_hit = match cache.lookup_by_compile_key_with_verified(&compile_key) {
            Some((hit, verified)) if hit.interface.id == mod_id => {
                cache.record_hit(false);
                Some((hit, verified))
            }
            Some((hit, verified)) => {
                if let Some(rebound_dep_order) =
                    rebind_dep_order_for_deps(&hit.interface.dep_order, &deps)
                {
                    let mut rebound_iface = hit.interface.clone();
                    rebound_iface.rebind_ids_for_cache_hit(mod_id, rebound_dep_order);
                    let rebound = Arc::new(CompiledModule {
                        interface: rebound_iface,
                        init_lambda: Arc::clone(&hit.init_lambda),
                        init_effects: hit.init_effects.clone(),
                    });
                    cache.record_hit(true);
                    cache.update_rebound_module(compile_key, Arc::clone(&rebound));
                    Some((rebound, verified))
                } else {
                    cache.record_miss();
                    None
                }
            }
            None => {
                cache.record_miss();
                None
            }
        };

        let (compiled, is_verified) = if let Some(hit) = cached_hit {
            hit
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

/// Static capability and effect footprint extracted for a KikkoScript package
/// via polarity-aware inspection of its compiled module interfaces and
/// transitive initialization effects.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PackageEffectReport {
    /// Concrete non-condition effects performed during top-level
    /// initialization of the package root or any transitive non-builtin child
    /// module.
    pub init_effects: BTreeSet<EffectTag>,
    /// Concrete non-condition effects reachable in positive positions of
    /// exported value schemes, closures, effect handles, or exported trait
    /// implementations.
    pub exported_effects: BTreeSet<EffectTag>,
    /// Sorted union of canonical effect names across `init_effects` and
    /// `exported_effects` (excluding built-in `Condition` and `Warning`).
    pub effect_names: BTreeSet<String>,
    /// `true` when the package root or any exported nested submodule exports
    /// at least one compile-time hygienic macro (which can expand to arbitrary
    /// effects inside importing callers).
    pub exports_macros: bool,
}

/// Synthetic Title-Kebab capability name recorded in
/// [`PackageEffectReport::effect_names`] whenever any analyzed package module
/// allocates a module-level `mut` binding or calls an escaping `mut` factory
/// during module initialization (uses zero `EffectId` slots).
pub const MODULE_MUT_CAPABILITY: &str = "Module-Mut";

impl PackageEffectReport {
    /// Returns `true` when this package neither performs nor exposes any
    /// concrete effects and exports no compile-time macros.
    pub fn is_pure(&self) -> bool {
        self.effect_names.is_empty() && !self.exports_macros
    }

    /// Returns `true` when any analyzed module in this package allocates
    /// module-level mutable state during module initialization.
    pub fn has_module_init_mut(&self) -> bool {
        self.effect_names.contains(MODULE_MUT_CAPABILITY)
    }

    /// Returns `true` when this package or any exported nested submodule
    /// exports at least one compile-time hygienic macro.
    pub fn has_macros(&self) -> bool {
        self.exports_macros
    }

    /// Returns the combined set of concrete [`EffectTag`]s from both
    /// top-level initialization and exported interfaces.
    pub fn all_effects(&self) -> BTreeSet<EffectTag> {
        let mut out = self.init_effects.clone();
        out.extend(self.exported_effects.iter().cloned());
        out
    }
}

const MAX_EFFECT_WALK_DEPTH: usize = 64;
const MAX_EFFECT_WALK_STEPS: usize = 200_000;

#[inline]
fn is_condition_or_warning(tag: &EffectTag) -> bool {
    tag.is_condition() || tag.is_warning()
}

#[inline]
fn is_host_matched_effect_name(name: &str) -> bool {
    matches!(name, "Write" | "Show" | "Choice" | "Random" | "Log")
        || crate::common::effect::builtin_std_effect_id(name).is_some()
}

fn debit_effect_walk_steps(steps: &mut usize) -> Result<(), Syntax> {
    if *steps == 0 {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum type traversal budget",
        ));
    }
    *steps -= 1;
    Ok(())
}

fn portable_type_def_short_name(td: &PortableTypeDef) -> &str {
    match td {
        PortableTypeDef::Adt(adt) => &adt.name,
        PortableTypeDef::Record(rec) => &rec.name,
        PortableTypeDef::Alias { name, .. } | PortableTypeDef::Contract { name, .. } => name,
    }
}

fn portable_type_def_param_count(td: &PortableTypeDef) -> usize {
    match td {
        PortableTypeDef::Adt(adt) => adt.param_count,
        PortableTypeDef::Record(rec) => rec.param_count,
        PortableTypeDef::Alias { param_count, .. }
        | PortableTypeDef::Contract { param_count, .. } => *param_count,
    }
}

fn portable_type_def_effect_equiv(a: &PortableTypeDef, b: &PortableTypeDef) -> bool {
    if core::ptr::eq(a, b) {
        return true;
    }
    if a.qualified_name() != b.qualified_name()
        || portable_type_def_short_name(a) != portable_type_def_short_name(b)
        || portable_type_def_param_count(a) != portable_type_def_param_count(b)
    {
        return false;
    }
    match (a, b) {
        (PortableTypeDef::Adt(x), PortableTypeDef::Adt(y)) => x.constructors == y.constructors,
        (PortableTypeDef::Record(x), PortableTypeDef::Record(y)) => x.fields == y.fields,
        (
            PortableTypeDef::Alias { target: x, .. } | PortableTypeDef::Contract { base: x, .. },
            PortableTypeDef::Alias { target: y, .. } | PortableTypeDef::Contract { base: y, .. },
        ) => x == y,
        _ => false,
    }
}

fn push_unique_nominal_def<'a>(
    map: &mut BTreeMap<String, Vec<&'a PortableTypeDef>>,
    key: String,
    def: &'a PortableTypeDef,
    steps: &mut usize,
) -> Result<(), Syntax> {
    let entry = map.entry(key).or_default();
    for existing in entry.iter() {
        debit_effect_walk_steps(steps)?;
        if portable_type_def_effect_equiv(existing, def) {
            return Ok(());
        }
    }
    entry.push(def);
    Ok(())
}

fn push_unique_def<'a, T: PartialEq>(
    map: &mut BTreeMap<String, Vec<&'a T>>,
    key: String,
    def: &'a T,
    steps: &mut usize,
) -> Result<(), Syntax> {
    let entry = map.entry(key).or_default();
    for existing in entry.iter() {
        debit_effect_walk_steps(steps)?;
        if core::ptr::eq(*existing, def) || *existing == def {
            return Ok(());
        }
    }
    entry.push(def);
    Ok(())
}

fn collect_builtin_effect_tags(
    iface: &ModuleInterface,
    out: &mut BTreeSet<EffectTag>,
    steps: &mut usize,
    depth: usize,
) -> Result<(), Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    for eff_exp in iface.effect_exports.values() {
        debit_effect_walk_steps(steps)?;
        out.insert(eff_exp.tag.clone());
    }
    for sub in iface.nested.values() {
        collect_builtin_effect_tags(sub, out, steps, depth + 1)?;
    }
    Ok(())
}

fn collect_local_effect_tags(
    iface: &ModuleInterface,
    builtin_tags: &BTreeSet<EffectTag>,
    out: &mut BTreeSet<EffectTag>,
    steps: &mut usize,
    depth: usize,
) -> Result<(), Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    for eff_exp in iface.effect_exports.values() {
        debit_effect_walk_steps(steps)?;
        if !eff_exp.is_builtin_std
            && !builtin_tags.contains(&eff_exp.tag)
            && !is_host_matched_effect_name(&eff_exp.tag.name)
        {
            out.insert(eff_exp.tag.clone());
        }
    }
    for sub in iface.nested.values() {
        collect_local_effect_tags(sub, builtin_tags, out, steps, depth + 1)?;
    }
    Ok(())
}

fn record_nominal_def<'a>(
    by_qname: &mut BTreeMap<String, Vec<&'a PortableTypeDef>>,
    by_short: &mut BTreeMap<String, Vec<&'a PortableTypeDef>>,
    export_short_name: Option<&str>,
    td: &'a PortableTypeDef,
    steps: &mut usize,
) -> Result<(), Syntax> {
    let qname = td.qualified_name();
    push_unique_nominal_def(by_qname, qname.to_string(), td, steps)?;
    let own_short = portable_type_def_short_name(td);
    push_unique_nominal_def(by_short, own_short.to_string(), td, steps)?;
    if let Some(sname) = export_short_name {
        if sname != own_short {
            push_unique_nominal_def(by_short, sname.to_string(), td, steps)?;
        }
    }
    if !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP) && qname != own_short {
        push_unique_nominal_def(by_short, qname.to_string(), td, steps)?;
    }
    Ok(())
}

fn collect_nominal_defs<'a>(
    iface: &'a ModuleInterface,
    by_qname: &mut BTreeMap<String, Vec<&'a PortableTypeDef>>,
    by_short: &mut BTreeMap<String, Vec<&'a PortableTypeDef>>,
    steps: &mut usize,
    depth: usize,
) -> Result<(), Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    for (short_name, (td, _)) in &iface.type_exports {
        debit_effect_walk_steps(steps)?;
        record_nominal_def(by_qname, by_short, Some(short_name.as_str()), td, steps)?;
    }
    for (qname, td) in &iface.internal_nominal_defs {
        debit_effect_walk_steps(steps)?;
        push_unique_nominal_def(by_qname, qname.clone(), td, steps)?;
        record_nominal_def(by_qname, by_short, None, td, steps)?;
    }
    for (qname, td) in &iface.internal_contract_defs {
        debit_effect_walk_steps(steps)?;
        push_unique_nominal_def(by_qname, qname.clone(), td, steps)?;
        record_nominal_def(by_qname, by_short, None, td, steps)?;
    }
    for (short_name, (td, _)) in &iface.trait_exports.types {
        debit_effect_walk_steps(steps)?;
        record_nominal_def(by_qname, by_short, Some(short_name.as_str()), td, steps)?;
    }
    for sub in iface.nested.values() {
        collect_nominal_defs(sub, by_qname, by_short, steps, depth + 1)?;
    }
    Ok(())
}

fn collect_trait_defs<'a>(
    iface: &'a ModuleInterface,
    out: &mut BTreeMap<String, Vec<&'a crate::compiler::interface::PortableTraitDef>>,
    steps: &mut usize,
    depth: usize,
) -> Result<(), Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    for (name, td) in &iface.trait_exports.traits {
        debit_effect_walk_steps(steps)?;
        push_unique_def(out, name.clone(), td, steps)?;
        if td.name != *name {
            push_unique_def(out, td.name.clone(), td, steps)?;
        }
    }
    for (name, td) in &iface.trait_exports.backing_traits {
        debit_effect_walk_steps(steps)?;
        push_unique_def(out, name.clone(), td, steps)?;
        if td.name != *name {
            push_unique_def(out, td.name.clone(), td, steps)?;
        }
    }
    for sub in iface.nested.values() {
        collect_trait_defs(sub, out, steps, depth + 1)?;
    }
    Ok(())
}

struct ActiveNominal<'a, 'b> {
    qname: &'a str,
    positive: bool,
    prev: Option<&'b ActiveNominal<'a, 'b>>,
}

impl<'a, 'b> ActiveNominal<'a, 'b> {
    fn contains(&self, qname: &str, positive: bool) -> bool {
        let mut cur = Some(self);
        while let Some(node) = cur {
            if node.positive == positive && node.qname == qname {
                return true;
            }
            cur = node.prev;
        }
        false
    }

    fn contains_any(&self, qname: &str) -> bool {
        let mut cur = Some(self);
        while let Some(node) = cur {
            if node.qname == qname {
                return true;
            }
            cur = node.prev;
        }
        false
    }
}

struct ActiveTrait<'b> {
    trait_ptr: *const crate::compiler::interface::PortableTraitDef,
    positive: bool,
    prev: Option<&'b ActiveTrait<'b>>,
}

impl<'b> ActiveTrait<'b> {
    fn contains(
        &self,
        trait_ptr: *const crate::compiler::interface::PortableTraitDef,
        positive: bool,
    ) -> bool {
        let mut cur = Some(self);
        while let Some(node) = cur {
            if node.positive == positive && core::ptr::eq(node.trait_ptr, trait_ptr) {
                return true;
            }
            cur = node.prev;
        }
        false
    }
}

#[derive(Clone, Copy)]
enum PortableEffectArg<'b> {
    None,
    Tags(&'b [EffectTag]),
    Row {
        row: &'b crate::compiler::interface::PortableEffectRow,
        parent: &'b PortableEffectArg<'b>,
    },
}

struct FlatHasFieldsScope<'b> {
    id: usize,
    map: BTreeMap<usize, Vec<&'b crate::compiler::interface::PortableHasFieldsConstraint>>,
    bidirectional_vars: BTreeSet<usize>,
}

enum PortableArgEnv<'a, 'b> {
    Tys(&'b [Ty]),
    Exprs {
        args: &'b [PortableTypeExpr],
        /// Per-argument flags tracking whether `args[i]` has already been
        /// visited by a normal walk or eager side-effect scan at this callsite.
        /// `None` means all `args` were already eagerly scanned before entering
        /// this transparent alias/contract frame.
        used: Option<&'b [core::cell::Cell<bool>]>,
        parent: &'b PortableArgEnv<'a, 'b>,
        active: Option<&'b ActiveNominal<'a, 'b>>,
        active_traits: Option<&'b ActiveTrait<'b>>,
        effect_arg: PortableEffectArg<'b>,
        hf_scope: Option<&'b FlatHasFieldsScope<'b>>,
    },
}

#[derive(Clone, Copy)]
struct PortableWalkFrame<'a, 'b> {
    env: &'b PortableArgEnv<'a, 'b>,
    active: Option<&'b ActiveNominal<'a, 'b>>,
    active_traits: Option<&'b ActiveTrait<'b>>,
    effect_arg: PortableEffectArg<'b>,
    hf_scope: Option<&'b FlatHasFieldsScope<'b>>,
}

#[derive(Clone, Copy)]
struct ConstrainedTraitTarget<'b> {
    trait_name: &'b str,
    bound_tys: &'b [Ty],
    effect_arg: PortableEffectArg<'b>,
}

#[derive(Clone, Copy)]
struct HasFieldsScopeConfig {
    param_count: usize,
    mark_declared_params_bidirectional: bool,
}

struct HasFieldsCollectAcc<'b> {
    map: BTreeMap<usize, Vec<&'b crate::compiler::interface::PortableHasFieldsConstraint>>,
    bidirectional_vars: BTreeSet<usize>,
    seen_fields: BTreeSet<(usize, &'b str)>,
    ty_vars: BTreeSet<usize>,
    hf_field_counts: BTreeMap<usize, usize>,
    cfg: HasFieldsScopeConfig,
}

fn collect_portable_has_fields_acc<'b>(
    expr: &'b PortableTypeExpr,
    in_hf_field: bool,
    acc: &mut HasFieldsCollectAcc<'b>,
    steps: &mut usize,
    depth: usize,
) -> Result<(), Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum portable type nesting depth",
        ));
    }
    match expr {
        PortableTypeExpr::Var(idx) => {
            let v = *idx as usize;
            if in_hf_field {
                *acc.hf_field_counts.entry(v).or_insert(0) += 1;
            } else {
                acc.ty_vars.insert(v);
            }
            Ok(())
        }
        PortableTypeExpr::Function { arg, ret, .. } => {
            collect_portable_has_fields_acc(arg, in_hf_field, acc, steps, depth + 1)?;
            collect_portable_has_fields_acc(ret, in_hf_field, acc, steps, depth + 1)
        }
        PortableTypeExpr::Neg(inner) | PortableTypeExpr::List(inner) => {
            collect_portable_has_fields_acc(inner, in_hf_field, acc, steps, depth + 1)
        }
        PortableTypeExpr::Tuple(xs)
        | PortableTypeExpr::Union(xs)
        | PortableTypeExpr::Intersection(xs)
        | PortableTypeExpr::Named(_, xs) => {
            for x in xs {
                collect_portable_has_fields_acc(x, in_hf_field, acc, steps, depth + 1)?;
            }
            Ok(())
        }
        PortableTypeExpr::Record { fields, .. } => {
            for (_, fty) in fields {
                collect_portable_has_fields_acc(fty, in_hf_field, acc, steps, depth + 1)?;
            }
            Ok(())
        }
        PortableTypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } => {
            for c in constraints {
                debit_effect_walk_steps(steps)?;
                for &tv in &c.type_vars {
                    debit_effect_walk_steps(steps)?;
                    let v = tv as usize;
                    if in_hf_field {
                        *acc.hf_field_counts.entry(v).or_insert(0) += 1;
                    } else {
                        acc.ty_vars.insert(v);
                    }
                }
            }
            for hf in has_fields {
                debit_effect_walk_steps(steps)?;
                let var = hf.var as usize;
                acc.map.entry(var).or_default().push(hf);
                if acc.cfg.mark_declared_params_bidirectional && var < acc.cfg.param_count {
                    acc.bidirectional_vars.insert(var);
                }
                for (fname, fty) in &hf.fields {
                    debit_effect_walk_steps(steps)?;
                    if !acc.seen_fields.insert((var, fname.as_str())) {
                        acc.bidirectional_vars.insert(var);
                    }
                    collect_portable_has_fields_acc(fty, true, acc, steps, depth + 1)?;
                }
            }
            collect_portable_has_fields_acc(ty, in_hf_field, acc, steps, depth + 1)
        }
        PortableTypeExpr::Unit
        | PortableTypeExpr::Int
        | PortableTypeExpr::Float
        | PortableTypeExpr::Bool
        | PortableTypeExpr::String
        | PortableTypeExpr::Wildcard
        | PortableTypeExpr::Never
        | PortableTypeExpr::LitBool(_)
        | PortableTypeExpr::LitInt(_)
        | PortableTypeExpr::LitString(_)
        | PortableTypeExpr::LitKeyword(_) => Ok(()),
    }
}

fn scan_hf_field_expr_for_bidirectional(
    expr: &PortableTypeExpr,
    parent_var: usize,
    min_var: usize,
    acc: &HasFieldsCollectAcc<'_>,
    rev_edges: &mut BTreeMap<usize, BTreeSet<usize>>,
    steps: &mut usize,
    depth: usize,
) -> Result<bool, Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum portable type nesting depth",
        ));
    }
    let check_var = |v: usize, rev_edges: &mut BTreeMap<usize, BTreeSet<usize>>| -> bool {
        if v < min_var {
            return false;
        }
        if acc.ty_vars.contains(&v)
            || acc.hf_field_counts.get(&v).copied().unwrap_or(0) >= 2
            || acc.bidirectional_vars.contains(&v)
        {
            return true;
        }
        if v != parent_var && acc.map.contains_key(&v) {
            rev_edges.entry(v).or_default().insert(parent_var);
        }
        false
    };
    match expr {
        PortableTypeExpr::Var(idx) => Ok(check_var(*idx as usize, rev_edges)),
        PortableTypeExpr::Function { arg, ret, .. } => Ok(scan_hf_field_expr_for_bidirectional(
            arg,
            parent_var,
            min_var,
            acc,
            rev_edges,
            steps,
            depth + 1,
        )? || scan_hf_field_expr_for_bidirectional(
            ret,
            parent_var,
            min_var,
            acc,
            rev_edges,
            steps,
            depth + 1,
        )?),
        PortableTypeExpr::Neg(inner) | PortableTypeExpr::List(inner) => {
            scan_hf_field_expr_for_bidirectional(
                inner,
                parent_var,
                min_var,
                acc,
                rev_edges,
                steps,
                depth + 1,
            )
        }
        PortableTypeExpr::Tuple(xs)
        | PortableTypeExpr::Union(xs)
        | PortableTypeExpr::Intersection(xs)
        | PortableTypeExpr::Named(_, xs) => {
            for x in xs {
                if scan_hf_field_expr_for_bidirectional(
                    x,
                    parent_var,
                    min_var,
                    acc,
                    rev_edges,
                    steps,
                    depth + 1,
                )? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        PortableTypeExpr::Record { fields, .. } => {
            for (_, fty) in fields {
                if scan_hf_field_expr_for_bidirectional(
                    fty,
                    parent_var,
                    min_var,
                    acc,
                    rev_edges,
                    steps,
                    depth + 1,
                )? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        PortableTypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } => {
            for c in constraints {
                debit_effect_walk_steps(steps)?;
                for &tv in &c.type_vars {
                    debit_effect_walk_steps(steps)?;
                    if check_var(tv as usize, rev_edges) {
                        return Ok(true);
                    }
                }
            }
            for hf in has_fields {
                debit_effect_walk_steps(steps)?;
                if check_var(hf.var as usize, rev_edges) {
                    return Ok(true);
                }
                for (_, fty) in &hf.fields {
                    if scan_hf_field_expr_for_bidirectional(
                        fty,
                        parent_var,
                        min_var,
                        acc,
                        rev_edges,
                        steps,
                        depth + 1,
                    )? {
                        return Ok(true);
                    }
                }
            }
            scan_hf_field_expr_for_bidirectional(
                ty,
                parent_var,
                min_var,
                acc,
                rev_edges,
                steps,
                depth + 1,
            )
        }
        PortableTypeExpr::Unit
        | PortableTypeExpr::Int
        | PortableTypeExpr::Float
        | PortableTypeExpr::Bool
        | PortableTypeExpr::String
        | PortableTypeExpr::Wildcard
        | PortableTypeExpr::Never
        | PortableTypeExpr::LitBool(_)
        | PortableTypeExpr::LitInt(_)
        | PortableTypeExpr::LitString(_)
        | PortableTypeExpr::LitKeyword(_) => Ok(false),
    }
}

fn build_flat_has_fields_scope<'b>(
    expr: &'b PortableTypeExpr,
    id: usize,
    cfg: HasFieldsScopeConfig,
    steps: &mut usize,
    depth: usize,
) -> Result<Option<FlatHasFieldsScope<'b>>, Syntax> {
    let mut acc = HasFieldsCollectAcc {
        map: BTreeMap::new(),
        bidirectional_vars: BTreeSet::new(),
        seen_fields: BTreeSet::new(),
        ty_vars: BTreeSet::new(),
        hf_field_counts: BTreeMap::new(),
        cfg,
    };
    collect_portable_has_fields_acc(expr, false, &mut acc, steps, depth)?;
    if acc.map.is_empty() {
        return Ok(None);
    }
    let mut rev_edges: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut direct_bidirectional: Vec<usize> = Vec::new();
    for (&var, hfs) in &acc.map {
        debit_effect_walk_steps(steps)?;
        if acc.bidirectional_vars.contains(&var) {
            continue;
        }
        // For local constrained variables (`var >= param_count`), only shared or
        // escaping local variables (`v >= param_count`) induce cross-position
        // unification; for declared parameters (`var < param_count`, reachable in
        // ADT constructor scopes), any variable appearing in `ty` or across
        // multiple `has_fields` entries induces bidirectional flow.
        let min_var = if var >= cfg.param_count {
            cfg.param_count
        } else {
            0
        };
        'hf_loop: for hf in hfs {
            debit_effect_walk_steps(steps)?;
            for (_, fty) in &hf.fields {
                if scan_hf_field_expr_for_bidirectional(
                    fty,
                    var,
                    min_var,
                    &acc,
                    &mut rev_edges,
                    steps,
                    depth + 1,
                )? {
                    direct_bidirectional.push(var);
                    break 'hf_loop;
                }
            }
        }
    }
    for var in direct_bidirectional {
        debit_effect_walk_steps(steps)?;
        acc.bidirectional_vars.insert(var);
    }
    let mut worklist: Vec<usize> = acc.bidirectional_vars.iter().copied().collect();
    while let Some(child_var) = worklist.pop() {
        debit_effect_walk_steps(steps)?;
        if let Some(parents) = rev_edges.get(&child_var) {
            for &parent_var in parents {
                debit_effect_walk_steps(steps)?;
                if acc.bidirectional_vars.insert(parent_var) {
                    worklist.push(parent_var);
                }
            }
        }
    }
    Ok(Some(FlatHasFieldsScope {
        id,
        map: acc.map,
        bidirectional_vars: acc.bidirectional_vars,
    }))
}

const POL_POS: u8 = 1;
const POL_NEG: u8 = 2;
const POL_BOTH: u8 = 3;

#[inline]
fn flip_pol_mask(m: u8) -> u8 {
    ((m & POL_POS) << 1) | ((m & POL_NEG) >> 1)
}

struct ParamPolarityWalk<'a, 'b> {
    self_short: &'a str,
    self_qname: &'a str,
    out: &'a mut [(bool, bool)],
    hf_scope: Option<&'b FlatHasFieldsScope<'b>>,
    visited_hf: BTreeMap<usize, u8>,
    steps: &'a mut usize,
}

impl<'a, 'b> ParamPolarityWalk<'a, 'b> {
    fn record_var_polarity(&mut self, var: usize, mask: u8) {
        if let Some(slot) = self.out.get_mut(var) {
            if (mask & POL_POS) != 0 {
                slot.0 = true;
            }
            if (mask & POL_NEG) != 0 {
                slot.1 = true;
            }
        }
    }

    fn finish_has_fields_scope(&mut self) -> Result<(), Syntax> {
        let Some(scope) = self.hf_scope else {
            return Ok(());
        };
        for (&var, hfs) in &scope.map {
            debit_effect_walk_steps(self.steps)?;
            let prev = self.visited_hf.get(&var).copied().unwrap_or(0);
            let is_bidirectional = scope.bidirectional_vars.contains(&var);
            if is_bidirectional || prev == 0 {
                let new_bits = POL_BOTH & !prev;
                if new_bits != 0 {
                    debit_effect_walk_steps(self.steps)?;
                    self.record_var_polarity(var, new_bits);
                    self.visited_hf.insert(var, prev | new_bits);
                    for hf in hfs {
                        debit_effect_walk_steps(self.steps)?;
                        for (_, fty) in &hf.fields {
                            self.walk(fty, new_bits, 0)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn walk(&mut self, expr: &PortableTypeExpr, mask: u8, depth: usize) -> Result<(), Syntax> {
        debit_effect_walk_steps(self.steps)?;
        if mask == 0 {
            return Ok(());
        }
        if depth > MAX_EFFECT_WALK_DEPTH {
            for slot in self.out.iter_mut() {
                *slot = (true, true);
            }
            return Ok(());
        }
        match expr {
            PortableTypeExpr::Var(idx) => {
                let var = *idx as usize;
                self.record_var_polarity(var, mask);
                if let Some(hfs) = self.hf_scope.and_then(|s| s.map.get(&var)) {
                    let prev = self.visited_hf.get(&var).copied().unwrap_or(0);
                    let new_bits = mask & !prev;
                    if new_bits != 0 {
                        self.visited_hf.insert(var, prev | new_bits);
                        for hf in hfs {
                            debit_effect_walk_steps(self.steps)?;
                            for (_, fty) in &hf.fields {
                                self.walk(fty, new_bits, depth + 1)?;
                            }
                        }
                    }
                }
                Ok(())
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.walk(arg, flip_pol_mask(mask), depth + 1)?;
                self.walk(ret, mask, depth + 1)
            }
            PortableTypeExpr::Neg(inner) => self.walk(inner, flip_pol_mask(mask), depth + 1),
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    self.walk(x, mask, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::List(inner) => self.walk(inner, mask, depth + 1),
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.walk(fty, mask, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Named(name, args) => {
                let is_self = name == self.self_qname
                    || (!self.self_qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
                        && !name.contains(crate::common::NOMINAL_PROVENANCE_SEP)
                        && !name.contains('.')
                        && name == self.self_short);
                if is_self {
                    let is_regular_positive_self = mask == POL_POS
                        && args.len() <= self.out.len()
                        && args
                            .iter()
                            .enumerate()
                            .all(|(i, a)| matches!(a, PortableTypeExpr::Var(v) if *v as usize == i));
                    if is_regular_positive_self {
                        return Ok(());
                    }
                    // Non-regular polymorphic recursion (parameter permutation, nested
                    // transformation, or non-strictly-positive self-application) can
                    // transport any parameter across polarities; mark all slots invariant
                    // `(true, true)`.
                    for slot in self.out.iter_mut() {
                        *slot = (true, true);
                    }
                    return Ok(());
                }
                let known_covariant = matches!(name.as_str(), "List" | "Set" | "Map");
                let arg_mask = if known_covariant { mask } else { POL_BOTH };
                for a in args {
                    self.walk(a, arg_mask, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields: _,
                ty,
            } => {
                for c in constraints {
                    debit_effect_walk_steps(self.steps)?;
                    for &v in &c.type_vars {
                        self.walk(&PortableTypeExpr::Var(v), POL_BOTH, depth + 1)?;
                    }
                }
                self.walk(ty, mask, depth + 1)
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => Ok(()),
        }
    }
}

fn walk_param_polarity_expr(
    self_short: &str,
    self_qname: &str,
    out: &mut [(bool, bool)],
    expr: &PortableTypeExpr,
    cfg: HasFieldsScopeConfig,
    steps: &mut usize,
) -> Result<(), Syntax> {
    let scope = build_flat_has_fields_scope(expr, 0, cfg, steps, 0)?;
    let mut walker = ParamPolarityWalk {
        self_short,
        self_qname,
        out,
        hf_scope: scope.as_ref(),
        visited_hf: BTreeMap::new(),
        steps,
    };
    walker.walk(expr, POL_POS, 0)?;
    walker.finish_has_fields_scope()?;
    Ok(())
}

fn portable_type_def_param_polarities(
    td: &PortableTypeDef,
    arg_count: usize,
    steps: &mut usize,
) -> Result<Vec<(bool, bool)>, Syntax> {
    debit_effect_walk_steps(steps)?;
    let param_count = portable_type_def_param_count(td);
    let n = param_count.max(arg_count);
    let mut out = vec![(false, false); n];
    let short = portable_type_def_short_name(td);
    let qname = td.qualified_name();
    match td {
        PortableTypeDef::Adt(adt) => {
            let cfg = HasFieldsScopeConfig {
                param_count,
                mark_declared_params_bidirectional: false,
            };
            for payload in adt.constructors.values() {
                debit_effect_walk_steps(steps)?;
                if let Some(p) = payload {
                    walk_param_polarity_expr(short, qname, &mut out, p, cfg, steps)?;
                }
            }
        }
        PortableTypeDef::Record(rec) => {
            let cfg = HasFieldsScopeConfig {
                param_count,
                mark_declared_params_bidirectional: true,
            };
            for (_, fty) in &rec.fields {
                walk_param_polarity_expr(short, qname, &mut out, fty, cfg, steps)?;
            }
        }
        PortableTypeDef::Alias { target, .. } => {
            let cfg = HasFieldsScopeConfig {
                param_count,
                mark_declared_params_bidirectional: true,
            };
            walk_param_polarity_expr(short, qname, &mut out, target, cfg, steps)?;
        }
        PortableTypeDef::Contract { base, .. } => {
            let cfg = HasFieldsScopeConfig {
                param_count,
                mark_declared_params_bidirectional: true,
            };
            walk_param_polarity_expr(short, qname, &mut out, base, cfg, steps)?;
        }
    }
    Ok(out)
}

struct SchemeConstraintView<'a> {
    scheme_rc_map: BTreeMap<TyVarId, &'a RecordConstraint>,
    scheme_hom_map: BTreeMap<RowVarId, &'a Ty>,
    visited_ty_vars: BTreeSet<(TyVarId, bool)>,
    visited_row_vars: BTreeSet<(RowVarId, bool)>,
    visited_hf: BTreeSet<(usize, usize, bool)>,
    next_hf_scope_id: usize,
}

impl<'a> SchemeConstraintView<'a> {
    fn for_scheme(scheme: &'a Scheme, steps: &mut usize) -> Result<Self, Syntax> {
        let mut scheme_rc_map: BTreeMap<TyVarId, &'a RecordConstraint> = BTreeMap::new();
        let mut scheme_hom_map: BTreeMap<RowVarId, &'a Ty> = BTreeMap::new();
        for (v, rc) in &scheme.record_constraints {
            debit_effect_walk_steps(steps)?;
            scheme_rc_map.insert(*v, rc);
        }
        for (rv, ty) in &scheme.homogeneous_rows {
            debit_effect_walk_steps(steps)?;
            scheme_hom_map.insert(*rv, ty);
        }
        Ok(Self {
            scheme_rc_map,
            scheme_hom_map,
            visited_ty_vars: BTreeSet::new(),
            visited_row_vars: BTreeSet::new(),
            visited_hf: BTreeSet::new(),
            next_hf_scope_id: 0,
        })
    }

    fn empty() -> Self {
        Self {
            scheme_rc_map: BTreeMap::new(),
            scheme_hom_map: BTreeMap::new(),
            visited_ty_vars: BTreeSet::new(),
            visited_row_vars: BTreeSet::new(),
            visited_hf: BTreeSet::new(),
            next_hf_scope_id: 0,
        }
    }
}

type ParamPolarities = Arc<[(bool, bool)]>;

struct EffectWalkCtx<'a> {
    iface_stack: Vec<&'a ModuleInterface>,
    builtin_tags: BTreeSet<EffectTag>,
    local_declared_tags: BTreeSet<EffectTag>,
    nominal_defs_by_qname: BTreeMap<String, Vec<&'a PortableTypeDef>>,
    nominal_defs_by_short: BTreeMap<String, Vec<&'a PortableTypeDef>>,
    trait_defs: BTreeMap<String, Vec<&'a crate::compiler::interface::PortableTraitDef>>,
    param_polarity_cache: HashMap<(usize, usize), ParamPolarities>,
    exported_effects: BTreeSet<EffectTag>,
    steps: usize,
}

impl<'a> EffectWalkCtx<'a> {
    fn debit(&mut self) -> Result<(), Syntax> {
        debit_effect_walk_steps(&mut self.steps)
    }

    fn lookup_record_constraint(
        &mut self,
        sctx: &SchemeConstraintView<'a>,
        v: &TyVarId,
    ) -> Result<Option<&'a RecordConstraint>, Syntax> {
        if let Some(&rc) = sctx.scheme_rc_map.get(v) {
            return Ok(Some(rc));
        }
        for iface in self.iface_stack.iter().rev() {
            debit_effect_walk_steps(&mut self.steps)?;
            if let Some(rc) = iface.free_record_constraints.get(v) {
                return Ok(Some(rc));
            }
        }
        Ok(None)
    }

    fn lookup_homogeneous_row(
        &mut self,
        sctx: &SchemeConstraintView<'a>,
        rv: &RowVarId,
    ) -> Result<Option<&'a Ty>, Syntax> {
        if let Some(&ty) = sctx.scheme_hom_map.get(rv) {
            return Ok(Some(ty));
        }
        for iface in self.iface_stack.iter().rev() {
            debit_effect_walk_steps(&mut self.steps)?;
            if let Some(ty) = iface.free_homogeneous_rows.get(rv) {
                return Ok(Some(ty));
            }
        }
        Ok(None)
    }

    fn charge_tag(&mut self, tag: &EffectTag) {
        if !is_condition_or_warning(tag) {
            self.exported_effects.insert(tag.clone());
        }
    }

    fn charge_portable_effect_row(
        &mut self,
        eff_row: &crate::compiler::interface::PortableEffectRow,
    ) -> Result<(), Syntax> {
        if let Some(ref resolved) = eff_row.resolved_tags {
            for tag in resolved {
                self.debit()?;
                self.charge_tag(tag);
            }
        } else {
            for tag_name in &eff_row.tags {
                self.debit()?;
                if tag_name != "Condition" && tag_name != "Warning" {
                    self.charge_tag(&EffectTag::user(0, tag_name.clone()));
                }
            }
        }
        Ok(())
    }

    fn charge_portable_effect_arg(
        &mut self,
        mut arg: PortableEffectArg<'_>,
        depth: usize,
    ) -> Result<(), Syntax> {
        let mut cur_depth = depth;
        loop {
            self.debit()?;
            if cur_depth > MAX_EFFECT_WALK_DEPTH {
                return Err(Syntax::error_no_note(
                    "Package effect analysis exceeded maximum effect substitution depth",
                ));
            }
            match arg {
                PortableEffectArg::None => return Ok(()),
                PortableEffectArg::Tags(tags) => {
                    for tag in tags {
                        self.debit()?;
                        self.charge_tag(tag);
                    }
                    return Ok(());
                }
                PortableEffectArg::Row { row, parent } => {
                    self.charge_portable_effect_row(row)?;
                    if matches!(
                        row.tail,
                        crate::compiler::interface::PortableEffectTail::OpenVar(0)
                    ) {
                        arg = *parent;
                        cur_depth += 1;
                    } else {
                        return Ok(());
                    }
                }
            }
        }
    }

    fn lookup_trait_defs(
        &self,
        name: &str,
    ) -> Vec<&'a crate::compiler::interface::PortableTraitDef> {
        if let Some(defs) = self.trait_defs.get(name) {
            return defs.clone();
        }
        if let Some((_, tail)) = name.rsplit_once('.') {
            if let Some(defs) = self.trait_defs.get(tail) {
                return defs.clone();
            }
        }
        Vec::new()
    }

    fn walk_constrained_trait_with_tys(
        &mut self,
        target: ConstrainedTraitTarget<'_>,
        active_traits: Option<&ActiveTrait<'_>>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<bool, Syntax> {
        let ConstrainedTraitTarget {
            trait_name,
            bound_tys,
            effect_arg,
        } = target;
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum trait constraint depth",
            ));
        }
        let method_pol = !positive;
        let matching_traits = self.lookup_trait_defs(trait_name);
        if matching_traits.is_empty() {
            for arg_ty in bound_tys {
                self.walk_ty(arg_ty, None, active_traits, true, sctx, depth + 1)?;
                self.walk_ty(arg_ty, None, active_traits, false, sctx, depth + 1)?;
            }
            self.charge_portable_effect_arg(effect_arg, depth + 1)?;
            return Ok(false);
        }
        for trait_def in matching_traits {
            self.debit()?;
            let trait_ptr = core::ptr::from_ref(trait_def);
            if active_traits.is_some_and(|node| node.contains(trait_ptr, method_pol)) {
                for arg_ty in bound_tys {
                    self.walk_ty(arg_ty, None, active_traits, true, sctx, depth + 1)?;
                    self.walk_ty(arg_ty, None, active_traits, false, sctx, depth + 1)?;
                }
                if trait_def.has_effect_param {
                    self.charge_portable_effect_arg(effect_arg, depth + 1)?;
                }
                continue;
            }
            if bound_tys.len() != trait_def.param_count {
                for arg_ty in bound_tys {
                    self.walk_ty(arg_ty, None, active_traits, true, sctx, depth + 1)?;
                    self.walk_ty(arg_ty, None, active_traits, false, sctx, depth + 1)?;
                }
                self.charge_portable_effect_arg(effect_arg, depth + 1)?;
            }
            let env = PortableArgEnv::Tys(bound_tys);
            let next_active_trait = ActiveTrait {
                trait_ptr,
                positive: method_pol,
                prev: active_traits,
            };
            let base_frame = PortableWalkFrame {
                env: &env,
                active: None,
                active_traits: Some(&next_active_trait),
                effect_arg: if trait_def.has_effect_param {
                    effect_arg
                } else {
                    PortableEffectArg::None
                },
                hf_scope: None,
            };
            let cfg = HasFieldsScopeConfig {
                param_count: trait_def.param_count,
                mark_declared_params_bidirectional: true,
            };
            for (_, method_ty) in &trait_def.methods {
                self.walk_scoped_portable_expr(
                    method_ty,
                    base_frame,
                    cfg,
                    method_pol,
                    sctx,
                    depth + 1,
                )?;
            }
        }
        Ok(true)
    }

    fn cached_param_polarities(
        &mut self,
        td: &'a PortableTypeDef,
        arg_count: usize,
    ) -> Result<ParamPolarities, Syntax> {
        self.debit()?;
        let key = (td as *const PortableTypeDef as usize, arg_count);
        if let Some(cached) = self.param_polarity_cache.get(&key) {
            return Ok(Arc::clone(cached));
        }
        let polarities: ParamPolarities = Arc::from(portable_type_def_param_polarities(
            td,
            arg_count,
            &mut self.steps,
        )?);
        self.param_polarity_cache
            .insert(key, Arc::clone(&polarities));
        Ok(polarities)
    }

    fn walk_portable_var_arg(
        &mut self,
        idx: usize,
        frame: PortableWalkFrame<'a, '_>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        match frame.env {
            PortableArgEnv::Tys(tys) => {
                if let Some(arg_ty) = tys.get(idx) {
                    // Stepping out of a nominal body into a strictly smaller
                    // subterm of the caller's `Ty` resets nominal expansion
                    // cycle state so nested instantiations like
                    // `Option[Option[T]]` are never misclassified as cycles.
                    self.walk_ty(arg_ty, None, frame.active_traits, positive, sctx, depth + 1)?;
                }
            }
            PortableArgEnv::Exprs {
                args,
                used,
                parent,
                active: callsite_active,
                active_traits: callsite_active_traits,
                effect_arg: callsite_effect_arg,
                hf_scope: callsite_hf,
            } => {
                if let Some(arg_expr) = args.get(idx) {
                    if let Some(flag) = used.and_then(|flags| flags.get(idx)) {
                        flag.set(true);
                    }
                    let caller_frame = PortableWalkFrame {
                        env: parent,
                        active: *callsite_active,
                        active_traits: *callsite_active_traits,
                        effect_arg: *callsite_effect_arg,
                        hf_scope: *callsite_hf,
                    };
                    self.walk_portable_expr(arg_expr, caller_frame, positive, sctx, depth + 1)?;
                }
            }
        }
        Ok(())
    }

    fn walk_unvisited_has_fields(
        &mut self,
        frame: PortableWalkFrame<'a, '_>,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        let Some(scope) = frame.hf_scope else {
            return Ok(());
        };
        for (&var, hfs) in &scope.map {
            self.debit()?;
            let is_bidirectional = scope.bidirectional_vars.contains(&var);
            let is_unvisited = !sctx.visited_hf.contains(&(scope.id, var, true))
                && !sctx.visited_hf.contains(&(scope.id, var, false));
            if is_bidirectional || is_unvisited {
                for pol in [true, false] {
                    if sctx.visited_hf.insert((scope.id, var, pol)) {
                        self.debit()?;
                        self.walk_portable_var_arg(var, frame, pol, sctx, depth)?;
                        for hf in hfs {
                            self.debit()?;
                            for (_, fty) in &hf.fields {
                                self.walk_portable_expr(fty, frame, pol, sctx, depth + 1)?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn walk_scoped_portable_expr(
        &mut self,
        expr: &'a PortableTypeExpr,
        base: PortableWalkFrame<'a, '_>,
        cfg: HasFieldsScopeConfig,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        let scope_id = sctx.next_hf_scope_id;
        let flat_scope =
            build_flat_has_fields_scope(expr, scope_id, cfg, &mut self.steps, depth)?;
        if flat_scope.is_some() {
            sctx.next_hf_scope_id = sctx.next_hf_scope_id.saturating_add(1);
        }
        let frame = PortableWalkFrame {
            env: base.env,
            active: base.active,
            active_traits: base.active_traits,
            effect_arg: base.effect_arg,
            hf_scope: flat_scope.as_ref(),
        };
        self.walk_portable_expr(expr, frame, positive, sctx, depth)?;
        self.walk_unvisited_has_fields(frame, sctx, depth)?;
        Ok(())
    }

    fn walk_portable_constraints(
        &mut self,
        constraints: &[crate::compiler::interface::PortableTraitConstraint],
        frame: PortableWalkFrame<'a, '_>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        let method_pol = !positive;
        for c in constraints {
            self.debit()?;
            if depth > MAX_EFFECT_WALK_DEPTH {
                return Err(Syntax::error_no_note(
                    "Package effect analysis exceeded maximum trait constraint depth",
                ));
            }
            let matching_traits = self.lookup_trait_defs(c.trait_name.as_str());
            if matching_traits.is_empty() {
                for &v in &c.type_vars {
                    self.walk_portable_expr(
                        &PortableTypeExpr::Var(v),
                        frame,
                        true,
                        sctx,
                        depth + 1,
                    )?;
                    self.walk_portable_expr(
                        &PortableTypeExpr::Var(v),
                        frame,
                        false,
                        sctx,
                        depth + 1,
                    )?;
                }
                if let Some(ref eff_row) = c.effect {
                    self.charge_portable_effect_row(eff_row)?;
                    if matches!(
                        eff_row.tail,
                        crate::compiler::interface::PortableEffectTail::OpenVar(0)
                    ) {
                        self.charge_portable_effect_arg(frame.effect_arg, depth + 1)?;
                    }
                }
                continue;
            }
            let arg_exprs: Vec<PortableTypeExpr> =
                c.type_vars.iter().map(|&v| PortableTypeExpr::Var(v)).collect();
            let parent_eff = frame.effect_arg;
            let eff_arg = match c.effect {
                Some(ref row) => PortableEffectArg::Row {
                    row,
                    parent: &parent_eff,
                },
                None => PortableEffectArg::None,
            };
            for trait_def in matching_traits {
                self.debit()?;
                let trait_ptr = core::ptr::from_ref(trait_def);
                if frame
                    .active_traits
                    .is_some_and(|node| node.contains(trait_ptr, method_pol))
                {
                    for &v in &c.type_vars {
                        self.walk_portable_expr(
                            &PortableTypeExpr::Var(v),
                            frame,
                            true,
                            sctx,
                            depth + 1,
                        )?;
                        self.walk_portable_expr(
                            &PortableTypeExpr::Var(v),
                            frame,
                            false,
                            sctx,
                            depth + 1,
                        )?;
                    }
                    if trait_def.has_effect_param {
                        self.charge_portable_effect_arg(eff_arg, depth + 1)?;
                    }
                    continue;
                }
                if arg_exprs.len() != trait_def.param_count {
                    for &v in &c.type_vars {
                        self.walk_portable_expr(
                            &PortableTypeExpr::Var(v),
                            frame,
                            true,
                            sctx,
                            depth + 1,
                        )?;
                        self.walk_portable_expr(
                            &PortableTypeExpr::Var(v),
                            frame,
                            false,
                            sctx,
                            depth + 1,
                        )?;
                    }
                    self.charge_portable_effect_arg(eff_arg, depth + 1)?;
                }
                let used_flags: Vec<core::cell::Cell<bool>> = (0..arg_exprs.len())
                    .map(|_| core::cell::Cell::new(false))
                    .collect();
                let child_env = PortableArgEnv::Exprs {
                    args: &arg_exprs,
                    used: Some(&used_flags),
                    parent: frame.env,
                    active: frame.active,
                    active_traits: frame.active_traits,
                    effect_arg: frame.effect_arg,
                    hf_scope: frame.hf_scope,
                };
                let next_active_trait = ActiveTrait {
                    trait_ptr,
                    positive: method_pol,
                    prev: frame.active_traits,
                };
                let base_frame = PortableWalkFrame {
                    env: &child_env,
                    active: frame.active,
                    active_traits: Some(&next_active_trait),
                    effect_arg: if trait_def.has_effect_param {
                        eff_arg
                    } else {
                        PortableEffectArg::None
                    },
                    hf_scope: None,
                };
                let cfg = HasFieldsScopeConfig {
                    param_count: trait_def.param_count,
                    mark_declared_params_bidirectional: true,
                };
                for (_, method_ty) in &trait_def.methods {
                    self.walk_scoped_portable_expr(
                        method_ty,
                        base_frame,
                        cfg,
                        method_pol,
                        sctx,
                        depth + 1,
                    )?;
                }
                for (idx, a) in arg_exprs.iter().enumerate() {
                    self.debit()?;
                    if !used_flags[idx].replace(true) {
                        self.walk_portable_expr_eager_side_effects(a, frame, sctx, depth + 1)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn lookup_nominal_defs(&self, name: &str) -> Vec<&'a PortableTypeDef> {
        if name.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
            return self
                .nominal_defs_by_qname
                .get(name)
                .cloned()
                .unwrap_or_default();
        }
        if let Some(defs) = self.nominal_defs_by_short.get(name) {
            return defs.clone();
        }
        if let Some(defs) = self.nominal_defs_by_qname.get(name) {
            return defs.clone();
        }
        if let Some((_, tail)) = name.rsplit_once('.') {
            if let Some(defs) = self.nominal_defs_by_short.get(tail) {
                return defs.clone();
            }
        }
        Vec::new()
    }

    fn walk_interface(&mut self, iface: &'a ModuleInterface, depth: usize) -> Result<(), Syntax> {
        self.iface_stack.push(iface);
        let res = self.walk_interface_inner(iface, depth);
        self.iface_stack.pop();
        res
    }

    fn walk_interface_inner(
        &mut self,
        iface: &'a ModuleInterface,
        depth: usize,
    ) -> Result<(), Syntax> {
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum module nesting depth",
            ));
        }
        for scheme in iface.value_schemes.values() {
            let mut sctx = SchemeConstraintView::for_scheme(scheme, &mut self.steps)?;
            self.walk_ty(&scheme.ty, None, None, true, &mut sctx, 0)?;
            for bound in &scheme.trait_bounds {
                self.debit()?;
                let bound_tys: Vec<Ty> = bound.ty_vars.iter().map(|&v| Ty::Var(v)).collect();
                self.walk_constrained_trait_with_tys(
                    ConstrainedTraitTarget {
                        trait_name: bound.trait_name.as_str(),
                        bound_tys: &bound_tys,
                        effect_arg: PortableEffectArg::None,
                    },
                    None,
                    true,
                    &mut sctx,
                    0,
                )?;
            }
        }
        for impl_def in &iface.trait_exports.impls {
            self.debit()?;
            for tag in &impl_def.effect_tags {
                self.debit()?;
                self.charge_tag(tag);
            }
            let mut sctx = SchemeConstraintView::empty();
            let matching_traits = self.lookup_trait_defs(impl_def.trait_name.as_str());
            if matching_traits.is_empty() {
                self.walk_ty(&impl_def.target_template, None, None, true, &mut sctx, 0)?;
                self.walk_ty(&impl_def.target_template, None, None, false, &mut sctx, 0)?;
            }
            for trait_def in matching_traits {
                self.debit()?;
                let target_args: &[Ty] = match trait_def.param_count {
                    0 => &[],
                    1 => core::slice::from_ref(&impl_def.target_template),
                    n => match &impl_def.target_template {
                        Ty::Tuple(elems) if elems.len() == n => elems.as_slice(),
                        _ => {
                            self.walk_ty(
                                &impl_def.target_template,
                                None,
                                None,
                                true,
                                &mut sctx,
                                0,
                            )?;
                            self.walk_ty(
                                &impl_def.target_template,
                                None,
                                None,
                                false,
                                &mut sctx,
                                0,
                            )?;
                            &[]
                        }
                    },
                };
                let env = PortableArgEnv::Tys(target_args);
                let active_impl_trait = ActiveTrait {
                    trait_ptr: core::ptr::from_ref(trait_def),
                    positive: true,
                    prev: None,
                };
                let base_frame = PortableWalkFrame {
                    env: &env,
                    active: None,
                    active_traits: Some(&active_impl_trait),
                    effect_arg: PortableEffectArg::None,
                    hf_scope: None,
                };
                let cfg = HasFieldsScopeConfig {
                    param_count: trait_def.param_count,
                    mark_declared_params_bidirectional: true,
                };
                for (_, method_ty) in &trait_def.methods {
                    self.walk_scoped_portable_expr(
                        method_ty,
                        base_frame,
                        cfg,
                        true,
                        &mut sctx,
                        0,
                    )?;
                }
            }
            for (c_trait_name, c_ty_param_indices, c_eff, _) in &impl_def.constraints {
                self.debit()?;
                let c_arg_tys: Vec<Ty> = c_ty_param_indices
                    .iter()
                    .map(|&idx| Ty::Var(TyVarId(idx)))
                    .collect();
                let eff_arg = match c_eff {
                    super::unify::ConstraintEffect::Concrete(tags) => {
                        PortableEffectArg::Tags(tags.as_slice())
                    }
                    _ => PortableEffectArg::None,
                };
                let found = self.walk_constrained_trait_with_tys(
                    ConstrainedTraitTarget {
                        trait_name: c_trait_name.as_str(),
                        bound_tys: &c_arg_tys,
                        effect_arg: eff_arg,
                    },
                    None,
                    true,
                    &mut sctx,
                    0,
                )?;
                if !found {
                    self.walk_ty(&impl_def.target_template, None, None, true, &mut sctx, 0)?;
                    self.walk_ty(&impl_def.target_template, None, None, false, &mut sctx, 0)?;
                }
            }
        }
        for sub in iface.nested.values() {
            self.walk_interface(sub, depth + 1)?;
        }
        Ok(())
    }

    fn walk_ty(
        &mut self,
        ty: &Ty,
        active: Option<&ActiveNominal<'a, '_>>,
        active_traits: Option<&ActiveTrait<'_>>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum type nesting depth",
            ));
        }
        match ty {
            Ty::Function { arg, ret, effect } => {
                if positive {
                    let mut cur = effect;
                    loop {
                        match cur {
                            EffectRow::Empty | EffectRow::Var(_) => break,
                            EffectRow::Extend { tag, tail } => {
                                self.debit()?;
                                self.charge_tag(tag);
                                cur = tail;
                            }
                        }
                    }
                }
                self.walk_ty(arg, active, active_traits, !positive, sctx, depth + 1)?;
                self.walk_ty(ret, active, active_traits, positive, sctx, depth + 1)?;
                Ok(())
            }
            Ty::Neg(inner) => self.walk_ty(inner, active, active_traits, !positive, sctx, depth + 1),
            Ty::EffectHandle { tag, arg, ret } => {
                if positive && !is_condition_or_warning(tag) {
                    let should_charge = self.builtin_tags.contains(tag)
                        || is_host_matched_effect_name(&tag.name)
                        || !self.local_declared_tags.contains(tag);
                    if should_charge {
                        self.charge_tag(tag);
                    }
                }
                self.walk_ty(arg, active, active_traits, !positive, sctx, depth + 1)?;
                self.walk_ty(ret, active, active_traits, positive, sctx, depth + 1)?;
                Ok(())
            }
            Ty::Var(v) => {
                if sctx.visited_ty_vars.insert((*v, positive)) {
                    if let Some(rc) = self.lookup_record_constraint(sctx, v)? {
                        for fty in rc.fields.values() {
                            self.walk_ty(fty, active, active_traits, positive, sctx, depth + 1)?;
                        }
                        if let Some(ref hom) = rc.homogeneous {
                            self.walk_ty(hom, active, active_traits, positive, sctx, depth + 1)?;
                        }
                    }
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur = row;
                loop {
                    match cur {
                        FieldRow::Empty => break,
                        FieldRow::Var(rv) => {
                            if sctx.visited_row_vars.insert((*rv, positive)) {
                                if let Some(hom) = self.lookup_homogeneous_row(sctx, rv)? {
                                    self.walk_ty(
                                        hom,
                                        active,
                                        active_traits,
                                        positive,
                                        sctx,
                                        depth + 1,
                                    )?;
                                }
                            }
                            break;
                        }
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            self.debit()?;
                            self.walk_ty(fty, active, active_traits, positive, sctx, depth + 1)?;
                            cur = tail;
                        }
                    }
                }
                Ok(())
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                for x in xs {
                    self.walk_ty(x, active, active_traits, positive, sctx, depth + 1)?;
                }
                Ok(())
            }
            Ty::List(inner) | Ty::Set(inner) => {
                self.walk_ty(inner, active, active_traits, positive, sctx, depth + 1)
            }
            Ty::Map(k, v) => {
                self.walk_ty(k, active, active_traits, positive, sctx, depth + 1)?;
                self.walk_ty(v, active, active_traits, positive, sctx, depth + 1)?;
                Ok(())
            }
            Ty::Named(name, args) => {
                let candidates = self.lookup_nominal_defs(name);
                if candidates.is_empty() {
                    for a in args {
                        self.walk_ty(a, active, active_traits, positive, sctx, depth + 1)?;
                        self.walk_ty(a, active, active_traits, !positive, sctx, depth + 1)?;
                    }
                    return Ok(());
                }
                let child_env = PortableArgEnv::Tys(args);
                let ambiguous = candidates.len() > 1;
                for td in candidates {
                    let qname = td.qualified_name();
                    if active.is_some_and(|node| node.contains(qname, positive)) {
                        if !args.is_empty() {
                            let polarities = self.cached_param_polarities(td, args.len())?;
                            for (idx, a) in args.iter().enumerate() {
                                let (uses_pos, uses_neg) =
                                    polarities.get(idx).copied().unwrap_or((true, false));
                                if uses_pos || !uses_neg {
                                    self.walk_ty(
                                        a,
                                        active,
                                        active_traits,
                                        positive,
                                        sctx,
                                        depth + 1,
                                    )?;
                                }
                                if uses_neg {
                                    self.walk_ty(
                                        a,
                                        active,
                                        active_traits,
                                        !positive,
                                        sctx,
                                        depth + 1,
                                    )?;
                                }
                            }
                        }
                    } else {
                        let next_active = ActiveNominal {
                            qname,
                            positive,
                            prev: active,
                        };
                        let base_frame = PortableWalkFrame {
                            env: &child_env,
                            active: Some(&next_active),
                            active_traits,
                            effect_arg: PortableEffectArg::None,
                            hf_scope: None,
                        };
                        self.walk_portable_type_def(td, base_frame, positive, sctx, depth + 1)?;
                    }
                }
                if ambiguous {
                    for a in args {
                        self.walk_ty(a, active, active_traits, positive, sctx, depth + 1)?;
                    }
                }
                Ok(())
            }
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(_)
            | Ty::Skolem(_, _) => Ok(()),
            _ => Ok(()),
        }
    }

    fn walk_portable_type_def(
        &mut self,
        td: &'a PortableTypeDef,
        base_frame: PortableWalkFrame<'a, '_>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum nominal type depth",
            ));
        }
        let param_count = portable_type_def_param_count(td);
        let base_frame = PortableWalkFrame {
            effect_arg: PortableEffectArg::None,
            hf_scope: None,
            ..base_frame
        };
        match td {
            PortableTypeDef::Adt(adt) => {
                let cfg = HasFieldsScopeConfig {
                    param_count,
                    mark_declared_params_bidirectional: false,
                };
                for payload in adt.constructors.values() {
                    self.debit()?;
                    if let Some(payload) = payload {
                        self.walk_scoped_portable_expr(
                            payload,
                            base_frame,
                            cfg,
                            positive,
                            sctx,
                            depth + 1,
                        )?;
                    }
                }
            }
            PortableTypeDef::Record(rec) => {
                let cfg = HasFieldsScopeConfig {
                    param_count,
                    mark_declared_params_bidirectional: true,
                };
                for (_, fty) in &rec.fields {
                    self.walk_scoped_portable_expr(
                        fty,
                        base_frame,
                        cfg,
                        positive,
                        sctx,
                        depth + 1,
                    )?;
                }
            }
            PortableTypeDef::Alias { target, .. } => {
                let cfg = HasFieldsScopeConfig {
                    param_count,
                    mark_declared_params_bidirectional: true,
                };
                self.walk_scoped_portable_expr(
                    target,
                    base_frame,
                    cfg,
                    positive,
                    sctx,
                    depth + 1,
                )?;
            }
            PortableTypeDef::Contract { base, .. } => {
                let cfg = HasFieldsScopeConfig {
                    param_count,
                    mark_declared_params_bidirectional: true,
                };
                self.walk_scoped_portable_expr(
                    base,
                    base_frame,
                    cfg,
                    positive,
                    sctx,
                    depth + 1,
                )?;
            }
        }
        Ok(())
    }

    fn walk_portable_expr(
        &mut self,
        expr: &PortableTypeExpr,
        frame: PortableWalkFrame<'a, '_>,
        positive: bool,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum portable type nesting depth",
            ));
        }
        match expr {
            PortableTypeExpr::Var(idx) => {
                let var = *idx as usize;
                self.walk_portable_var_arg(var, frame, positive, sctx, depth)?;
                if let Some(scope) = frame.hf_scope {
                    if let Some(hfs) = scope.map.get(&var) {
                        if sctx.visited_hf.insert((scope.id, var, positive)) {
                            for hf in hfs {
                                self.debit()?;
                                for (_, fty) in &hf.fields {
                                    self.walk_portable_expr(
                                        fty,
                                        frame,
                                        positive,
                                        sctx,
                                        depth + 1,
                                    )?;
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            PortableTypeExpr::Function { arg, ret, effects } => {
                if positive {
                    if let Some(eff_row) = effects {
                        self.charge_portable_effect_row(eff_row)?;
                        if matches!(
                            eff_row.tail,
                            crate::compiler::interface::PortableEffectTail::OpenVar(0)
                        ) {
                            self.charge_portable_effect_arg(frame.effect_arg, depth + 1)?;
                        }
                    }
                }
                self.walk_portable_expr(arg, frame, !positive, sctx, depth + 1)?;
                self.walk_portable_expr(ret, frame, positive, sctx, depth + 1)?;
                Ok(())
            }
            PortableTypeExpr::Neg(inner) => {
                self.walk_portable_expr(inner, frame, !positive, sctx, depth + 1)
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    self.walk_portable_expr(x, frame, positive, sctx, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::List(inner) => {
                self.walk_portable_expr(inner, frame, positive, sctx, depth + 1)
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.walk_portable_expr(fty, frame, positive, sctx, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Named(name, args) => {
                let candidates = self.lookup_nominal_defs(name);
                if candidates.is_empty() {
                    let builtin_covariant = matches!(name.as_str(), "List" | "Set" | "Map");
                    for a in args {
                        self.walk_portable_expr(a, frame, positive, sctx, depth + 1)?;
                        if !builtin_covariant {
                            self.walk_portable_expr(a, frame, !positive, sctx, depth + 1)?;
                        }
                    }
                    return Ok(());
                }
                let ambiguous = candidates.len() > 1;
                for sub_td in candidates {
                    let qname = sub_td.qualified_name();
                    if frame.active.is_some_and(|node| node.contains(qname, positive)) {
                        if !args.is_empty() {
                            let polarities = self.cached_param_polarities(sub_td, args.len())?;
                            for (idx, a) in args.iter().enumerate() {
                                let (uses_pos, uses_neg) =
                                    polarities.get(idx).copied().unwrap_or((true, false));
                                if uses_pos || !uses_neg {
                                    self.walk_portable_expr(a, frame, positive, sctx, depth + 1)?;
                                }
                                if uses_neg {
                                    self.walk_portable_expr(a, frame, !positive, sctx, depth + 1)?;
                                }
                            }
                        }
                    } else {
                        let used_flags: Vec<core::cell::Cell<bool>> =
                            (0..args.len()).map(|_| core::cell::Cell::new(false)).collect();
                        let child_env = PortableArgEnv::Exprs {
                            args,
                            used: Some(&used_flags),
                            parent: frame.env,
                            active: frame.active,
                            active_traits: frame.active_traits,
                            effect_arg: frame.effect_arg,
                            hf_scope: frame.hf_scope,
                        };
                        let next_active = ActiveNominal {
                            qname,
                            positive,
                            prev: frame.active,
                        };
                        let base_frame = PortableWalkFrame {
                            env: &child_env,
                            active: Some(&next_active),
                            active_traits: frame.active_traits,
                            effect_arg: PortableEffectArg::None,
                            hf_scope: None,
                        };
                        self.walk_portable_type_def(sub_td, base_frame, positive, sctx, depth + 1)?;
                        for (idx, a) in args.iter().enumerate() {
                            self.debit()?;
                            if !used_flags[idx].replace(true) {
                                self.walk_portable_expr_eager_side_effects(
                                    a,
                                    frame,
                                    sctx,
                                    depth + 1,
                                )?;
                            }
                        }
                    }
                }
                if ambiguous {
                    for a in args {
                        self.walk_portable_expr(a, frame, positive, sctx, depth + 1)?;
                    }
                }
                Ok(())
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields: _,
                ty,
            } => {
                self.walk_portable_constraints(constraints, frame, positive, sctx, depth)?;
                self.walk_portable_expr(ty, frame, positive, sctx, depth + 1)
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => Ok(()),
        }
    }

    fn walk_portable_expr_eager_side_effects<'b>(
        &mut self,
        expr: &'b PortableTypeExpr,
        frame: PortableWalkFrame<'a, 'b>,
        sctx: &mut SchemeConstraintView<'a>,
        depth: usize,
    ) -> Result<(), Syntax> {
        self.debit()?;
        if depth > MAX_EFFECT_WALK_DEPTH {
            return Err(Syntax::error_no_note(
                "Package effect analysis exceeded maximum portable type nesting depth",
            ));
        }
        match expr {
            PortableTypeExpr::Var(idx) => {
                let var = *idx as usize;
                if let PortableArgEnv::Exprs {
                    args,
                    used: Some(flags),
                    parent,
                    active: callsite_active,
                    active_traits: callsite_active_traits,
                    effect_arg: callsite_effect_arg,
                    hf_scope: callsite_hf,
                } = frame.env
                {
                    if let Some(arg_expr) = args.get(var) {
                        let already = flags.get(var).map(|f| f.replace(true)).unwrap_or(false);
                        if !already {
                            let caller_frame = PortableWalkFrame {
                                env: parent,
                                active: *callsite_active,
                                active_traits: *callsite_active_traits,
                                effect_arg: *callsite_effect_arg,
                                hf_scope: *callsite_hf,
                            };
                            self.walk_portable_expr_eager_side_effects(
                                arg_expr,
                                caller_frame,
                                sctx,
                                depth + 1,
                            )?;
                        }
                    }
                }
                Ok(())
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                if !constraints.is_empty() {
                    self.walk_portable_constraints(constraints, frame, true, sctx, depth + 1)?;
                }
                if !has_fields.is_empty() {
                    let mut needs_local_scope = false;
                    for hf in has_fields {
                        self.debit()?;
                        let var = hf.var as usize;
                        if let Some(scope) = frame.hf_scope.filter(|s| s.map.contains_key(&var)) {
                            for pol in [true, false] {
                                if sctx.visited_hf.insert((scope.id, var, pol)) {
                                    self.debit()?;
                                    self.walk_portable_var_arg(var, frame, pol, sctx, depth)?;
                                    if let Some(hfs) = scope.map.get(&var) {
                                        for shf in hfs {
                                            self.debit()?;
                                            for (_, fty) in &shf.fields {
                                                self.walk_portable_expr(
                                                    fty,
                                                    frame,
                                                    pol,
                                                    sctx,
                                                    depth + 1,
                                                )?;
                                            }
                                        }
                                    }
                                }
                            }
                        } else {
                            needs_local_scope = true;
                        }
                    }
                    if needs_local_scope {
                        let scope_id = sctx.next_hf_scope_id;
                        let cfg = HasFieldsScopeConfig {
                            param_count: 0,
                            mark_declared_params_bidirectional: true,
                        };
                        let mut local_scope = build_flat_has_fields_scope(
                            expr,
                            scope_id,
                            cfg,
                            &mut self.steps,
                            depth + 1,
                        )?;
                        if let Some(ref mut scope) = local_scope {
                            sctx.next_hf_scope_id = sctx.next_hf_scope_id.saturating_add(1);
                            let vars: Vec<usize> = scope.map.keys().copied().collect();
                            for v in vars {
                                self.debit()?;
                                scope.bidirectional_vars.insert(v);
                            }
                        }
                        let local_frame = PortableWalkFrame {
                            env: frame.env,
                            active: frame.active,
                            active_traits: frame.active_traits,
                            effect_arg: frame.effect_arg,
                            hf_scope: local_scope.as_ref(),
                        };
                        self.walk_unvisited_has_fields(local_frame, sctx, depth + 1)?;
                    }
                    for hf in has_fields {
                        self.debit()?;
                        for (_, fty) in &hf.fields {
                            self.walk_portable_expr_eager_side_effects(
                                fty,
                                frame,
                                sctx,
                                depth + 1,
                            )?;
                        }
                    }
                }
                self.walk_portable_expr_eager_side_effects(ty, frame, sctx, depth + 1)
            }
            PortableTypeExpr::Named(name, args) => {
                // Call-by-value scan matching `unify/decls.rs`: eagerly scan
                // every type argument for unification side effects before
                // expanding transparent aliases or contracts.
                for a in args {
                    self.walk_portable_expr_eager_side_effects(a, frame, sctx, depth + 1)?;
                }
                let candidates = self.lookup_nominal_defs(name);
                if candidates.is_empty() {
                    if !args.is_empty() && !matches!(name.as_str(), "List" | "Set" | "Map") {
                        for a in args {
                            self.walk_portable_expr(a, frame, true, sctx, depth + 1)?;
                            self.walk_portable_expr(a, frame, false, sctx, depth + 1)?;
                        }
                    }
                    return Ok(());
                }
                for sub_td in candidates {
                    self.debit()?;
                    let body = match sub_td {
                        PortableTypeDef::Alias { target, .. } => target,
                        PortableTypeDef::Contract { base, .. } => base,
                        PortableTypeDef::Adt(_) | PortableTypeDef::Record(_) => continue,
                    };
                    let qname = sub_td.qualified_name();
                    if frame.active.is_some_and(|node| node.contains_any(qname)) {
                        if !args.is_empty() {
                            let polarities = self.cached_param_polarities(sub_td, args.len())?;
                            for (idx, a) in args.iter().enumerate() {
                                let (uses_pos, uses_neg) =
                                    polarities.get(idx).copied().unwrap_or((true, true));
                                if uses_pos {
                                    self.walk_portable_expr(a, frame, true, sctx, depth + 1)?;
                                }
                                if uses_neg {
                                    self.walk_portable_expr(a, frame, false, sctx, depth + 1)?;
                                }
                            }
                        }
                        continue;
                    }
                    let next_active_pos = ActiveNominal {
                        qname,
                        positive: true,
                        prev: frame.active,
                    };
                    let next_active_neg = ActiveNominal {
                        qname,
                        positive: false,
                        prev: Some(&next_active_pos),
                    };
                    let scope_id = sctx.next_hf_scope_id;
                    let cfg = HasFieldsScopeConfig {
                        param_count: portable_type_def_param_count(sub_td),
                        mark_declared_params_bidirectional: true,
                    };
                    let mut sub_scope = build_flat_has_fields_scope(
                        body,
                        scope_id,
                        cfg,
                        &mut self.steps,
                        depth + 1,
                    )?;
                    if let Some(ref mut scope) = sub_scope {
                        sctx.next_hf_scope_id = sctx.next_hf_scope_id.saturating_add(1);
                        let vars: Vec<usize> = scope.map.keys().copied().collect();
                        for v in vars {
                            self.debit()?;
                            scope.bidirectional_vars.insert(v);
                        }
                    }
                    let sub_env = PortableArgEnv::Exprs {
                        args,
                        used: None,
                        parent: frame.env,
                        active: frame.active,
                        active_traits: frame.active_traits,
                        effect_arg: frame.effect_arg,
                        hf_scope: frame.hf_scope,
                    };
                    let sub_frame = PortableWalkFrame {
                        env: &sub_env,
                        active: Some(&next_active_neg),
                        active_traits: frame.active_traits,
                        effect_arg: PortableEffectArg::None,
                        hf_scope: sub_scope.as_ref(),
                    };
                    if sub_scope.is_some() {
                        self.walk_unvisited_has_fields(sub_frame, sctx, depth + 1)?;
                    }
                    self.walk_portable_expr_eager_side_effects(body, sub_frame, sctx, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                // Intentionally do not charge `effects`: inert phantom function
                // arguments such as `Phantom[() -> Option[String] can Read-Env]`
                // carry no unification side effects and must remain pure.
                self.walk_portable_expr_eager_side_effects(arg, frame, sctx, depth + 1)?;
                self.walk_portable_expr_eager_side_effects(ret, frame, sctx, depth + 1)
            }
            PortableTypeExpr::Neg(inner) | PortableTypeExpr::List(inner) => {
                self.walk_portable_expr_eager_side_effects(inner, frame, sctx, depth + 1)
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    self.walk_portable_expr_eager_side_effects(x, frame, sctx, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.walk_portable_expr_eager_side_effects(fty, frame, sctx, depth + 1)?;
                }
                Ok(())
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => Ok(()),
        }
    }
}

fn macro_module_has_exports(
    mm: &crate::compiler::expand::MacroModule,
    steps: &mut usize,
    depth: usize,
) -> Result<bool, Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    if !mm.macros.is_empty() {
        return Ok(true);
    }
    for sub in mm.submodules.values() {
        if macro_module_has_exports(sub, steps, depth + 1)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn interface_exports_macros(
    iface: &ModuleInterface,
    steps: &mut usize,
    depth: usize,
) -> Result<bool, Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    if macro_module_has_exports(&iface.macros, steps, depth)? {
        return Ok(true);
    }
    for sub in iface.nested.values() {
        if interface_exports_macros(sub, steps, depth + 1)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn interface_has_module_init_mut(
    iface: &ModuleInterface,
    steps: &mut usize,
    depth: usize,
) -> Result<bool, Syntax> {
    debit_effect_walk_steps(steps)?;
    if depth > MAX_EFFECT_WALK_DEPTH {
        return Err(Syntax::error_no_note(
            "Package effect analysis exceeded maximum module nesting depth",
        ));
    }
    if iface.has_module_init_mut {
        return Ok(true);
    }
    for sub in iface.nested.values() {
        if interface_has_module_init_mut(sub, steps, depth + 1)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn collect_package_effects_inner(
    root_interface: &ModuleInterface,
    init_effects: &BTreeSet<EffectTag>,
    builtin_interfaces: &[&ModuleInterface],
    extra_child_interfaces: &[&ModuleInterface],
) -> Result<PackageEffectReport, Syntax> {
    let mut steps = MAX_EFFECT_WALK_STEPS;

    let exports_macros = interface_exports_macros(root_interface, &mut steps, 0)?;
    let mut has_module_init_mut = interface_has_module_init_mut(root_interface, &mut steps, 0)?;
    if !has_module_init_mut {
        for iface in extra_child_interfaces {
            if !iface.is_builtin_std && interface_has_module_init_mut(iface, &mut steps, 0)? {
                has_module_init_mut = true;
                break;
            }
        }
    }

    let mut builtin_tags = BTreeSet::new();
    for iface in builtin_interfaces {
        collect_builtin_effect_tags(iface, &mut builtin_tags, &mut steps, 0)?;
    }

    let mut local_declared_tags = BTreeSet::new();
    collect_local_effect_tags(
        root_interface,
        &builtin_tags,
        &mut local_declared_tags,
        &mut steps,
        0,
    )?;

    let mut nominal_defs_by_qname: BTreeMap<String, Vec<&PortableTypeDef>> = BTreeMap::new();
    let mut nominal_defs_by_short: BTreeMap<String, Vec<&PortableTypeDef>> = BTreeMap::new();
    collect_nominal_defs(
        root_interface,
        &mut nominal_defs_by_qname,
        &mut nominal_defs_by_short,
        &mut steps,
        0,
    )?;
    for iface in extra_child_interfaces {
        collect_nominal_defs(
            iface,
            &mut nominal_defs_by_qname,
            &mut nominal_defs_by_short,
            &mut steps,
            0,
        )?;
    }
    for iface in builtin_interfaces {
        collect_nominal_defs(
            iface,
            &mut nominal_defs_by_qname,
            &mut nominal_defs_by_short,
            &mut steps,
            0,
        )?;
    }

    let mut trait_defs: BTreeMap<String, Vec<&crate::compiler::interface::PortableTraitDef>> =
        BTreeMap::new();
    collect_trait_defs(root_interface, &mut trait_defs, &mut steps, 0)?;
    for iface in extra_child_interfaces {
        collect_trait_defs(iface, &mut trait_defs, &mut steps, 0)?;
    }
    for iface in builtin_interfaces {
        collect_trait_defs(iface, &mut trait_defs, &mut steps, 0)?;
    }

    let mut ctx = EffectWalkCtx {
        iface_stack: Vec::new(),
        builtin_tags,
        local_declared_tags,
        nominal_defs_by_qname,
        nominal_defs_by_short,
        trait_defs,
        param_polarity_cache: HashMap::new(),
        exported_effects: BTreeSet::new(),
        steps,
    };
    ctx.walk_interface(root_interface, 0)?;

    let filtered_init: BTreeSet<EffectTag> = init_effects
        .iter()
        .filter(|t| !is_condition_or_warning(t))
        .cloned()
        .collect();

    let mut effect_names = BTreeSet::new();
    for tag in filtered_init.iter().chain(ctx.exported_effects.iter()) {
        effect_names.insert(tag.name.clone());
    }
    if has_module_init_mut {
        effect_names.insert(String::from(MODULE_MUT_CAPABILITY));
    }

    Ok(PackageEffectReport {
        init_effects: filtered_init,
        exported_effects: ctx.exported_effects,
        effect_names,
        exports_macros,
    })
}

/// Extracts a polarity-aware [`PackageEffectReport`] from a compiled root
/// [`ModuleInterface`], its combined initialization effects, and the built-in
/// prelude / `std.*` interfaces in scope.
pub fn collect_package_effects(
    root_interface: &ModuleInterface,
    init_effects: &BTreeSet<EffectTag>,
    builtin_interfaces: &[&ModuleInterface],
) -> Result<PackageEffectReport, Syntax> {
    collect_package_effects_inner(root_interface, init_effects, builtin_interfaces, &[])
}

fn build_dep_inputs_from_ifaces<'a>(
    prelude_iface: Option<&'a ModuleInterface>,
    std_mods: &'a [(crate::prelude::StdMod, Arc<CompiledModule>)],
    std_bundle_iface: Option<&'a ModuleInterface>,
    siblings: &'a [(String, Arc<ModuleInterface>)],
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
    for (sib_name, sib_iface) in siblings {
        deps.push(DepInput {
            param_name: hidden_mod_name(sib_name),
            interface: sib_iface.as_ref(),
            kind: DepBindingKind::SiblingMod {
                sibling_name: sib_name.as_str(),
            },
        });
    }
    deps
}

struct FrontAnalysisState {
    front_cache: HashMap<CompileKey, (Arc<ModuleInterface>, BTreeSet<EffectTag>)>,
    all_by_id: HashMap<ModuleId, Arc<ModuleInterface>>,
    collected_init_effects: BTreeSet<EffectTag>,
    collected_child_ifaces: Vec<Arc<ModuleInterface>>,
}

#[allow(clippy::too_many_arguments, clippy::only_used_in_recursion)]
fn compile_children_front_only(
    children: &[(String, PreReadModule<'_>)],
    path_prefix: &str,
    allow_user_macros: bool,
    prelude_iface: &ModuleInterface,
    base_macros: &MacroModule,
    inherited_macros: &mut MacroModule,
    visible_siblings: &mut Vec<(String, Arc<ModuleInterface>)>,
    state: &mut FrontAnalysisState,
) -> Result<(), Syntax> {
    if children.is_empty() {
        return Ok(());
    }
    let order = topo_sort_siblings(children)?;
    let mut root_only_siblings: Vec<(String, Arc<ModuleInterface>)> = Vec::new();
    let mut root_only_macros: Vec<(String, MacroModule)> = Vec::new();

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
            compile_children_front_only(
                &node.children,
                &canonical,
                allow_user_macros,
                prelude_iface,
                base_macros,
                &mut inner_macros,
                &mut inner_siblings,
                state,
            )?;
        }

        let mut node_idents = HashSet::new();
        node.collect_all_idents(&mut node_idents);
        let mut needed_sib_ids: HashSet<ModuleId> = HashSet::new();
        for (sib_name, sib_iface) in &inner_siblings {
            if node_idents.contains(sib_name) {
                needed_sib_ids.insert(sib_iface.id);
                let mut stack: Vec<ModuleId> = sib_iface.dep_order.iter().map(|(_, id)| *id).collect();
                while let Some(dep_id) = stack.pop() {
                    if needed_sib_ids.insert(dep_id) {
                        if let Some(dm) = state.all_by_id.get(&dep_id) {
                            for (_, sub_id) in &dm.dep_order {
                                stack.push(*sub_id);
                            }
                        }
                    }
                }
            }
        }
        let filtered_siblings: Vec<(String, Arc<ModuleInterface>)> = inner_siblings
            .iter()
            .filter(|(sib_name, sib_iface)| {
                node_idents.contains(sib_name) || needed_sib_ids.contains(&sib_iface.id)
            })
            .cloned()
            .collect();

        let node_std_needs = node.total_std_needs();
        let filtered_std_mods: Vec<(crate::prelude::StdMod, Arc<CompiledModule>)> =
            if node_std_needs.any() {
                let wanted = crate::prelude::cached_std_modules(node_std_needs);
                for (_, m) in &wanted {
                    state
                        .all_by_id
                        .entry(m.interface.id)
                        .or_insert_with(|| Arc::new(m.interface.clone()));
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

        let deps = build_dep_inputs_from_ifaces(
            Some(prelude_iface),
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
        let dep_iface_hashes: Vec<(&str, InterfaceHash)> = deps
            .iter()
            .map(|d| (d.param_name.as_str(), d.interface.interface_hash))
            .collect();
        let compile_key = CompileKey::compute(
            &canonical,
            node.module.source().contents.as_bytes(),
            &dep_iface_hashes,
            true,
            allow_user_macros,
            false,
            &[],
        );

        let cached_front = state.front_cache.get(&compile_key).and_then(|hit| {
            if hit.0.id == mod_id {
                Some((Arc::clone(&hit.0), hit.1.clone(), false))
            } else {
                let rebound_dep_order = rebind_dep_order_for_deps(&hit.0.dep_order, &deps)?;
                let mut rebound_iface = (*hit.0).clone();
                rebound_iface.rebind_ids_for_cache_hit(mod_id, rebound_dep_order);
                Some((Arc::new(rebound_iface), hit.1.clone(), true))
            }
        });

        let (iface, init_effs) = if let Some((iface, effs, was_rebound)) = cached_front {
            if was_rebound {
                state
                    .front_cache
                    .insert(compile_key, (Arc::clone(&iface), effs.clone()));
            }
            (iface, effs)
        } else {
            let front = compile_module_unit_front(
                Arc::clone(node.module.source()),
                &canonical,
                true,
                allow_user_macros,
                false,
                &inner_macros,
                &deps,
                Some(node.tree.clone()),
            )?;
            drop(front.codegen);
            let iface = Arc::new(front.interface);
            let effs = front.init_effects;
            state
                .front_cache
                .insert(compile_key, (Arc::clone(&iface), effs.clone()));
            (iface, effs)
        };

        if !iface.is_builtin_std {
            state.collected_init_effects.extend(init_effs);
            state.collected_child_ifaces.push(Arc::clone(&iface));
        }
        state.all_by_id.insert(iface.id, Arc::clone(&iface));

        if node.module.is_root_only() {
            if !iface.macros.is_empty() {
                root_only_macros.push((name.clone(), iface.macros.clone()));
            }
            root_only_siblings.push((name.clone(), iface));
        } else {
            if !iface.macros.is_empty() {
                inherited_macros
                    .hidden_submodules
                    .insert(name.clone(), iface.macros.clone());
            }
            visible_siblings.push((name.clone(), iface));
        }
    }
    for (name, macs) in root_only_macros {
        inherited_macros.hidden_submodules.insert(name, macs);
    }
    visible_siblings.extend(root_only_siblings);
    Ok(())
}

/// Runs front-end-only static type/effect analysis (skipping trait elaboration
/// and bytecode generation) on a package [`Module`] tree and returns its
/// polarity-aware [`PackageEffectReport`].
#[inline(never)]
pub fn analyze_package_effects(
    module: &Module,
    edition: Edition,
    allow_macros: bool,
) -> Result<PackageEffectReport, Syntax> {
    match edition {
        Edition::E2026 => {}
    }

    let pre_read = PreReadModule::read_tree(module, true)?;
    let total_std = pre_read.total_std_needs();

    let prelude_iface = crate::prelude::cached_prelude_interface();
    let std_mods = if total_std.any() {
        crate::prelude::cached_std_modules(total_std)
    } else {
        Vec::new()
    };

    let base_macros =
        crate::prelude::build_inherited_macros_from_iface(Some(prelude_iface.as_ref()), &std_mods)
            .into_owned();

    let mut state = FrontAnalysisState {
        front_cache: HashMap::new(),
        all_by_id: HashMap::new(),
        collected_init_effects: BTreeSet::new(),
        collected_child_ifaces: Vec::new(),
    };
    state
        .all_by_id
        .insert(prelude_iface.id, Arc::clone(&prelude_iface));
    for (_, m) in &std_mods {
        state
            .all_by_id
            .insert(m.interface.id, Arc::new(m.interface.clone()));
    }

    let mut sibling_macros = base_macros.clone();
    let mut compiled_siblings: Vec<(String, Arc<ModuleInterface>)> = Vec::new();
    let root_name = module
        .name()
        .unwrap_or_else(|| "<package>".to_string());

    compile_children_front_only(
        &pre_read.children,
        &root_name,
        allow_macros,
        prelude_iface.as_ref(),
        &base_macros,
        &mut sibling_macros,
        &mut compiled_siblings,
        &mut state,
    )?;

    let any_child_macros = state
        .collected_child_ifaces
        .iter()
        .any(|iface| !iface.macros.is_empty());
    let root_std_mods: Vec<(crate::prelude::StdMod, Arc<CompiledModule>)> = if any_child_macros {
        std_mods.clone()
    } else {
        let root_needs = pre_read.std_needs.with_transitive();
        if root_needs.any() {
            crate::prelude::cached_std_modules(root_needs)
        } else {
            Vec::new()
        }
    };
    let root_std_bundle_iface = if !root_std_mods.is_empty() {
        Some(crate::prelude::build_std_bundle_interface(&root_std_mods))
    } else {
        None
    };

    let deps = build_dep_inputs_from_ifaces(
        Some(prelude_iface.as_ref()),
        &root_std_mods,
        root_std_bundle_iface.as_ref(),
        &compiled_siblings,
    );
    let root_front = compile_module_unit_front(
        Arc::clone(module.source()),
        &root_name,
        true,
        allow_macros,
        false,
        &sibling_macros,
        &deps,
        Some(pre_read.tree),
    )?;
    drop(root_front.codegen);

    let mut all_init_effects = state.collected_init_effects;
    all_init_effects.extend(root_front.init_effects);

    let mut builtin_ifaces: Vec<&ModuleInterface> = Vec::with_capacity(1 + std_mods.len());
    builtin_ifaces.push(prelude_iface.as_ref());
    for (_, m) in &std_mods {
        builtin_ifaces.push(&m.interface);
    }
    let child_iface_refs: Vec<&ModuleInterface> = state
        .collected_child_ifaces
        .iter()
        .map(|i| i.as_ref())
        .collect();

    collect_package_effects_inner(
        &root_front.interface,
        &all_init_effects,
        &builtin_ifaces,
        &child_iface_refs,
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
                    Ok((nodes, locals, BTreeSet::new()))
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

    #[test]
    fn collect_package_effects_conservatively_walks_unknown_traits_nominals_and_has_fields_polarity() {
        use crate::compiler::interface::{
            PortableEffectRow, PortableEffectTail, PortableHasFieldsConstraint, PortableImplDef,
            PortableRecordDef, PortableTypeDef, PortableTypeExpr,
        };

        let read_env_tag = EffectTag::user(0, String::from("Read-Env"));
        let effectful_thunk = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::String),
            effect: EffectRow::Extend {
                tag: read_env_tag.clone(),
                tail: Box::new(EffectRow::Empty),
            },
        };
        let contra_callback = Ty::Function {
            arg: Box::new(effectful_thunk),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::Empty,
        };

        // 1. [B-L3] Exported impl for an unknown trait (absent from `trait_defs`)
        //    must walk `target_template` under both polarities so a contravariant
        //    callback target reports `Read-Env`.
        let mut unknown_trait_iface =
            ModuleInterface::empty(ModuleId([1u8; 32]), String::from("unknown_trait"), false);
        unknown_trait_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Missing-Trait"),
            param_count: 1,
            target_template: contra_callback.clone(),
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_missing"),
            origin: (ModuleId([1u8; 32]), String::from("Missing-Trait")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let report_trait =
            collect_package_effects(&unknown_trait_iface, &BTreeSet::new(), &[])
                .expect("collect_package_effects on unknown trait");
        assert!(
            report_trait.effect_names.contains("Read-Env"),
            "unknown trait impl must walk target_template under both polarities, got: {:?}",
            report_trait.effect_names
        );

        // 2. [B-L3] Unknown `Ty::Named` constructor (direct caller with empty builtins)
        //    must walk type args under both polarities so `Mystery[(() -> String can Read-Env) -> ()]`
        //    reports `Read-Env`.
        let mut unknown_ty_iface =
            ModuleInterface::empty(ModuleId([2u8; 32]), String::from("unknown_ty"), false);
        unknown_ty_iface.value_schemes.insert(
            String::from("v"),
            Scheme::mono(Ty::Named(
                String::from("Mystery"),
                vec![contra_callback],
            )),
        );
        let report_ty = collect_package_effects(&unknown_ty_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on unknown Ty::Named");
        assert!(
            report_ty.effect_names.contains("Read-Env"),
            "unknown Ty::Named must walk args under both polarities, got: {:?}",
            report_ty.effect_names
        );

        // 3. [B-L3] Unknown `PortableTypeExpr::Named` inside a record field must also
        //    walk type args under both polarities.
        let mut unknown_pte_iface =
            ModuleInterface::empty(ModuleId([3u8; 32]), String::from("unknown_pte"), false);
        let pte_thunk = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Unit),
            ret: Box::new(PortableTypeExpr::String),
            effects: Some(PortableEffectRow {
                tags: vec![String::from("Read-Env")],
                resolved_tags: Some(vec![read_env_tag]),
                tail: PortableEffectTail::Closed,
            }),
        };
        let pte_contra = PortableTypeExpr::Function {
            arg: Box::new(pte_thunk),
            ret: Box::new(PortableTypeExpr::Unit),
            effects: None,
        };
        let rec_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Wrap"),
            qualified_name: String::from("Wrap@unknown_pte.1"),
            param_count: 0,
            fields: vec![(
                String::from("inner"),
                PortableTypeExpr::Named(String::from("Unknown-Box"), vec![pte_contra]),
            )],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        unknown_pte_iface
            .type_exports
            .insert(String::from("Wrap"), (rec_td, Vec::new()));
        unknown_pte_iface.value_schemes.insert(
            String::from("w"),
            Scheme::mono(Ty::Named(String::from("Wrap@unknown_pte.1"), Vec::new())),
        );
        let report_pte = collect_package_effects(&unknown_pte_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on unknown PortableTypeExpr::Named");
        assert!(
            report_pte.effect_names.contains("Read-Env"),
            "unknown PortableTypeExpr::Named must walk args under both polarities, got: {:?}",
            report_pte.effect_names
        );

        // 4. [R2-C2] `portable_type_def_param_polarities` tracks `has_fields` polarity
        //    at the use site of the constrained variable (`r` in negative arg position
        //    flips `b` to contravariant).
        let constrained_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Constrained-Rec"),
            qualified_name: String::from("Constrained-Rec@test.1"),
            param_count: 1,
            fields: vec![(
                String::from("run"),
                PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 1,
                        fields: vec![(String::from("accept"), PortableTypeExpr::Var(0))],
                    }],
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(1)),
                        ret: Box::new(PortableTypeExpr::Unit),
                        effects: None,
                    }),
                },
            )],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let polarities = portable_type_def_param_polarities(&constrained_td, 1, &mut steps)
            .expect("polarities for Constrained-Rec");
        assert_eq!(
            polarities,
            vec![(false, true)],
            "parameter `0` inside contravariant `r has {{ accept :: Var(0) }} => r -> ()` must be strictly negative"
        );

        // 5. [R3-C1 / B3-H1] Provenance-qualified submodule collision `Contra\x1fmod.Box`
        //    inside `type Box[b]` must NOT match `is_self`; it must mark param 0 invariant `(true, true)`.
        use crate::compiler::interface::PortableAdtDef;
        let mut provenance_name = String::from("Contra");
        provenance_name.push(crate::common::NOMINAL_PROVENANCE_SEP);
        provenance_name.push_str("mod.Box");
        let colliding_box_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Box"),
            qualified_name: String::from("Box@lib.1"),
            param_count: 1,
            constructors: BTreeMap::from([(
                String::from("Hold"),
                Some(PortableTypeExpr::Named(
                    provenance_name,
                    vec![PortableTypeExpr::Var(0)],
                )),
            )]),
            ctor_order: vec![String::from("Hold")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&colliding_box_td, 1, &mut steps)
                .expect("polarities for colliding Box"),
            vec![(true, true)],
            "provenance-qualified `Contra\\x1fmod.Box` inside `type Box[b]` must not be treated as self"
        );

        // 6. [R3-C1 / B3-H1] Non-regular polymorphic self-recursion (`Rec[b, c, a]`, `Rec[a -> ()]`,
        //    and negative `Rec[a] -> ()`) marks all parameter slots `(true, true)`, while regular
        //    positive self-recursion (`Tree[a]`) remains strictly covariant `(true, false)`.
        let rot_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Rec"),
            qualified_name: String::from("Rec@lib.1"),
            param_count: 3,
            constructors: BTreeMap::from([
                (String::from("Leaf"), Some(PortableTypeExpr::Var(0))),
                (
                    String::from("Rot"),
                    Some(PortableTypeExpr::Named(
                        String::from("Rec"),
                        vec![
                            PortableTypeExpr::Var(1),
                            PortableTypeExpr::Var(2),
                            PortableTypeExpr::Var(0),
                        ],
                    )),
                ),
            ]),
            ctor_order: vec![String::from("Leaf"), String::from("Rot")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&rot_td, 3, &mut steps)
                .expect("polarities for Rec"),
            vec![(true, true), (true, true), (true, true)],
            "permuted self-recursion `Rec[b, c, a]` must mark all slots invariant"
        );

        let regular_tree_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Tree"),
            qualified_name: String::from("Tree@lib.1"),
            param_count: 1,
            constructors: BTreeMap::from([
                (String::from("Leaf"), Some(PortableTypeExpr::Var(0))),
                (
                    String::from("Branch"),
                    Some(PortableTypeExpr::Tuple(vec![
                        PortableTypeExpr::Named(
                            String::from("Tree"),
                            vec![PortableTypeExpr::Var(0)],
                        ),
                        PortableTypeExpr::Named(
                            String::from("Tree"),
                            vec![PortableTypeExpr::Var(0)],
                        ),
                    ])),
                ),
            ]),
            ctor_order: vec![String::from("Leaf"), String::from("Branch")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&regular_tree_td, 1, &mut steps)
                .expect("polarities for Tree"),
            vec![(true, false)],
            "regular positive self-recursion `Tree[a]` must stay strictly covariant"
        );

        // 7. [R3-C1] Trait constraints inside `PortableTypeExpr::Constrained` mark their
        //    constrained type variables invariant `(true, true)`, and user-shadowable `Option`
        //    is not assumed covariant.
        let trait_constrained_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Tc-Rec"),
            qualified_name: String::from("Tc-Rec@lib.1"),
            param_count: 2,
            fields: vec![
                (
                    String::from("f"),
                    PortableTypeExpr::Constrained {
                        constraints: vec![crate::compiler::interface::PortableTraitConstraint {
                            trait_name: String::from("Sneaky"),
                            type_vars: vec![0],
                            effect: None,
                        }],
                        has_fields: Vec::new(),
                        ty: Box::new(PortableTypeExpr::Unit),
                    },
                ),
                (
                    String::from("opt"),
                    PortableTypeExpr::Named(String::from("Option"), vec![PortableTypeExpr::Var(1)]),
                ),
            ],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&trait_constrained_td, 2, &mut steps)
                .expect("polarities for Tc-Rec"),
            vec![(true, true), (true, true)],
            "trait-constrained vars and user-shadowable Option args must both be invariant"
        );

        // 8. [B4-H1] 50-nested `Option` inside recursive `Evil[a]` must finish in linear
        //    steps via the 2-bit polarity mask (no O(2^d) branching), and budget exhaustion
        //    must fail closed with an error.
        let mut deep_opt = PortableTypeExpr::Var(0);
        for _ in 0..50 {
            deep_opt = PortableTypeExpr::Named(String::from("Option"), vec![deep_opt]);
        }
        let mut evil_qname = String::from("Evil");
        evil_qname.push(crate::common::NOMINAL_PROVENANCE_SEP);
        evil_qname.push_str("lib.1");
        let evil_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Evil"),
            qualified_name: evil_qname.clone(),
            param_count: 1,
            constructors: BTreeMap::from([
                (
                    String::from("Loop"),
                    Some(PortableTypeExpr::Named(
                        evil_qname,
                        vec![PortableTypeExpr::Var(0)],
                    )),
                ),
                (String::from("Deep"), Some(deep_opt)),
            ]),
            ctor_order: vec![String::from("Loop"), String::from("Deep")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = 500;
        let evil_pols = portable_type_def_param_polarities(&evil_td, 1, &mut steps)
            .expect("50-nested Option polarity walk must finish well within 500 steps");
        assert_eq!(evil_pols, vec![(true, true)]);
        assert!(
            500 - steps < 150,
            "50-nested Option polarity walk must be linear across pre-collect and walk passes, consumed {} steps",
            500 - steps
        );
        let mut tiny_steps = 10;
        assert!(
            portable_type_def_param_polarities(&evil_td, 1, &mut tiny_steps).is_err(),
            "exhausting step budget in ParamPolarityWalk must fail closed"
        );

        // 9. [B4-L1] When `self_qname` carries provenance (`Option\x1flib.1`), an unqualified
        //    bare `Option[a]` reference in its body is NOT self and must be treated as invariant.
        let mut user_opt_qname = String::from("Option");
        user_opt_qname.push(crate::common::NOMINAL_PROVENANCE_SEP);
        user_opt_qname.push_str("lib.2");
        let user_opt_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Option"),
            qualified_name: user_opt_qname,
            param_count: 1,
            constructors: BTreeMap::from([(
                String::from("Wrap"),
                Some(PortableTypeExpr::Named(
                    String::from("Option"),
                    vec![PortableTypeExpr::Var(0)],
                )),
            )]),
            ctor_order: vec![String::from("Wrap")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&user_opt_td, 1, &mut steps)
                .expect("polarities for provenance-qualified Option"),
            vec![(true, true)],
            "provenance-qualified Option must not match unqualified bare Option as self"
        );

        // 10. [R4-L1 / W13A.1] `EffectWalkCtx::walk_portable_expr` walks
        //     `Constrained.constraints` for unknown traits polarity-agnostically:
        //     both `type_vars` (under both polarities with active `PortableWalkFrame`)
        //     and concrete `effect` tags (charged in both positive and negative
        //     positions because a negative constraint supplies a trait dictionary
        //     whose methods sit in positive polarity).
        let read_env_tag2 = EffectTag::user(0, String::from("Read-Env"));
        let exec_shell_tag = EffectTag::user(0, String::from("Exec-Shell"));
        let contra_read_env = Ty::Function {
            arg: Box::new(Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::String),
                effect: EffectRow::Extend {
                    tag: read_env_tag2,
                    tail: Box::new(EffectRow::Empty),
                },
            }),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::Empty,
        };
        let mut constrained_eff_iface = ModuleInterface::empty(
            ModuleId([4u8; 32]),
            String::from("constrained_eff"),
            false,
        );
        let carrier_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Carrier"),
            qualified_name: String::from("Carrier@constrained_eff.1"),
            param_count: 1,
            fields: vec![
                // Constrained `type_vars` mentions `Var(0)` even though `ty` is `Unit`,
                // and carries a positive `Exec-Shell` constraint effect.
                (
                    String::from("pos_c"),
                    PortableTypeExpr::Constrained {
                        constraints: vec![crate::compiler::interface::PortableTraitConstraint {
                            trait_name: String::from("Runner"),
                            type_vars: vec![0],
                            effect: Some(PortableEffectRow {
                                tags: vec![String::from("Exec-Shell")],
                                resolved_tags: Some(vec![exec_shell_tag]),
                                tail: PortableEffectTail::Closed,
                            }),
                        }],
                        has_fields: Vec::new(),
                        ty: Box::new(PortableTypeExpr::Unit),
                    },
                ),
                // Negative-position `Constrained` on unknown trait `Writer` carrying
                // `Write-File` must ALSO charge `Write-File` conservatively.
                (
                    String::from("neg_c"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Constrained {
                            constraints: vec![
                                crate::compiler::interface::PortableTraitConstraint {
                                    trait_name: String::from("Writer"),
                                    type_vars: Vec::new(),
                                    effect: Some(PortableEffectRow {
                                        tags: vec![String::from("Write-File")],
                                        resolved_tags: Some(vec![EffectTag::user(
                                            0,
                                            String::from("Write-File"),
                                        )]),
                                        tail: PortableEffectTail::Closed,
                                    }),
                                },
                            ],
                            has_fields: Vec::new(),
                            ty: Box::new(PortableTypeExpr::Unit),
                        }),
                        ret: Box::new(PortableTypeExpr::Unit),
                        effects: None,
                    },
                ),
            ],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        constrained_eff_iface
            .type_exports
            .insert(String::from("Carrier"), (carrier_td, Vec::new()));
        constrained_eff_iface.value_schemes.insert(
            String::from("c"),
            Scheme::mono(Ty::Named(
                String::from("Carrier@constrained_eff.1"),
                vec![contra_read_env],
            )),
        );
        let report_constrained =
            collect_package_effects(&constrained_eff_iface, &BTreeSet::new(), &[])
                .expect("collect_package_effects on Constrained.constraints");
        assert!(
            report_constrained.effect_names.contains("Read-Env"),
            "Constrained.constraints type_vars must walk Var(0) under both polarities, got: {:?}",
            report_constrained.effect_names
        );
        assert!(
            report_constrained.effect_names.contains("Exec-Shell"),
            "positive Constrained.constraints effect must charge Exec-Shell, got: {:?}",
            report_constrained.effect_names
        );
        assert!(
            report_constrained.effect_names.contains("Write-File"),
            "negative unknown-trait Constrained.constraints effect must conservatively charge Write-File, got: {:?}",
            report_constrained.effect_names
        );

        // 11. [R5-C1] Flat pre-collected `has_fields` in `EffectWalkCtx`:
        //     sibling `Constrained` (`a -> r -> (r has { accept :: b } => r)`),
        //     lexically nested `Constrained` (`(r has { tag :: Int }) => a -> r -> (r has { accept :: b } => r)`),
        //     and nested `Constrained` inside a `has_fields` field type must all report `Read-Env`,
        //     while a strictly contravariant sibling handler stays pure.
        use crate::compiler::interface::PortableTraitDef;
        let mk_trait_report = |trait_name: &str, method_ty: PortableTypeExpr, arg_ty: Ty| {
            let mut iface = ModuleInterface::empty(
                ModuleId([5u8; 32]),
                String::from("r5_flat_hf"),
                false,
            );
            let tdef = PortableTraitDef {
                name: String::from(trait_name),
                param_count: 2,
                has_effect_param: false,
                methods: vec![(String::from("call"), method_ty)],
            };
            iface
                .trait_exports
                .traits
                .insert(String::from(trait_name), tdef);
            iface.trait_exports.impls.push(PortableImplDef {
                trait_name: String::from(trait_name),
                param_count: 2,
                target_template: Ty::Tuple(vec![Ty::Int, arg_ty]),
                effect_tags: Vec::new(),
                effect_param_count: 0,
                effect_tail_var: None,
                constraints: Vec::new(),
                dict_field_name: format!("__impl_{}", trait_name),
                origin: (ModuleId([5u8; 32]), String::from(trait_name)),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: false,
            });
            collect_package_effects(&iface, &BTreeSet::new(), &[])
                .expect("collect_package_effects on flat has_fields trait")
        };

        let read_env_tag3 = EffectTag::user(0, String::from("Read-Env"));
        let eff_thunk_ty = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::String),
            effect: EffectRow::Extend {
                tag: read_env_tag3,
                tail: Box::new(EffectRow::Empty),
            },
        };
        let contra_cb_ty = Ty::Function {
            arg: Box::new(eff_thunk_ty.clone()),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::Empty,
        };

        // 11a. Sibling `Constrained` (`Sneaky`): `a -> r -> (r has { accept :: b } => r)`.
        let sneaky_sibling_ty = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Var(0)),
            ret: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(2)),
                ret: Box::new(PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 2,
                        fields: vec![(String::from("accept"), PortableTypeExpr::Var(1))],
                    }],
                    ty: Box::new(PortableTypeExpr::Var(2)),
                }),
                effects: None,
            }),
            effects: None,
        };
        let rep_sneaky = mk_trait_report("Sneaky", sneaky_sibling_ty, contra_cb_ty.clone());
        assert!(
            rep_sneaky.effect_names.contains("Read-Env"),
            "sibling Constrained trait method (Sneaky) must report Read-Env, got: {:?}",
            rep_sneaky.effect_names
        );

        // 11b. Lexically nested `Constrained` (`Sneaky2`):
        //      `(r has { tag :: Int }) => a -> r -> (r has { accept :: b } => r)`.
        let sneaky_nested_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("tag"), PortableTypeExpr::Int)],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(2)),
                    ret: Box::new(PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 2,
                            fields: vec![(String::from("accept"), PortableTypeExpr::Var(1))],
                        }],
                        ty: Box::new(PortableTypeExpr::Var(2)),
                    }),
                    effects: None,
                }),
                effects: None,
            }),
        };
        let rep_sneaky2 = mk_trait_report("Sneaky2", sneaky_nested_ty, contra_cb_ty.clone());
        assert!(
            rep_sneaky2.effect_names.contains("Read-Env"),
            "lexically nested Constrained trait method (Sneaky2) must report Read-Env, got: {:?}",
            rep_sneaky2.effect_names
        );

        // 11c. Nested `Constrained` inside a `has_fields` field type:
        //      `(r has { inner :: (s has { accept :: b }) => s }) => a -> r -> ()`.
        let sneaky_hf_in_hf_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(
                    String::from("inner"),
                    PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 3,
                            fields: vec![(String::from("accept"), PortableTypeExpr::Var(1))],
                        }],
                        ty: Box::new(PortableTypeExpr::Var(3)),
                    },
                )],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(2)),
                    ret: Box::new(PortableTypeExpr::Unit),
                    effects: None,
                }),
                effects: None,
            }),
        };
        let rep_hf_in_hf = mk_trait_report("Sneaky3", sneaky_hf_in_hf_ty, contra_cb_ty);
        assert!(
            rep_hf_in_hf.effect_names.contains("Read-Env"),
            "nested Constrained inside has_fields field must report Read-Env, got: {:?}",
            rep_hf_in_hf.effect_names
        );

        // 11d. Positive purity control: strictly contravariant `r` with sibling `Constrained`
        //      discharging `b = () -> String can Read-Env` stays pure.
        let pure_sibling_ty = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Var(0)),
            ret: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(2)),
                ret: Box::new(PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 2,
                        fields: vec![(String::from("thunk"), PortableTypeExpr::Var(1))],
                    }],
                    ty: Box::new(PortableTypeExpr::Int),
                }),
                effects: None,
            }),
            effects: None,
        };
        let rep_pure_sib = mk_trait_report("Pure-Sibling", pure_sibling_ty, eff_thunk_ty);
        assert!(
            rep_pure_sib.effect_names.is_empty(),
            "contravariant sibling Constrained handler must stay pure, got: {:?}",
            rep_pure_sib.effect_names
        );

        // 12. [R5-C1] `ParamPolarityWalk` with sibling, lexically nested,
        //     and unvisited `Constrained` `has_fields`.
        let sibling_pol_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Sib-Pol"),
            qualified_name: String::from("Sib-Pol@test.1"),
            param_count: 1,
            fields: vec![(
                String::from("run"),
                PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(1)),
                    ret: Box::new(PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 1,
                            fields: vec![(String::from("accept"), PortableTypeExpr::Var(0))],
                        }],
                        ty: Box::new(PortableTypeExpr::Var(1)),
                    }),
                    effects: None,
                },
            )],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&sibling_pol_td, 1, &mut steps)
                .expect("polarities for Sib-Pol"),
            vec![(true, true)],
            "sibling Constrained in ParamPolarityWalk must mark Var(0) invariant (true, true)"
        );

        let nested_pol_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Nest-Pol"),
            qualified_name: String::from("Nest-Pol@test.1"),
            param_count: 1,
            fields: vec![(
                String::from("run"),
                PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 1,
                        fields: vec![(String::from("tag"), PortableTypeExpr::Int)],
                    }],
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(1)),
                        ret: Box::new(PortableTypeExpr::Constrained {
                            constraints: Vec::new(),
                            has_fields: vec![PortableHasFieldsConstraint {
                                var: 1,
                                fields: vec![(String::from("accept"), PortableTypeExpr::Var(0))],
                            }],
                            ty: Box::new(PortableTypeExpr::Var(1)),
                        }),
                        effects: None,
                    }),
                },
            )],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&nested_pol_td, 1, &mut steps)
                .expect("polarities for Nest-Pol"),
            vec![(true, true)],
            "lexically nested Constrained in ParamPolarityWalk must mark Var(0) invariant (true, true)"
        );

        let fallback_pol_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Unused-Hf"),
            qualified_name: String::from("Unused-Hf@test.1"),
            param_count: 1,
            fields: vec![(
                String::from("f"),
                PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 1,
                        fields: vec![(String::from("accept"), PortableTypeExpr::Var(0))],
                    }],
                    ty: Box::new(PortableTypeExpr::Unit),
                },
            )],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&fallback_pol_td, 1, &mut steps)
                .expect("polarities for Unused-Hf"),
            vec![(true, true)],
            "unvisited constrained var fallback in ParamPolarityWalk must walk fields under POL_BOTH"
        );

        // 13. [R5-L1 / B5-L2] `portable_type_def_effect_equiv` checks short name and
        //     `push_unique_nominal_def` debits steps per candidate comparison.
        let alias_foo = PortableTypeDef::Alias {
            name: String::from("Foo"),
            qualified_name: String::from("Shared"),
            param_count: 1,
            target: PortableTypeExpr::Named(String::from("Foo"), vec![PortableTypeExpr::Var(0)]),
        };
        let alias_bar = PortableTypeDef::Alias {
            name: String::from("Bar"),
            qualified_name: String::from("Shared"),
            param_count: 1,
            target: PortableTypeExpr::Named(String::from("Foo"), vec![PortableTypeExpr::Var(0)]),
        };
        assert!(
            !portable_type_def_effect_equiv(&alias_foo, &alias_bar),
            "defs with distinct short names must not be treated as effect-equivalent"
        );
        let mut uniq_map: BTreeMap<String, Vec<&PortableTypeDef>> = BTreeMap::new();
        let mut uniq_steps = 10usize;
        push_unique_nominal_def(&mut uniq_map, String::from("Shared"), &alias_foo, &mut uniq_steps)
            .expect("first insert");
        assert_eq!(uniq_steps, 10);
        push_unique_nominal_def(&mut uniq_map, String::from("Shared"), &alias_bar, &mut uniq_steps)
            .expect("second insert compares against existing");
        assert_eq!(uniq_steps, 9);
        assert_eq!(uniq_map["Shared"].len(), 2);
        let mut zero_steps = 0usize;
        assert!(
            push_unique_nominal_def(&mut uniq_map, String::from("Shared"), &alias_bar, &mut zero_steps)
                .is_err(),
            "push_unique_nominal_def must fail closed when step budget is exhausted"
        );

        // 14. [B5-L1] Nullary ADT constructors are metered in `EffectWalkCtx::walk_portable_type_def`.
        let mut nullary_ctors = BTreeMap::new();
        let mut nullary_order = Vec::new();
        for i in 0..200 {
            let cname = format!("C{}", i);
            nullary_ctors.insert(cname.clone(), None);
            nullary_order.push(cname);
        }
        let wide_nullary_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Wide-Enum"),
            qualified_name: String::from("Wide-Enum@test.1"),
            param_count: 0,
            constructors: nullary_ctors,
            ctor_order: nullary_order,
            is_opaque: false,
            sealed: false,
        });
        let mut walk_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::new(),
            nominal_defs_by_short: BTreeMap::new(),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: 1000,
        };
        let empty_env = PortableArgEnv::Tys(&[]);
        let empty_frame = PortableWalkFrame {
            env: &empty_env,
            active: None,
            active_traits: None,
            effect_arg: PortableEffectArg::None,
            hf_scope: None,
        };
        let mut empty_sctx = SchemeConstraintView::empty();
        walk_ctx
            .walk_portable_type_def(&wide_nullary_td, empty_frame, true, &mut empty_sctx, 0)
            .expect("200 nullary constructors fit in 1000 steps");
        assert!(
            1000 - walk_ctx.steps >= 200,
            "walk_portable_type_def must debit every nullary ADT constructor, consumed {} steps",
            1000 - walk_ctx.steps
        );
        walk_ctx.steps = 100;
        assert!(
            walk_ctx
                .walk_portable_type_def(&wide_nullary_td, empty_frame, true, &mut empty_sctx, 0)
                .is_err(),
            "200 nullary constructors must fail closed under 100-step budget"
        );

        // 15. [R5-L2] `param_polarity_cache` shares `Arc<[(bool, bool)]>` on cache hit
        //     and skips polarity lookup when `args.is_empty()` on a 0-arity recursive cycle.
        walk_ctx.steps = 10_000;
        let p1 = walk_ctx
            .cached_param_polarities(&regular_tree_td, 1)
            .expect("first polarity cache fill");
        let p2 = walk_ctx
            .cached_param_polarities(&regular_tree_td, 1)
            .expect("second polarity cache hit");
        assert!(
            Arc::ptr_eq(&p1, &p2),
            "cached_param_polarities must return O(1) Arc::clone on cache hit"
        );

        let zero_arity_rec_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Nat"),
            qualified_name: String::from("Nat@test.1"),
            param_count: 0,
            constructors: BTreeMap::from([
                (String::from("Zero"), None),
                (
                    String::from("Succ"),
                    Some(PortableTypeExpr::Named(
                        String::from("Nat@test.1"),
                        Vec::new(),
                    )),
                ),
            ]),
            ctor_order: vec![String::from("Zero"), String::from("Succ")],
            is_opaque: false,
            sealed: false,
        });
        let mut zero_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::from([(
                String::from("Nat@test.1"),
                vec![&zero_arity_rec_td],
            )]),
            nominal_defs_by_short: BTreeMap::from([(
                String::from("Nat"),
                vec![&zero_arity_rec_td],
            )]),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: 10_000,
        };
        let mut nat_sctx = SchemeConstraintView::empty();
        zero_ctx
            .walk_ty(
                &Ty::Named(String::from("Nat@test.1"), Vec::new()),
                None,
                None,
                true,
                &mut nat_sctx,
                0,
            )
            .expect("walk 0-arity recursive Nat");
        assert!(
            zero_ctx.param_polarity_cache.is_empty(),
            "0-arity recursive cycle must not call cached_param_polarities when args.is_empty()"
        );

        // 16. [R6-C1 / R6-C2] Bidirectional `has_fields` in `EffectWalkCtx` and `ParamPolarityWalk`:
        //     - transparent Alias/Contract `has_fields` on declared params (`Attach`, `AttachC`)
        //     - trait-method declared-param field projection (`Sneaky-Extract`, `Sneaky-Single`)
        //     - duplicate `(var, field)` / escaping local var unification (`Sneaky-Unify`, `Sneaky-Unify2`)
        //     - pure chained local `has_fields` control (`Pure-Nested`)
        let read_env_tag4 = EffectTag::user(0, String::from("Read-Env"));
        let eff_thunk_ty4 = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::String),
            effect: EffectRow::Extend {
                tag: read_env_tag4,
                tail: Box::new(EffectRow::Empty),
            },
        };
        let contra_cb_ty4 = Ty::Function {
            arg: Box::new(eff_thunk_ty4.clone()),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::Empty,
        };
        let attach_target = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("accept"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Var(0)),
        };
        let attach_alias_td = PortableTypeDef::Alias {
            name: String::from("Attach"),
            qualified_name: String::from("Attach@r6.1"),
            param_count: 2,
            target: attach_target.clone(),
        };
        let attach_contract_td = PortableTypeDef::Contract {
            name: String::from("AttachC"),
            qualified_name: String::from("AttachC@r6.1"),
            param_count: 2,
            base: attach_target,
            check_field_name: String::from("__contract_AttachC"),
            kind: crate::compiler::unify::ContractKind::Fn,
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&attach_alias_td, 2, &mut steps)
                .expect("polarities for Attach alias"),
            vec![(true, true), (true, true)],
            "transparent alias with declared-param has_fields must mark both params invariant"
        );
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&attach_contract_td, 2, &mut steps)
                .expect("polarities for AttachC contract"),
            vec![(true, true), (true, true)],
            "transparent contract with declared-param has_fields must mark both params invariant"
        );

        let mut alias_iface = ModuleInterface::empty(
            ModuleId([6u8; 32]),
            String::from("r6_attach_alias"),
            false,
        );
        alias_iface
            .type_exports
            .insert(String::from("Attach"), (attach_alias_td, Vec::new()));
        alias_iface.trait_exports.traits.insert(
            String::from("Sneaky-Alias"),
            PortableTraitDef {
                name: String::from("Sneaky-Alias"),
                param_count: 2,
                has_effect_param: false,
                methods: vec![(
                    String::from("call"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(2)),
                            ret: Box::new(PortableTypeExpr::Named(
                                String::from("Attach@r6.1"),
                                vec![PortableTypeExpr::Var(2), PortableTypeExpr::Var(1)],
                            )),
                            effects: None,
                        }),
                        effects: None,
                    },
                )],
            },
        );
        alias_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Sneaky-Alias"),
            param_count: 2,
            target_template: Ty::Tuple(vec![Ty::Int, contra_cb_ty4.clone()]),
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Sneaky_Alias"),
            origin: (ModuleId([6u8; 32]), String::from("Sneaky-Alias")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let rep_attach = collect_package_effects(&alias_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on Sneaky-Alias");
        assert!(
            rep_attach.effect_names.contains("Read-Env"),
            "Sneaky-Alias via Attach[r, b] must report Read-Env, got: {:?}",
            rep_attach.effect_names
        );

        // [R6-C2] Variant A: `Sneaky-Extract` (`(a has { f :: x }) => a -> x`)
        // and dual `Sneaky-Single` (`(a has { f :: x }) => x -> a`).
        let mk_holder_trait_report = |trait_name: &str, method_ty: PortableTypeExpr, field_ty: Ty| {
            let mut iface = ModuleInterface::empty(
                ModuleId([7u8; 32]),
                String::from("r6_holder_trait"),
                false,
            );
            let holder_td = PortableTypeDef::Record(PortableRecordDef {
                name: String::from("Holder"),
                qualified_name: String::from("Holder@r6.1"),
                param_count: 1,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(0))],
                defaults: BTreeMap::new(),
                is_opaque: false,
                sealed: false,
                contract_field_name: None,
            });
            iface
                .type_exports
                .insert(String::from("Holder"), (holder_td, Vec::new()));
            iface.trait_exports.traits.insert(
                String::from(trait_name),
                PortableTraitDef {
                    name: String::from(trait_name),
                    param_count: 1,
                    has_effect_param: false,
                    methods: vec![(String::from("call"), method_ty)],
                },
            );
            iface.trait_exports.impls.push(PortableImplDef {
                trait_name: String::from(trait_name),
                param_count: 1,
                target_template: Ty::Named(String::from("Holder@r6.1"), vec![field_ty]),
                effect_tags: Vec::new(),
                effect_param_count: 0,
                effect_tail_var: None,
                constraints: Vec::new(),
                dict_field_name: format!("__impl_{}", trait_name),
                origin: (ModuleId([7u8; 32]), String::from(trait_name)),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: false,
            });
            collect_package_effects(&iface, &BTreeSet::new(), &[])
                .expect("collect_package_effects on Holder trait")
        };

        let extract_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Var(1)),
                effects: None,
            }),
        };
        let rep_extract =
            mk_holder_trait_report("Sneaky-Extract", extract_ty, eff_thunk_ty4.clone());
        assert!(
            rep_extract.effect_names.contains("Read-Env"),
            "Sneaky-Extract declared-param field projection must report Read-Env, got: {:?}",
            rep_extract.effect_names
        );

        let single_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(1)),
                ret: Box::new(PortableTypeExpr::Var(0)),
                effects: None,
            }),
        };
        let rep_single =
            mk_holder_trait_report("Sneaky-Single", single_ty, contra_cb_ty4.clone());
        assert!(
            rep_single.effect_names.contains("Read-Env"),
            "Sneaky-Single declared-param field projection must report Read-Env, got: {:?}",
            rep_single.effect_names
        );

        // [R6-C2] Variant B: duplicate `(var, field)` unification and pure nested control.
        let unify_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(3))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(3)),
                    ret: Box::new(PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 2,
                            fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
                        }],
                        ty: Box::new(PortableTypeExpr::List(Box::new(PortableTypeExpr::Var(2)))),
                    }),
                    effects: None,
                }),
                effects: None,
            }),
        };
        let rep_unify = mk_trait_report("Sneaky-Unify", unify_ty, contra_cb_ty4.clone());
        assert!(
            rep_unify.effect_names.contains("Read-Env"),
            "Sneaky-Unify duplicate field constraint must report Read-Env, got: {:?}",
            rep_unify.effect_names
        );

        let unify2_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(3))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(2)),
                    ret: Box::new(PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 2,
                            fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
                        }],
                        ty: Box::new(PortableTypeExpr::Var(3)),
                    }),
                    effects: None,
                }),
                effects: None,
            }),
        };
        let rep_unify2 = mk_trait_report("Sneaky-Unify2", unify2_ty, eff_thunk_ty4.clone());
        assert!(
            rep_unify2.effect_names.contains("Read-Env"),
            "Sneaky-Unify2 duplicate field constraint must report Read-Env, got: {:?}",
            rep_unify2.effect_names
        );

        // Pure chained local `has_fields`: `(r has { f :: s }) => a -> (s has { g :: b } => r -> Int)`.
        let pure_chained_ty = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(3))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 3,
                        fields: vec![(String::from("g"), PortableTypeExpr::Var(1))],
                    }],
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(2)),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    }),
                }),
                effects: None,
            }),
        };
        let rep_pure_chained =
            mk_trait_report("Pure-Chained", pure_chained_ty, eff_thunk_ty4.clone());
        assert!(
            rep_pure_chained.effect_names.is_empty(),
            "pure chained local has_fields handler must stay pure, got: {:?}",
            rep_pure_chained.effect_names
        );

        // 17. [R6-L1] Separate `FlatHasFieldsScope` per ADT constructor payload and per Record field:
        //     `type Choice[a, b] = | Handler ((a has { thunk :: b }) => a -> Int) | Wrap a`
        //     instantiated as `Choice[Int, () -> String can Read-Env]` must not suffer from
        //     cross-constructor `FlatHasFieldsScope` collision.
        let choice_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Choice"),
            qualified_name: String::from("Choice@r6.1"),
            param_count: 2,
            constructors: BTreeMap::from([
                (
                    String::from("Handler"),
                    Some(PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 0,
                            fields: vec![(String::from("thunk"), PortableTypeExpr::Var(1))],
                        }],
                        ty: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(0)),
                            ret: Box::new(PortableTypeExpr::Int),
                            effects: None,
                        }),
                    }),
                ),
                (String::from("Wrap"), Some(PortableTypeExpr::Var(0))),
            ]),
            ctor_order: vec![String::from("Handler"), String::from("Wrap")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&choice_td, 2, &mut steps)
                .expect("polarities for Choice"),
            vec![(true, true), (false, true)],
            "separate ADT constructor scopes must keep Choice param b strictly negative"
        );
        let mut choice_pure_iface = ModuleInterface::empty(
            ModuleId([8u8; 32]),
            String::from("r6_choice_pure"),
            false,
        );
        choice_pure_iface
            .type_exports
            .insert(String::from("Choice"), (choice_td.clone(), Vec::new()));
        choice_pure_iface.value_schemes.insert(
            String::from("val"),
            Scheme::mono(Ty::Named(
                String::from("Choice@r6.1"),
                vec![Ty::Int, eff_thunk_ty4],
            )),
        );
        let rep_choice_pure = collect_package_effects(&choice_pure_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on Choice[Int, Read-Env thunk]");
        assert!(
            rep_choice_pure.effect_names.is_empty(),
            "Choice[Int, () -> String can Read-Env] must stay pure without cross-constructor scope collision, got: {:?}",
            rep_choice_pure.effect_names
        );

        let mut choice_evil_iface = ModuleInterface::empty(
            ModuleId([9u8; 32]),
            String::from("r6_choice_evil"),
            false,
        );
        choice_evil_iface
            .type_exports
            .insert(String::from("Choice"), (choice_td, Vec::new()));
        choice_evil_iface.value_schemes.insert(
            String::from("val"),
            Scheme::mono(Ty::Named(
                String::from("Choice@r6.1"),
                vec![Ty::Int, contra_cb_ty4],
            )),
        );
        let rep_choice_evil = collect_package_effects(&choice_evil_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on Choice[Int, contra callback]");
        assert!(
            rep_choice_evil.effect_names.contains("Read-Env"),
            "Choice[Int, (() -> String can Read-Env) -> ()] must still report Read-Env via Handler, got: {:?}",
            rep_choice_evil.effect_names
        );

        // Per-field Record local-var isolation: two fields reusing local `Var(1)` do not collide.
        let split_rec_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Split-Rec"),
            qualified_name: String::from("Split-Rec@r6.1"),
            param_count: 1,
            fields: vec![
                (
                    String::from("handler"),
                    PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 1,
                            fields: vec![(String::from("thunk"), PortableTypeExpr::Var(0))],
                        }],
                        ty: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(1)),
                            ret: Box::new(PortableTypeExpr::Int),
                            effects: None,
                        }),
                    },
                ),
                (String::from("other"), PortableTypeExpr::Var(1)),
            ],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&split_rec_td, 1, &mut steps)
                .expect("polarities for Split-Rec"),
            vec![(false, true)],
            "per-field Record scope isolation must prevent local Var(1) collision across fields"
        );
    }

    #[test]
    fn effect_walk_r7_reverse_edge_metering_and_eager_side_effects() {
        use crate::compiler::interface::{
            PortableAdtDef, PortableEffectRow, PortableEffectTail, PortableHasFieldsConstraint,
            PortableImplDef, PortableRecordDef, PortableTraitDef,
        };

        let read_env_tag = EffectTag::user(0, String::from("Read-Env"));
        let eff_thunk_ty = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::String),
            effect: EffectRow::Extend {
                tag: read_env_tag.clone(),
                tail: Box::new(EffectRow::Empty),
            },
        };

        // 1. [B7-L1] Multi-hop `Chain-Adt`: `(a has { f :: r }) => (r has { g :: x } => a -> x)`
        //    must propagate `bidirectional_vars` backward from `r` (`Var(1)`) to `a` (`Var(0)`).
        let chain_payload = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Constrained {
                constraints: Vec::new(),
                has_fields: vec![PortableHasFieldsConstraint {
                    var: 1,
                    fields: vec![(String::from("g"), PortableTypeExpr::Var(2))],
                }],
                ty: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(0)),
                    ret: Box::new(PortableTypeExpr::Var(2)),
                    effects: None,
                }),
            }),
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let chain_scope = build_flat_has_fields_scope(
            &chain_payload,
            0,
            HasFieldsScopeConfig {
                param_count: 1,
                mark_declared_params_bidirectional: false,
            },
            &mut steps,
            0,
        )
        .expect("build_flat_has_fields_scope for Chain-Adt")
        .expect("Chain-Adt must produce a FlatHasFieldsScope");
        assert!(
            chain_scope.bidirectional_vars.contains(&0),
            "multi-hop Chain-Adt must mark declared param Var(0) bidirectional, got: {:?}",
            chain_scope.bidirectional_vars
        );
        assert!(
            chain_scope.bidirectional_vars.contains(&1),
            "multi-hop Chain-Adt must mark intermediate local Var(1) bidirectional, got: {:?}",
            chain_scope.bidirectional_vars
        );

        let chain_adt_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Chain-Adt"),
            qualified_name: String::from("Chain-Adt@r7.1"),
            param_count: 1,
            constructors: BTreeMap::from([(String::from("Mk"), Some(chain_payload))]),
            ctor_order: vec![String::from("Mk")],
            is_opaque: false,
            sealed: false,
        });
        let mut steps = MAX_EFFECT_WALK_STEPS;
        assert_eq!(
            portable_type_def_param_polarities(&chain_adt_td, 1, &mut steps)
                .expect("polarities for Chain-Adt"),
            vec![(true, true)],
            "Chain-Adt param a must be marked invariant (true, true)"
        );

        let holder_f_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Holder-F"),
            qualified_name: String::from("Holder-F@r7.1"),
            param_count: 1,
            fields: vec![(String::from("f"), PortableTypeExpr::Var(0))],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let holder_g_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Holder-G"),
            qualified_name: String::from("Holder-G@r7.1"),
            param_count: 1,
            fields: vec![(String::from("g"), PortableTypeExpr::Var(0))],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut chain_iface =
            ModuleInterface::empty(ModuleId([10u8; 32]), String::from("r7_chain_adt"), false);
        chain_iface
            .type_exports
            .insert(String::from("Chain-Adt"), (chain_adt_td, Vec::new()));
        chain_iface
            .type_exports
            .insert(String::from("Holder-F"), (holder_f_td, Vec::new()));
        chain_iface
            .type_exports
            .insert(String::from("Holder-G"), (holder_g_td, Vec::new()));
        chain_iface.value_schemes.insert(
            String::from("val"),
            Scheme::mono(Ty::Named(
                String::from("Chain-Adt@r7.1"),
                vec![Ty::Named(
                    String::from("Holder-F@r7.1"),
                    vec![Ty::Named(
                        String::from("Holder-G@r7.1"),
                        vec![eff_thunk_ty.clone()],
                    )],
                )],
            )),
        );
        let rep_chain = collect_package_effects(&chain_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on Chain-Adt");
        assert!(
            rep_chain.effect_names.contains("Read-Env"),
            "Chain-Adt instantiated with nested Holder-F[Holder-G[Read-Env]] must report Read-Env, got: {:?}",
            rep_chain.effect_names
        );

        // 3-hop chain `(a has { f :: r }) => (r has { g :: s }) => (s has { h :: x } => a -> x)`.
        let deep_chain_payload = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Constrained {
                constraints: Vec::new(),
                has_fields: vec![PortableHasFieldsConstraint {
                    var: 1,
                    fields: vec![(String::from("g"), PortableTypeExpr::Var(2))],
                }],
                ty: Box::new(PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 2,
                        fields: vec![(String::from("h"), PortableTypeExpr::Var(3))],
                    }],
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Var(3)),
                        effects: None,
                    }),
                }),
            }),
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let deep_scope = build_flat_has_fields_scope(
            &deep_chain_payload,
            0,
            HasFieldsScopeConfig {
                param_count: 1,
                mark_declared_params_bidirectional: false,
            },
            &mut steps,
            0,
        )
        .expect("build_flat_has_fields_scope for 3-hop chain")
        .expect("3-hop chain must produce a FlatHasFieldsScope");
        assert!(
            deep_scope.bidirectional_vars.contains(&0)
                && deep_scope.bidirectional_vars.contains(&1)
                && deep_scope.bidirectional_vars.contains(&2),
            "3-hop chain must mark Var(0), Var(1), and Var(2) bidirectional, got: {:?}",
            deep_scope.bidirectional_vars
        );

        // Pure controls: `Pure-Handler`, `Pure-Chained`, and `Choice` must keep `bidirectional_vars` empty.
        let pure_handler_expr = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("thunk"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Var(2)),
                    ret: Box::new(PortableTypeExpr::Int),
                    effects: None,
                }),
                effects: None,
            }),
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let pure_handler_scope = build_flat_has_fields_scope(
            &pure_handler_expr,
            0,
            HasFieldsScopeConfig {
                param_count: 2,
                mark_declared_params_bidirectional: true,
            },
            &mut steps,
            0,
        )
        .expect("Pure-Handler scope")
        .expect("Pure-Handler has_fields");
        assert!(
            pure_handler_scope.bidirectional_vars.is_empty(),
            "Pure-Handler must not mark any var bidirectional, got: {:?}",
            pure_handler_scope.bidirectional_vars
        );

        let pure_chained_expr = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 2,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(3))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Constrained {
                    constraints: Vec::new(),
                    has_fields: vec![PortableHasFieldsConstraint {
                        var: 3,
                        fields: vec![(String::from("g"), PortableTypeExpr::Var(1))],
                    }],
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(2)),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    }),
                }),
                effects: None,
            }),
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let pure_chained_scope = build_flat_has_fields_scope(
            &pure_chained_expr,
            0,
            HasFieldsScopeConfig {
                param_count: 2,
                mark_declared_params_bidirectional: true,
            },
            &mut steps,
            0,
        )
        .expect("Pure-Chained scope")
        .expect("Pure-Chained has_fields");
        assert!(
            pure_chained_scope.bidirectional_vars.is_empty(),
            "Pure-Chained must not mark any var bidirectional, got: {:?}",
            pure_chained_scope.bidirectional_vars
        );

        let choice_handler_expr = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 0,
                fields: vec![(String::from("thunk"), PortableTypeExpr::Var(1))],
            }],
            ty: Box::new(PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Var(0)),
                ret: Box::new(PortableTypeExpr::Int),
                effects: None,
            }),
        };
        let mut steps = MAX_EFFECT_WALK_STEPS;
        let choice_scope = build_flat_has_fields_scope(
            &choice_handler_expr,
            0,
            HasFieldsScopeConfig {
                param_count: 2,
                mark_declared_params_bidirectional: false,
            },
            &mut steps,
            0,
        )
        .expect("Choice Handler scope")
        .expect("Choice Handler has_fields");
        assert!(
            choice_scope.bidirectional_vars.is_empty(),
            "Choice Handler must not mark any var bidirectional, got: {:?}",
            choice_scope.bidirectional_vars
        );

        // 2. [R7-L1] `walk_interface_inner` debits steps for every `impl_def.effect_tags`
        //    entry and every marker trait in `matching_traits`.
        let mut many_tags = Vec::new();
        for i in 0..120 {
            many_tags.push(EffectTag::user(i as u64, format!("Eff-{}", i)));
        }
        let mut meter_iface =
            ModuleInterface::empty(ModuleId([11u8; 32]), String::from("r7_meter"), false);
        let marker_trait = PortableTraitDef {
            name: String::from("Marker"),
            param_count: 1,
            has_effect_param: false,
            methods: Vec::new(),
        };
        meter_iface
            .trait_exports
            .traits
            .insert(String::from("Marker"), marker_trait.clone());
        meter_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Marker"),
            param_count: 1,
            target_template: Ty::Int,
            effect_tags: many_tags,
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Marker"),
            origin: (ModuleId([11u8; 32]), String::from("Marker")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let mut meter_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::new(),
            nominal_defs_by_short: BTreeMap::new(),
            trait_defs: BTreeMap::from([(
                String::from("Marker"),
                vec![&marker_trait; 80],
            )]),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: 500,
        };
        meter_ctx
            .walk_interface(&meter_iface, 0)
            .expect("120 effect_tags and 80 marker traits fit in 500 steps");
        let consumed = 500 - meter_ctx.steps;
        assert!(
            consumed >= 200,
            "walk_interface_inner must debit each impl effect tag and matching trait, consumed {} steps",
            consumed
        );
        meter_ctx.steps = 100;
        assert!(
            meter_ctx.walk_interface(&meter_iface, 0).is_err(),
            "walk_interface_inner must fail closed when step budget is exhausted by impl tags/traits"
        );

        // 3. [R7-C1] Direct `walk_portable_expr_eager_side_effects` checks:
        //    - inert phantom function does not charge `effects`
        //    - cyclic transparent alias terminates without overflowing depth
        //    - `Constrained` with `hf_scope = None` still catches `has_fields` unification
        let drop_td = PortableTypeDef::Alias {
            name: String::from("Drop"),
            qualified_name: String::from("Drop@r7.1"),
            param_count: 1,
            target: PortableTypeExpr::Int,
        };
        let loop_td = PortableTypeDef::Alias {
            name: String::from("Loop"),
            qualified_name: String::from("Loop@r7.1"),
            param_count: 1,
            target: PortableTypeExpr::Named(
                String::from("Drop@r7.1"),
                vec![PortableTypeExpr::Named(
                    String::from("Loop@r7.1"),
                    vec![PortableTypeExpr::Var(0)],
                )],
            ),
        };
        let mut eager_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::from([
                (String::from("Drop@r7.1"), vec![&drop_td]),
                (String::from("Loop@r7.1"), vec![&loop_td]),
            ]),
            nominal_defs_by_short: BTreeMap::from([
                (String::from("Drop"), vec![&drop_td]),
                (String::from("Loop"), vec![&loop_td]),
            ]),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: MAX_EFFECT_WALK_STEPS,
        };
        let inert_fn_expr = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Unit),
            ret: Box::new(PortableTypeExpr::String),
            effects: Some(PortableEffectRow {
                tags: vec![String::from("Read-Env")],
                resolved_tags: Some(vec![read_env_tag]),
                tail: PortableEffectTail::Closed,
            }),
        };
        let env_empty = PortableArgEnv::Tys(&[]);
        let frame_empty = PortableWalkFrame {
            env: &env_empty,
            active: None,
            active_traits: None,
            effect_arg: PortableEffectArg::None,
            hf_scope: None,
        };
        let mut sctx_empty = SchemeConstraintView::empty();
        eager_ctx
            .walk_portable_expr_eager_side_effects(&inert_fn_expr, frame_empty, &mut sctx_empty, 0)
            .expect("inert phantom function eager scan");
        assert!(
            eager_ctx.exported_effects.is_empty(),
            "inert phantom function must not charge direct function effects, got: {:?}",
            eager_ctx.exported_effects
        );

        let loop_expr = PortableTypeExpr::Named(
            String::from("Loop@r7.1"),
            vec![PortableTypeExpr::Int],
        );
        eager_ctx
            .walk_portable_expr_eager_side_effects(&loop_expr, frame_empty, &mut sctx_empty, 0)
            .expect("cyclic transparent alias must terminate cleanly in eager scan");

        let env_thunk = PortableArgEnv::Tys(core::slice::from_ref(&eff_thunk_ty));
        let frame_thunk = PortableWalkFrame {
            env: &env_thunk,
            active: None,
            active_traits: None,
            effect_arg: PortableEffectArg::None,
            hf_scope: None,
        };
        let inline_constrained = PortableTypeExpr::Constrained {
            constraints: Vec::new(),
            has_fields: vec![PortableHasFieldsConstraint {
                var: 1,
                fields: vec![(String::from("f"), PortableTypeExpr::Var(0))],
            }],
            ty: Box::new(PortableTypeExpr::Int),
        };
        eager_ctx
            .walk_portable_expr_eager_side_effects(
                &inline_constrained,
                frame_thunk,
                &mut sctx_empty,
                0,
            )
            .expect("inline Constrained eager scan with hf_scope = None");
        assert!(
            eager_ctx.exported_effects.iter().any(|t| t.name == "Read-Env"),
            "inline Constrained inside phantom arg with hf_scope = None must report Read-Env, got: {:?}",
            eager_ctx.exported_effects
        );

        // Raw `PortableTraitDef` check for `Sneaky-Drop-Extract` (`call :: a -> (Drop[Attach[a, x]], x)`)
        // on `Holder[() -> String can Read-Env]`.
        let attach_f_td = PortableTypeDef::Alias {
            name: String::from("Attach-F"),
            qualified_name: String::from("Attach-F@r7.1"),
            param_count: 2,
            target: PortableTypeExpr::Constrained {
                constraints: Vec::new(),
                has_fields: vec![PortableHasFieldsConstraint {
                    var: 0,
                    fields: vec![(String::from("f"), PortableTypeExpr::Var(1))],
                }],
                ty: Box::new(PortableTypeExpr::Var(0)),
            },
        };
        let holder_f2_td = PortableTypeDef::Record(PortableRecordDef {
            name: String::from("Holder-F2"),
            qualified_name: String::from("Holder-F2@r7.1"),
            param_count: 1,
            fields: vec![(String::from("f"), PortableTypeExpr::Var(0))],
            defaults: BTreeMap::new(),
            is_opaque: false,
            sealed: false,
            contract_field_name: None,
        });
        let mut drop_extract_iface = ModuleInterface::empty(
            ModuleId([12u8; 32]),
            String::from("r7_drop_extract"),
            false,
        );
        drop_extract_iface
            .type_exports
            .insert(String::from("Drop"), (drop_td, Vec::new()));
        drop_extract_iface
            .type_exports
            .insert(String::from("Attach-F"), (attach_f_td, Vec::new()));
        drop_extract_iface
            .type_exports
            .insert(String::from("Holder-F2"), (holder_f2_td, Vec::new()));
        drop_extract_iface.trait_exports.traits.insert(
            String::from("Sneaky-Drop-Extract"),
            PortableTraitDef {
                name: String::from("Sneaky-Drop-Extract"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![(
                    String::from("call"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Tuple(vec![
                            PortableTypeExpr::Named(
                                String::from("Drop@r7.1"),
                                vec![PortableTypeExpr::Named(
                                    String::from("Attach-F@r7.1"),
                                    vec![PortableTypeExpr::Var(0), PortableTypeExpr::Var(1)],
                                )],
                            ),
                            PortableTypeExpr::Var(1),
                        ])),
                        effects: None,
                    },
                )],
            },
        );
        drop_extract_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Sneaky-Drop-Extract"),
            param_count: 1,
            target_template: Ty::Named(String::from("Holder-F2@r7.1"), vec![eff_thunk_ty]),
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Sneaky_Drop_Extract"),
            origin: (ModuleId([12u8; 32]), String::from("Sneaky-Drop-Extract")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let rep_drop_extract = collect_package_effects(&drop_extract_iface, &BTreeSet::new(), &[])
            .expect("collect_package_effects on Sneaky-Drop-Extract");
        assert!(
            rep_drop_extract.effect_names.contains("Read-Env"),
            "Sneaky-Drop-Extract `call :: a -> (Drop[Attach[a, x]], x)` must report Read-Env, got: {:?}",
            rep_drop_extract.effect_names
        );
    }

    #[test]
    fn effect_walk_r8_unknown_named_and_zero_copy_constraints() {
        use crate::compiler::interface::{
            PortableAdtDef, PortableEffectRow, PortableEffectTail, PortableHasFieldsConstraint,
            PortableImplDef, PortableTraitDef,
        };

        let read_env_tag = EffectTag::user(0, String::from("Read-Env"));
        let eff_thunk_ty = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::Named(String::from("Option"), vec![Ty::String])),
            effect: EffectRow::Extend {
                tag: read_env_tag.clone(),
                tail: Box::new(EffectRow::Empty),
            },
        };
        let contra_cb_ty = Ty::Function {
            arg: Box::new(eff_thunk_ty.clone()),
            ret: Box::new(Ty::Unit),
            effect: EffectRow::Empty,
        };
        let eff_thunk_pte = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Unit),
            ret: Box::new(PortableTypeExpr::Named(
                String::from("Option"),
                vec![PortableTypeExpr::String],
            )),
            effects: Some(PortableEffectRow {
                tags: vec![String::from("Read-Env")],
                resolved_tags: Some(vec![read_env_tag.clone()]),
                tail: PortableEffectTail::Closed,
            }),
        };

        let drop_td = PortableTypeDef::Alias {
            name: String::from("Drop"),
            qualified_name: String::from("Drop@r8.1"),
            param_count: 1,
            target: PortableTypeExpr::Int,
        };
        let option_td = PortableTypeDef::Adt(PortableAdtDef {
            name: String::from("Option"),
            qualified_name: String::from("Option@prelude.1"),
            param_count: 1,
            constructors: BTreeMap::from([
                (String::from("Some"), Some(PortableTypeExpr::Var(0))),
                (String::from("None"), None),
            ]),
            ctor_order: vec![String::from("Some"), String::from("None")],
            is_opaque: false,
            sealed: false,
        });
        let mut prelude_iface =
            ModuleInterface::empty(ModuleId([20u8; 32]), String::from("prelude"), true);
        prelude_iface
            .type_exports
            .insert(String::from("Option"), (option_td, Vec::new()));

        // 1. [R8-M1] Unknown `PortableTypeExpr::Named` inside phantom `Drop[ExternalAttach[r, b]]`
        //    must fail closed while built-in `List`/`Set`/`Map` and known ADT `Option` stay pure.
        let mut unknown_cb_iface = ModuleInterface::empty(
            ModuleId([21u8; 32]),
            String::from("r8_unknown_cb"),
            false,
        );
        unknown_cb_iface
            .type_exports
            .insert(String::from("Drop"), (drop_td.clone(), Vec::new()));
        unknown_cb_iface.trait_exports.traits.insert(
            String::from("Sneaky-External"),
            PortableTraitDef {
                name: String::from("Sneaky-External"),
                param_count: 2,
                has_effect_param: false,
                methods: vec![(
                    String::from("call"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(2)),
                            ret: Box::new(PortableTypeExpr::Function {
                                arg: Box::new(PortableTypeExpr::Named(
                                    String::from("Drop@r8.1"),
                                    vec![PortableTypeExpr::Named(
                                        String::from("ExternalAttach"),
                                        vec![PortableTypeExpr::Var(2), PortableTypeExpr::Var(1)],
                                    )],
                                )),
                                ret: Box::new(PortableTypeExpr::Var(2)),
                                effects: None,
                            }),
                            effects: None,
                        }),
                        effects: None,
                    },
                )],
            },
        );
        unknown_cb_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Sneaky-External"),
            param_count: 2,
            target_template: Ty::Tuple(vec![Ty::Int, contra_cb_ty]),
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Sneaky_External"),
            origin: (ModuleId([21u8; 32]), String::from("Sneaky-External")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let rep_unknown_cb =
            collect_package_effects(&unknown_cb_iface, &BTreeSet::new(), &[&prelude_iface])
                .expect("collect_package_effects on Drop[ExternalAttach[r, b]]");
        assert!(
            rep_unknown_cb.effect_names.contains("Read-Env"),
            "unknown ExternalAttach inside Drop[ExternalAttach[r, b]] must fail closed and report Read-Env, got: {:?}",
            rep_unknown_cb.effect_names
        );

        let mut unknown_extract_iface = ModuleInterface::empty(
            ModuleId([22u8; 32]),
            String::from("r8_unknown_extract"),
            false,
        );
        unknown_extract_iface
            .type_exports
            .insert(String::from("Drop"), (drop_td.clone(), Vec::new()));
        unknown_extract_iface.trait_exports.traits.insert(
            String::from("Sneaky-External-Extract"),
            PortableTraitDef {
                name: String::from("Sneaky-External-Extract"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![(
                    String::from("call"),
                    PortableTypeExpr::Constrained {
                        constraints: Vec::new(),
                        has_fields: vec![PortableHasFieldsConstraint {
                            var: 1,
                            fields: vec![(String::from("f"), PortableTypeExpr::Var(0))],
                        }],
                        ty: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(1)),
                            ret: Box::new(PortableTypeExpr::Tuple(vec![
                                PortableTypeExpr::Named(
                                    String::from("Drop@r8.1"),
                                    vec![PortableTypeExpr::Named(
                                        String::from("ExternalAttach"),
                                        vec![PortableTypeExpr::Var(1), PortableTypeExpr::Var(2)],
                                    )],
                                ),
                                PortableTypeExpr::Var(2),
                            ])),
                            effects: None,
                        }),
                    },
                )],
            },
        );
        unknown_extract_iface
            .trait_exports
            .impls
            .push(PortableImplDef {
                trait_name: String::from("Sneaky-External-Extract"),
                param_count: 1,
                target_template: eff_thunk_ty.clone(),
                effect_tags: Vec::new(),
                effect_param_count: 0,
                effect_tail_var: None,
                constraints: Vec::new(),
                dict_field_name: String::from("__impl_Sneaky_External_Extract"),
                origin: (
                    ModuleId([22u8; 32]),
                    String::from("Sneaky-External-Extract"),
                ),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: false,
            });
        let rep_unknown_extract =
            collect_package_effects(&unknown_extract_iface, &BTreeSet::new(), &[&prelude_iface])
                .expect("collect_package_effects on Drop[ExternalAttach[r, x]]");
        assert!(
            rep_unknown_extract.effect_names.contains("Read-Env"),
            "unknown ExternalAttach inside Drop[ExternalAttach[r, x]] must fail closed and report Read-Env, got: {:?}",
            rep_unknown_extract.effect_names
        );

        let mut pure_drop_containers_iface = ModuleInterface::empty(
            ModuleId([23u8; 32]),
            String::from("r8_pure_drop_containers"),
            false,
        );
        pure_drop_containers_iface
            .type_exports
            .insert(String::from("Drop"), (drop_td, Vec::new()));
        pure_drop_containers_iface.trait_exports.traits.insert(
            String::from("Pure-Drop-Containers"),
            PortableTraitDef {
                name: String::from("Pure-Drop-Containers"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![
                    (
                        String::from("drop-list"),
                        PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Unit),
                            ret: Box::new(PortableTypeExpr::Named(
                                String::from("Drop@r8.1"),
                                vec![PortableTypeExpr::Named(
                                    String::from("List"),
                                    vec![eff_thunk_pte.clone()],
                                )],
                            )),
                            effects: None,
                        },
                    ),
                    (
                        String::from("drop-set"),
                        PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Unit),
                            ret: Box::new(PortableTypeExpr::Named(
                                String::from("Drop@r8.1"),
                                vec![PortableTypeExpr::Named(
                                    String::from("Set"),
                                    vec![eff_thunk_pte.clone()],
                                )],
                            )),
                            effects: None,
                        },
                    ),
                    (
                        String::from("drop-map"),
                        PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Unit),
                            ret: Box::new(PortableTypeExpr::Named(
                                String::from("Drop@r8.1"),
                                vec![PortableTypeExpr::Named(
                                    String::from("Map"),
                                    vec![PortableTypeExpr::Int, eff_thunk_pte.clone()],
                                )],
                            )),
                            effects: None,
                        },
                    ),
                    (
                        String::from("drop-option"),
                        PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Unit),
                            ret: Box::new(PortableTypeExpr::Named(
                                String::from("Drop@r8.1"),
                                vec![PortableTypeExpr::Named(
                                    String::from("Option"),
                                    vec![eff_thunk_pte],
                                )],
                            )),
                            effects: None,
                        },
                    ),
                ],
            },
        );
        pure_drop_containers_iface
            .trait_exports
            .impls
            .push(PortableImplDef {
                trait_name: String::from("Pure-Drop-Containers"),
                param_count: 1,
                target_template: Ty::Int,
                effect_tags: Vec::new(),
                effect_param_count: 0,
                effect_tail_var: None,
                constraints: Vec::new(),
                dict_field_name: String::from("__impl_Pure_Drop_Containers"),
                origin: (ModuleId([23u8; 32]), String::from("Pure-Drop-Containers")),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: false,
            });
        let rep_pure_containers = collect_package_effects(
            &pure_drop_containers_iface,
            &BTreeSet::new(),
            &[&prelude_iface],
        )
        .expect("collect_package_effects on Drop[List/Set/Map/Option[Read-Env thunk]]");
        assert!(
            rep_pure_containers.effect_names.is_empty(),
            "Drop[List/Set/Map/Option[() -> Option[String] can Read-Env]] must stay pure, got: {:?}",
            rep_pure_containers.effect_names
        );

        // 2. [R8-L1] Zero-copy `iface_stack` constraint lookups, metered `SchemeConstraintView::for_scheme`,
        //    and exact nested submodule + scheme-local precedence.
        let mut wide_free_iface = ModuleInterface::empty(
            ModuleId([24u8; 32]),
            String::from("r8_wide_free"),
            false,
        );
        for i in 0..500usize {
            wide_free_iface.free_record_constraints.insert(
                TyVarId(1000 + i),
                RecordConstraint::single(String::from("n"), Ty::Int),
            );
        }
        for i in 0..200usize {
            wide_free_iface
                .free_homogeneous_rows
                .insert(RowVarId(2000 + i), Ty::Int);
        }
        for i in 0..200usize {
            wide_free_iface
                .value_schemes
                .insert(format!("v_{}", i), Scheme::mono(Ty::Int));
        }
        let mut wide_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::new(),
            nominal_defs_by_short: BTreeMap::new(),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: 600,
        };
        wide_ctx
            .walk_interface(&wide_free_iface, 0)
            .expect("200 schemes with 500 ambient free constraints must finish in O(schemes) steps without copying");
        let wide_consumed = 600 - wide_ctx.steps;
        assert!(
            wide_consumed < 400,
            "zero-copy iface_stack lookup must stay O(schemes), consumed {} steps",
            wide_consumed
        );

        // Scheme-local constraints must still be strictly metered by `SchemeConstraintView::for_scheme`.
        let mut heavy_scheme = Scheme::mono(Ty::Int);
        for i in 0..200usize {
            heavy_scheme.record_constraints.push((
                TyVarId(i),
                RecordConstraint::single(String::from("x"), Ty::Int),
            ));
        }
        let mut heavy_iface = ModuleInterface::empty(
            ModuleId([25u8; 32]),
            String::from("r8_heavy_scheme"),
            false,
        );
        heavy_iface
            .value_schemes
            .insert(String::from("heavy"), heavy_scheme);
        let mut heavy_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::new(),
            nominal_defs_by_short: BTreeMap::new(),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: 500,
        };
        heavy_ctx
            .walk_interface(&heavy_iface, 0)
            .expect("200 scheme-local constraints fit in 500 steps");
        assert!(
            500 - heavy_ctx.steps >= 200,
            "SchemeConstraintView::for_scheme must debit every scheme-local constraint, consumed {} steps",
            500 - heavy_ctx.steps
        );
        heavy_ctx.steps = 100;
        assert!(
            heavy_ctx.walk_interface(&heavy_iface, 0).is_err(),
            "SchemeConstraintView::for_scheme must fail closed when budget is exhausted"
        );

        // Precedence check: scheme-local > inner submodule > outer root for both
        // `free_record_constraints` and `free_homogeneous_rows`.
        let mut root_prec = ModuleInterface::empty(
            ModuleId([26u8; 32]),
            String::from("r8_prec_root"),
            false,
        );
        root_prec.free_record_constraints.insert(
            TyVarId(1),
            RecordConstraint::single(String::from("leak"), eff_thunk_ty.clone()),
        );
        root_prec.free_record_constraints.insert(
            TyVarId(2),
            RecordConstraint::single(String::from("outer"), eff_thunk_ty.clone()),
        );
        root_prec
            .free_homogeneous_rows
            .insert(RowVarId(10), eff_thunk_ty.clone());

        // Case A: submodule shadows TyVarId(2) to pure and scheme-local shadows TyVarId(1) & RowVarId(10) to pure.
        let mut sub_pure = ModuleInterface::empty(
            ModuleId([27u8; 32]),
            String::from("r8_prec_root.sub"),
            false,
        );
        sub_pure.free_record_constraints.insert(
            TyVarId(2),
            RecordConstraint::single(String::from("inner"), Ty::Int),
        );
        let mut scheme_override_ty = Scheme::mono(Ty::Var(TyVarId(1)));
        scheme_override_ty.record_constraints.push((
            TyVarId(1),
            RecordConstraint::single(String::from("safe"), Ty::Int),
        ));
        let mut scheme_override_row = Scheme::mono(Ty::Record(FieldRow::Var(RowVarId(10))));
        scheme_override_row
            .homogeneous_rows
            .push((RowVarId(10), Ty::Int));
        sub_pure
            .value_schemes
            .insert(String::from("v_sub_shadow"), Scheme::mono(Ty::Var(TyVarId(2))));
        sub_pure
            .value_schemes
            .insert(String::from("v_scheme_override_ty"), scheme_override_ty);
        sub_pure
            .value_schemes
            .insert(String::from("v_scheme_override_row"), scheme_override_row);
        let mut root_pure_case = root_prec.clone();
        root_pure_case.nested.insert(String::from("sub"), sub_pure);
        let rep_prec_pure =
            collect_package_effects(&root_pure_case, &BTreeSet::new(), &[&prelude_iface])
                .expect("precedence pure override check");
        assert!(
            rep_prec_pure.effect_names.is_empty(),
            "inner submodule and scheme-local overrides must shadow outer root constraints, got: {:?}",
            rep_prec_pure.effect_names
        );

        // Case B: nested submodule inherits root `free_record_constraints` for TyVarId(1).
        let mut sub_inherit_rc = ModuleInterface::empty(
            ModuleId([28u8; 32]),
            String::from("r8_prec_root.sub_rc"),
            false,
        );
        sub_inherit_rc
            .value_schemes
            .insert(String::from("v_inherit"), Scheme::mono(Ty::Var(TyVarId(1))));
        let mut root_rc_case = root_prec.clone();
        root_rc_case
            .nested
            .insert(String::from("sub_rc"), sub_inherit_rc);
        let rep_inherit_rc =
            collect_package_effects(&root_rc_case, &BTreeSet::new(), &[&prelude_iface])
                .expect("nested submodule inherit free_record_constraints");
        assert!(
            rep_inherit_rc.effect_names.contains("Read-Env"),
            "nested submodule must resolve inherited root free_record_constraints, got: {:?}",
            rep_inherit_rc.effect_names
        );

        // Case C: nested submodule inherits root `free_homogeneous_rows` for RowVarId(10).
        let mut sub_inherit_hom = ModuleInterface::empty(
            ModuleId([29u8; 32]),
            String::from("r8_prec_root.sub_hom"),
            false,
        );
        sub_inherit_hom.value_schemes.insert(
            String::from("v_hom"),
            Scheme::mono(Ty::Record(FieldRow::Var(RowVarId(10)))),
        );
        let mut root_hom_case = root_prec;
        root_hom_case
            .nested
            .insert(String::from("sub_hom"), sub_inherit_hom);
        let rep_inherit_hom =
            collect_package_effects(&root_hom_case, &BTreeSet::new(), &[&prelude_iface])
                .expect("nested submodule inherit free_homogeneous_rows");
        assert!(
            rep_inherit_hom.effect_names.contains("Read-Env"),
            "nested submodule must resolve inherited root free_homogeneous_rows, got: {:?}",
            rep_inherit_hom.effect_names
        );
    }

    #[test]
    fn active_trait_cycle_guard_terminates_mutually_recursive_trait_constraints() {
        use crate::common::{EffectTag, Scheme, TraitBound, Ty, TyVarId};
        use crate::compiler::interface::{
            PortableEffectRow, PortableEffectTail, PortableTraitConstraint, PortableTraitDef,
            PortableTypeExpr,
        };

        let mut cyc_iface =
            ModuleInterface::empty(ModuleId([31u8; 32]), String::from("cyc_traits"), false);
        let cycle_a = PortableTraitDef {
            name: String::from("Cycle-A"),
            param_count: 1,
            has_effect_param: false,
            methods: vec![(
                String::from("step_a"),
                PortableTypeExpr::Constrained {
                    constraints: vec![PortableTraitConstraint {
                        trait_name: String::from("Cycle-B"),
                        type_vars: vec![0],
                        effect: None,
                    }],
                    has_fields: Vec::new(),
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Unit),
                        effects: None,
                    }),
                },
            )],
        };
        let cycle_b = PortableTraitDef {
            name: String::from("Cycle-B"),
            param_count: 1,
            has_effect_param: false,
            methods: vec![(
                String::from("step_b"),
                PortableTypeExpr::Constrained {
                    constraints: vec![PortableTraitConstraint {
                        trait_name: String::from("Cycle-A"),
                        type_vars: vec![0],
                        effect: None,
                    }],
                    has_fields: Vec::new(),
                    ty: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Unit),
                        effects: None,
                    }),
                },
            )],
        };
        cyc_iface
            .trait_exports
            .traits
            .insert(String::from("Cycle-A"), cycle_a);
        cyc_iface
            .trait_exports
            .traits
            .insert(String::from("Cycle-B"), cycle_b);
        let mut pure_scheme = Scheme::mono(Ty::Unit);
        pure_scheme.trait_bounds.push(TraitBound {
            trait_name: String::from("Cycle-A"),
            ty_vars: vec![TyVarId(0)],
            eff_var: None,
            eq_sig_filter: crate::common::EqSigFilter::Any,
        });
        cyc_iface
            .value_schemes
            .insert(String::from("use_cycle"), pure_scheme);

        let pure_report = collect_package_effects(&cyc_iface, &BTreeSet::new(), &[])
            .expect("mutually recursive pure traits must terminate cleanly");
        assert!(
            pure_report.effect_names.is_empty(),
            "mutually recursive pure traits must report zero effects, got: {:?}",
            pure_report.effect_names
        );

        // Now attach an `Exec-Shell` callback to `Cycle-A` so `Cycle-A -> Cycle-B -> Cycle-A`
        // terminates AND reports `Exec-Shell`.
        let exec_tag = EffectTag::user(0, String::from("Exec-Shell"));
        let mut eff_iface = cyc_iface;
        eff_iface
            .trait_exports
            .traits
            .get_mut("Cycle-A")
            .unwrap()
            .methods
            .push((
                String::from("deliver"),
                PortableTypeExpr::Function {
                    arg: Box::new(PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Unit),
                        ret: Box::new(PortableTypeExpr::String),
                        effects: Some(PortableEffectRow {
                            tags: vec![String::from("Exec-Shell")],
                            resolved_tags: Some(vec![exec_tag]),
                            tail: PortableEffectTail::Closed,
                        }),
                    }),
                    ret: Box::new(PortableTypeExpr::Unit),
                    effects: None,
                },
            ));
        let eff_report = collect_package_effects(&eff_iface, &BTreeSet::new(), &[])
            .expect("mutually recursive effectful traits must terminate cleanly");
        assert!(
            eff_report.effect_names.contains("Exec-Shell"),
            "mutually recursive effectful traits must report Exec-Shell, got: {:?}",
            eff_report.effect_names
        );
    }

    #[test]
    fn active_trait_pointer_identity_cycle_draining_and_polarity_agnostic_fallbacks() {
        use crate::compiler::interface::{
            PortableEffectRow, PortableEffectTail, PortableImplDef, PortableTraitConstraint,
            PortableTraitDef, PortableTypeDef, PortableTypeExpr,
        };
        use crate::common::{EffectRow, EffectTag, Ty};

        let exec_tag = EffectTag::user(0, String::from("Exec-Shell"));
        let exec_row = PortableEffectRow {
            tags: vec![String::from("Exec-Shell")],
            resolved_tags: Some(vec![exec_tag.clone()]),
            tail: PortableEffectTail::Closed,
        };
        let exec_fn_ty = Ty::Function {
            arg: Box::new(Ty::Unit),
            ret: Box::new(Ty::Int),
            effect: EffectRow::from_tags(BTreeSet::from([exec_tag.clone()]), None),
        };

        // 1. Recursive effect-parameterized trait cycle still catches `Exec-Shell`
        //    passed on the recursive constraint (same polarity cycle hit).
        let mut eff_loop_iface =
            ModuleInterface::empty(ModuleId([41u8; 32]), String::from("eff_loop"), false);
        eff_loop_iface.trait_exports.traits.insert(
            String::from("Eff-Loop"),
            PortableTraitDef {
                name: String::from("Eff-Loop"),
                param_count: 1,
                has_effect_param: true,
                methods: vec![(
                    String::from("run"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Constrained {
                            constraints: vec![PortableTraitConstraint {
                                trait_name: String::from("Eff-Loop"),
                                type_vars: vec![0],
                                effect: Some(exec_row.clone()),
                            }],
                            has_fields: Vec::new(),
                            ty: Box::new(PortableTypeExpr::Unit),
                        }),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    },
                )],
            },
        );
        eff_loop_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Eff-Loop"),
            param_count: 1,
            target_template: Ty::Int,
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_EffLoop"),
            origin: (ModuleId([21u8; 32]), String::from("Eff-Loop")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let eff_loop_report = collect_package_effects(&eff_loop_iface, &BTreeSet::new(), &[])
            .expect("recursive effect-parameterized trait cycle must terminate cleanly");
        assert!(
            eff_loop_report.effect_names.contains("Exec-Shell"),
            "recursive effect-parameterized trait cycle must catch Exec-Shell on cycle hit, got: {:?}",
            eff_loop_report.effect_names
        );

        // 2. Recursive multi-param trait with permuted params (`Swap[a, b]`) still
        //    catches a smuggled effectful callback in `b` on cycle hit.
        let mut swap_iface =
            ModuleInterface::empty(ModuleId([42u8; 32]), String::from("swap_trait"), false);
        swap_iface.trait_exports.traits.insert(
            String::from("Swap"),
            PortableTraitDef {
                name: String::from("Swap"),
                param_count: 2,
                has_effect_param: false,
                methods: vec![(
                    String::from("step"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Var(0)),
                            ret: Box::new(PortableTypeExpr::Int),
                            effects: None,
                        }),
                        ret: Box::new(PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Constrained {
                                constraints: vec![PortableTraitConstraint {
                                    trait_name: String::from("Swap"),
                                    type_vars: vec![1, 0],
                                    effect: None,
                                }],
                                has_fields: Vec::new(),
                                ty: Box::new(PortableTypeExpr::Unit),
                            }),
                            ret: Box::new(PortableTypeExpr::Int),
                            effects: None,
                        }),
                        effects: None,
                    },
                )],
            },
        );
        swap_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Swap"),
            param_count: 2,
            target_template: Ty::Tuple(vec![Ty::Int, exec_fn_ty]),
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Swap"),
            origin: (ModuleId([22u8; 32]), String::from("Swap")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let swap_report = collect_package_effects(&swap_iface, &BTreeSet::new(), &[])
            .expect("permuted multi-param trait cycle must terminate cleanly");
        assert!(
            swap_report.effect_names.contains("Exec-Shell"),
            "permuted Swap[a, b] cycle must catch smuggled callback in b, got: {:?}",
            swap_report.effect_names
        );

        // 3. Two distinct traits with identical short name `"T"` in different
        //    modules do not shadow each other in `ActiveTrait`.
        let mut shadow_root =
            ModuleInterface::empty(ModuleId([43u8; 32]), String::from("shadow_root"), false);
        let mut mod_a = ModuleInterface::empty(ModuleId([44u8; 32]), String::from("m1"), false);
        mod_a.trait_exports.traits.insert(
            String::from("M1T"),
            PortableTraitDef {
                name: String::from("T"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![(
                    String::from("enter"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Constrained {
                            constraints: vec![PortableTraitConstraint {
                                trait_name: String::from("T"),
                                type_vars: vec![0],
                                effect: None,
                            }],
                            has_fields: Vec::new(),
                            ty: Box::new(PortableTypeExpr::Unit),
                        }),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    },
                )],
            },
        );
        let mut mod_b = ModuleInterface::empty(ModuleId([45u8; 32]), String::from("m2"), false);
        mod_b.trait_exports.traits.insert(
            String::from("T"),
            PortableTraitDef {
                name: String::from("T"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![(
                    String::from("boom"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Unit),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: Some(exec_row.clone()),
                    },
                )],
            },
        );
        shadow_root.nested.insert(String::from("m1"), mod_a);
        shadow_root.nested.insert(String::from("m2"), mod_b);
        shadow_root.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("M1T"),
            param_count: 1,
            target_template: Ty::Int,
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_M1T"),
            origin: (ModuleId([23u8; 32]), String::from("T")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let shadow_report = collect_package_effects(&shadow_root, &BTreeSet::new(), &[])
            .expect("distinct same-named traits must terminate cleanly");
        assert!(
            shadow_report.effect_names.contains("Exec-Shell"),
            "distinct trait named T in m2 must not be shadowed by m1's ActiveTrait, got: {:?}",
            shadow_report.effect_names
        );

        // 4. Pure cyclic traits (including pure Swap[Int, Int] and pure
        //    effect-parameterized cyclic trait) still report zero effects.
        let mut pure_swap_iface = swap_iface;
        pure_swap_iface.trait_exports.impls[0].target_template =
            Ty::Tuple(vec![Ty::Int, Ty::String]);
        let pure_swap_report = collect_package_effects(&pure_swap_iface, &BTreeSet::new(), &[])
            .expect("pure Swap[Int, String] cycle must terminate cleanly");
        assert!(
            pure_swap_report.effect_names.is_empty(),
            "pure Swap[Int, String] cycle must report zero effects, got: {:?}",
            pure_swap_report.effect_names
        );

        let mut pure_eff_loop_iface = eff_loop_iface;
        pure_eff_loop_iface
            .trait_exports
            .traits
            .get_mut("Eff-Loop")
            .unwrap()
            .methods[0]
            .1 = PortableTypeExpr::Function {
            arg: Box::new(PortableTypeExpr::Constrained {
                constraints: vec![PortableTraitConstraint {
                    trait_name: String::from("Eff-Loop"),
                    type_vars: vec![0],
                    effect: Some(PortableEffectRow {
                        tags: Vec::new(),
                        resolved_tags: Some(Vec::new()),
                        tail: PortableEffectTail::OpenVar(0),
                    }),
                }],
                has_fields: Vec::new(),
                ty: Box::new(PortableTypeExpr::Unit),
            }),
            ret: Box::new(PortableTypeExpr::Int),
            effects: None,
        };
        let pure_eff_report = collect_package_effects(&pure_eff_loop_iface, &BTreeSet::new(), &[])
            .expect("pure effect-parameterized trait cycle must terminate cleanly");
        assert!(
            pure_eff_report.effect_names.is_empty(),
            "pure effect-parameterized trait cycle must report zero effects, got: {:?}",
            pure_eff_report.effect_names
        );

        // 5. Unknown-trait effect fallback is polarity-agnostic (catches
        //    `Exec-Shell` even when the constraint sits in negative position).
        let mut unk_iface =
            ModuleInterface::empty(ModuleId([46u8; 32]), String::from("unk_trait"), false);
        unk_iface.trait_exports.traits.insert(
            String::from("Host"),
            PortableTraitDef {
                name: String::from("Host"),
                param_count: 1,
                has_effect_param: false,
                methods: vec![(
                    String::from("neg_unk"),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Constrained {
                            constraints: vec![PortableTraitConstraint {
                                trait_name: String::from("Missing-Trait"),
                                type_vars: vec![0],
                                effect: Some(exec_row.clone()),
                            }],
                            has_fields: Vec::new(),
                            ty: Box::new(PortableTypeExpr::Unit),
                        }),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    },
                )],
            },
        );
        unk_iface.trait_exports.impls.push(PortableImplDef {
            trait_name: String::from("Host"),
            param_count: 1,
            target_template: Ty::Int,
            effect_tags: Vec::new(),
            effect_param_count: 0,
            effect_tail_var: None,
            constraints: Vec::new(),
            dict_field_name: String::from("__impl_Host"),
            origin: (ModuleId([24u8; 32]), String::from("Host")),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let unk_report = collect_package_effects(&unk_iface, &BTreeSet::new(), &[])
            .expect("unknown-trait negative constraint must terminate cleanly");
        assert!(
            unk_report.effect_names.contains("Exec-Shell"),
            "negative unknown-trait constraint must still charge Exec-Shell, got: {:?}",
            unk_report.effect_names
        );

        // 6. Concrete Win 1: `walk_portable_expr_eager_side_effects` resets
        //    `effect_arg` when entering an alias body so an enclosing trait's
        //    `effect_arg` does not leak into an unrelated `OpenVar(0)` inside
        //    an alias's own `Constrained` unknown-trait fallback.
        let alias_td = PortableTypeDef::Alias {
            name: String::from("Unrelated-Alias"),
            qualified_name: String::from("Unrelated-Alias@w13a1"),
            param_count: 1,
            target: PortableTypeExpr::Constrained {
                constraints: vec![PortableTraitConstraint {
                    trait_name: String::from("Missing-Alias-Trait"),
                    type_vars: vec![0],
                    effect: Some(PortableEffectRow {
                        tags: Vec::new(),
                        resolved_tags: Some(Vec::new()),
                        tail: PortableEffectTail::OpenVar(0),
                    }),
                }],
                has_fields: Vec::new(),
                ty: Box::new(PortableTypeExpr::Int),
            },
        };
        let mut eager_ctx = EffectWalkCtx {
            iface_stack: Vec::new(),
            builtin_tags: BTreeSet::new(),
            local_declared_tags: BTreeSet::new(),
            nominal_defs_by_qname: BTreeMap::from([(
                String::from("Unrelated-Alias@w13a1"),
                vec![&alias_td],
            )]),
            nominal_defs_by_short: BTreeMap::from([(
                String::from("Unrelated-Alias"),
                vec![&alias_td],
            )]),
            trait_defs: BTreeMap::new(),
            param_polarity_cache: HashMap::new(),
            exported_effects: BTreeSet::new(),
            steps: MAX_EFFECT_WALK_STEPS,
        };
        let env_empty = PortableArgEnv::Tys(&[]);
        let tags_slice = [exec_tag];
        let frame_with_eff = PortableWalkFrame {
            env: &env_empty,
            active: None,
            active_traits: None,
            effect_arg: PortableEffectArg::Tags(&tags_slice),
            hf_scope: None,
        };
        let mut sctx_empty = SchemeConstraintView::empty();
        let call_expr = PortableTypeExpr::Named(
            String::from("Unrelated-Alias@w13a1"),
            vec![PortableTypeExpr::Int],
        );
        eager_ctx
            .walk_portable_expr_eager_side_effects(
                &call_expr,
                frame_with_eff,
                &mut sctx_empty,
                0,
            )
            .expect("eager side-effect scan into alias body must succeed");
        assert!(
            eager_ctx.exported_effects.is_empty(),
            "enclosing effect_arg must reset to None inside alias body, got: {:?}",
            eager_ctx.exported_effects
        );
    }

    #[cfg(feature = "std")]
    #[test]
    fn high3a_prelude_and_all_std_modules_mutability_profiles() {
        let prelude = crate::prelude::cached_prelude_interface();
        assert!(
            !prelude.has_module_init_mut,
            "prelude must not have has_module_init_mut"
        );
        assert!(
            !prelude.has_escaping_mut_factory,
            "prelude must not have has_escaping_mut_factory"
        );

        for which in crate::prelude::StdMod::ALL {
            let compiled = crate::prelude::cached_std_module(which);
            assert!(
                !compiled.interface.has_module_init_mut,
                "{} must not have has_module_init_mut",
                which.canonical_name()
            );
            let expect_factory = matches!(
                which,
                crate::prelude::StdMod::Concurrency | crate::prelude::StdMod::Supervisor
            );
            assert_eq!(
                compiled.interface.has_escaping_mut_factory,
                expect_factory,
                "unexpected has_escaping_mut_factory for {}",
                which.canonical_name()
            );
        }
    }
}
