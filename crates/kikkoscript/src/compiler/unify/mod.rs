//! Zero-annotation Hindley-Milner + Rémy open-row + Koka effect-row type
//! inference engine (`Unifier`).
//!
//! Runs directly on hoisted [`SST`] trees (plus [`HoistMeta`] for explicit
//! `mut` tracking and human-readable variable names):
//!
//! ```text
//! Source -> Lex -> Read -> Expand -> Parse -> Desugar -> Hoist -> Unify -> Compile
//! ```
//!
//! ## Core Features (ADR-0006)
//! - **Level-based HM generalization** with occurs checks and automatic level
//!   adjustment.
//! - **Constrained type variables (`Any < Numeric < Fractional`, `Any < Seq`)** for overloaded
//!   `+` (`Int`, `Float`, `String`, `[a]`) and numeric/comparison operators
//!   (`Int`, `Float`).
//! - **Open Rémy structural records** (`{ x: Int | r }`) and **open nominal
//!   variants** (`[Some a | None | r]`).
//! - **Polymorphic static module exports** (`m.id 1`, `m.id "hi"`, `use m.{id}`).
//! - **Value Restriction & monomorphic `mut` soundness**: immutable pure `=`
//!   bindings generalize freely; `mut` bindings and effectful expressions stay
//!   monomorphic.
//! - **Koka-style extensible effect rows** (`a -> b / <Ask, Condition | e>`),
//!   with generative nominal `EffectTag`s matching runtime `EffectId`s and
//!   clean effect discharge across `handle` blocks.

use crate::{
    common::{
        Span, Spanned,
        EffectRow, EffectTag, FieldRow, InferredType, RecordConstraint, RowVarId, Scheme, Ty,
        TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        hoist::HoistMeta,
        interface::{ModuleId, PortableTypeExpr},
        syntax::Syntax,
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::SST,
    },
};

mod builtins_ty;
mod cost;
mod decls;
mod hybrid;
mod infer;
mod infer_effects;
mod interface_bridge;
mod solve;
mod traits;
mod walk;

pub(crate) use decls::analyze_sst_mut_profile;
pub(crate) use interface_bridge::{ExternalCheckOptions, ExternalDep, ExtractModuleSpec};
#[cfg(test)]
pub(crate) use traits::ContractScalarKind;
pub(crate) use traits::merge_contract_check_chains;
pub use traits::{
    ConstraintEffect, ContractCheck, ContractKind, DictAccess, DictExpr, TraitPlan,
};

use traits::{
    ActiveSelfImpl, DeferredSmartMatch, DeferredTupleIndex, GivenDict, ImplDef, ModuleTraitExports,
    TraitDef, WantedConstraint,
};

use crate::construct::tree::Pattern;

/// Returns `true` when `ty` is a compound (non-scalar, non-variable, non-short
/// zero-arg nominal, non-short skolem) type that should be wrapped behind an
/// arena `TyVarState::Link` by [`Unifier::box_mono_ty`] for `O(1)` DAG sharing.
pub(super) fn is_compound_unboxed_ty(ty: &Ty) -> bool {
    !matches!(
        ty,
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
            | Ty::Var(_)
            | Ty::Singleton(_)
    ) && !matches!(ty, Ty::Named(name, args) if args.is_empty() && name.len() <= 256)
        && !matches!(ty, Ty::Skolem(_, name) if name.len() <= 256)
}

fn collect_wrapper_param_syms(pat: &Pattern<UniqueSymbol>, out: &mut Vec<UniqueSymbol>) {
    match pat {
        Pattern::Symbol(sym) => out.push(*sym),
        Pattern::Tuple(elems) => {
            for e in elems {
                collect_wrapper_param_syms(&e.item, out);
            }
        }
        Pattern::Typed(inner, _) => collect_wrapper_param_syms(&inner.item, out),
        Pattern::As(alias, inner) => {
            out.push(alias.item);
            collect_wrapper_param_syms(&inner.item, out);
        }
        _ => {}
    }
}

fn collect_scheme_row_var_kinds(
    ty: &Ty,
    field_rvs: &mut HashSet<RowVarId>,
    eff_rvs: &mut HashSet<RowVarId>,
) {
    let _ = walk::visit_ty_structural(
        ty,
        None,
        || core::ops::ControlFlow::<()>::Continue(()),
        |ev| {
            match ev {
                walk::StructuralEvent::FieldRowVar(rv) => {
                    field_rvs.insert(rv);
                }
                walk::StructuralEvent::EffectRowVar(rv) => {
                    eff_rvs.insert(rv);
                }
                walk::StructuralEvent::Ty(_) => {}
            }
            core::ops::ControlFlow::Continue(())
        },
    );
}

#[derive(Clone, Copy)]
enum ResolveMode<'a> {
    Bounded,
    Export(&'a Span),
}

impl<'a> ResolveMode<'a> {
    #[inline]
    fn is_export(self) -> bool {
        matches!(self, Self::Export(_))
    }

    #[inline]
    fn stop_bounded(self, budget: usize) -> bool {
        !self.is_export() && budget == 0
    }

    #[inline]
    fn vec_cap(self, len: usize, budget: usize) -> usize {
        if self.is_export() {
            len
        } else {
            len.min(budget)
        }
    }

    #[inline]
    fn truncated_ty() -> Ty {
        Ty::Named("...".to_string(), Vec::new())
    }

    #[inline]
    fn depth_exceeded(self, budget: &mut usize) -> Result<Ty, Syntax> {
        match self {
            Self::Export(span) => Err(Syntax::error(
                "Module interface export exceeded maximum type nesting depth",
                span,
            )),
            Self::Bounded => {
                *budget = 0;
                Ok(Self::truncated_ty())
            }
        }
    }

    #[inline]
    fn debit(self, budget: &mut usize, cost: usize) -> Result<bool, Syntax> {
        match self {
            Self::Export(span) => {
                Unifier::debit_export_budget(budget, cost, span)?;
                Ok(true)
            }
            Self::Bounded => Ok(cost::debit_budget(budget, cost).is_ok()),
        }
    }

    #[inline]
    fn charge_set_op(self, res: &Ty, budget: &mut usize) -> Result<(), Syntax> {
        let cost = Unifier::ty_instantiate_cost_capped(res, (*budget).saturating_add(1));
        match self {
            Self::Export(span) => Unifier::debit_export_budget(budget, cost, span),
            Self::Bounded => {
                *budget = budget.saturating_sub(cost);
                Ok(())
            }
        }
    }
}

/// Static provenance of a [`ModuleExports`] table used during REPL session
/// dependency capture to distinguish built-in/environment modules from
/// persisted cross-prompt user modules and inline user `mod` blocks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum ModuleOrigin {
    #[default]
    BuiltinOrEnv,
    PersistedUser,
    LocalUser(u64),
}

/// Shared immutable payload of a [`ModuleExports`] table so retagging module
/// provenance aliases shares export maps in `O(1)` time and memory without
/// cloning.
#[derive(Debug, Clone, Default)]
struct ModuleExportsData {
    pub schemes: HashMap<String, Scheme>,
    pub traits: ModuleTraitExports,
    pub nested: HashMap<String, Arc<ModuleExports>>,
    /// Hidden runtime contract checkers (`(qualified_name, runtime_field_name, kind)`)
    /// hosted on this module's runtime record (covering both `@pub` contracts,
    /// private contracts referenced by exported aliases/ADTs/derived contracts,
    /// and transitively imported contracts from private submodules).
    pub internal_contracts: Vec<(String, String, ContractKind)>,
    pub is_pure_init: bool,
    /// `true` iff initializing this module (or any nested submodule) allocates
    /// a module-level `mut` binding directly or calls a local escaping `mut`
    /// factory.
    pub has_module_init_mut: bool,
    /// `true` iff initializing this module executes a call or effectful
    /// expression outside `ScopedLambda`, used alongside dependency
    /// `has_escaping_mut_factory` flags to detect cross-module factory calls.
    pub init_executes_call: bool,
    /// `true` iff this module (or any nested submodule) defines an escaping
    /// `mut` factory closure or module functor.
    pub has_escaping_mut_factory: bool,
    /// `true` exclusively for inline `module do ... end` blocks without `@pub`
    /// whose locally declared types/contracts are exposed to the immediately
    /// enclosing lexical scope upon assignment (`m = module do ... end`).
    pub expose_types_to_outer: bool,
    /// Cached summary bit: `true` iff this module or any transitive nested
    /// submodule declares or forwards a boundary contract that may need path
    /// rebinding.
    pub has_contracts_in_subtree: bool,
    /// Re-exported `std.map` nested-path combinators (`1 = map-get-in`,
    /// `2 = map-assoc-in`, `3 = map-update-in`, `4 = deep-merge`) tracked so
    /// module re-exports preserve static literal-path typing and soundness.
    pub std_map_path_exports: HashMap<String, u8>,
    /// Cached summary bit: `true` iff this module or any transitive nested
    /// submodule exports `std.map` nested-path combinators (`1..=4`).
    pub has_std_map_path_in_subtree: bool,
    /// Cached summary bit: `true` iff this module or any transitive nested
    /// submodule exports dictionary-ABI constrained functions, trait methods,
    /// `std.map` nested-path combinators (`1..=3`), or an already-opaque
    /// module value, requiring an opaque nominal module type rather than a
    /// structural `Ty::Record`.
    pub has_opaque_module_ty_in_subtree: bool,
}

/// Arbitrary-depth static export table for a statically known module binding
/// (inline `module do ... end`, file module, `HostModule`, or separately compiled
/// [`ModuleInterface`](crate::compiler::interface::ModuleInterface)).
#[derive(Debug, Clone, Default)]
struct ModuleExports {
    data: Arc<ModuleExportsData>,
    /// Provenance stamped at module construction time.
    origin: ModuleOrigin,
}

impl ModuleExports {
    fn new(data: ModuleExportsData, origin: ModuleOrigin) -> Self {
        Self {
            data: Arc::new(data),
            origin,
        }
    }

    fn from_schemes(schemes: HashMap<String, Scheme>) -> Self {
        Self::new(
            ModuleExportsData {
                schemes,
                ..ModuleExportsData::default()
            },
            ModuleOrigin::BuiltinOrEnv,
        )
    }

    #[inline]
    fn data_mut(&mut self) -> &mut ModuleExportsData {
        Arc::make_mut(&mut self.data)
    }

    #[inline]
    fn data_ptr(&self) -> usize {
        Arc::as_ptr(&self.data) as usize
    }
}

impl core::ops::Deref for ModuleExports {
    type Target = ModuleExportsData;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.data
    }
}

/// Per-imported-module substitution context preserving sharing of unquantified
/// module-level free variables (e.g. `prelude`'s `State-Get`/`State-Put` state
/// parameter or a module's top-level `mut` cell) across all exports of that
/// module instance while still refreshing quantified variables per scheme.
#[derive(Debug, Default)]
struct ModuleImportCtx {
    pub free_ty: HashMap<TyVarId, Ty>,
    pub free_field_row: HashMap<RowVarId, RowVarId>,
    pub free_eff_row: HashMap<RowVarId, RowVarId>,
    pub free_var_kinds: BTreeMap<TyVarId, VarKind>,
    pub free_record_constraints: BTreeMap<TyVarId, RecordConstraint>,
    pub free_homogeneous_rows: BTreeMap<RowVarId, Ty>,
    pub free_lacks_rows: BTreeMap<RowVarId, BTreeSet<String>>,
    pub free_escape_sink_ty_vars: BTreeSet<TyVarId>,
    pub free_escape_sink_row_vars: BTreeSet<RowVarId>,
    pub free_dynamic_record_rows: BTreeSet<RowVarId>,
}

const _: () = assert!(crate::common::NOMINAL_PROVENANCE_SEP == '\x1f');

/// Opaque nominal type name assigned to `std.map` and any module exporting
/// `std.map` nested-path combinators (kinds `1..=3`) so structural record
/// operations (`record-merge`, `record-to-map`, `{ ..m, ... }`, record
/// patterns, and polymorphic field extraction) are rejected statically instead
/// of observing a closed record that omits runtime-present keys.
/// Qualified with `NOMINAL_PROVENANCE_SEP` so user declarations and macros can
/// never forge or match it.
pub(crate) const STD_MAP_PATH_MODULE_TY_NAME: &str = "__StdMapPathModule\x1f<builtin>";

/// Uncallable opaque nominal sentinel used by REPL `Session`'s runtime-value
/// fallback (`infer_data_template_ty`) whenever an un-persisted closure,
/// lambda, builtin, or unknown tag payload appears inside a `Data::Record`,
/// preventing synthesis of unconstrained `Ty::Var(0)` (`forall a. a`).
pub(crate) const OPAQUE_SESSION_VALUE_TY_NAME: &str = "__OpaqueSessionValue\x1f<builtin>";

/// Synthetic built-in source path used by REPL `Session` when unpacking
/// persisted user-imported `std.map` nested-path bindings from `__repl_env`
/// so they keep path-fn tracking without authenticating as `<prelude>`
/// bindings such as `not` or `std`.
pub(crate) const REPL_STD_MAP_PATH_SOURCE: &str = "<repl-std-map-path>";

type ImportedSessionTypeEntry = (String, (TypeDef, Vec<(String, String)>));

/// Maximum number of top-level imported types extracted per REPL prompt.
const MAX_SESSION_IMPORTED_TYPES: usize = 256;
/// Maximum number of transitive canonical type definitions persisted across REPL prompts.
pub(crate) const MAX_SESSION_CANONICAL_TYPE_DEFS: usize = 512;
/// Maximum pre-charged complexity cost permitted while importing persisted
/// REPL session type definitions into a fresh `Unifier`.
const MAX_SESSION_IMPORT_COST: usize = MAX_TYPE_EXPR_NODES / 2;

pub(crate) fn has_std_map_path_exports(exports: &HashMap<String, u8>) -> bool {
    exports.values().any(|&k| (1..=3).contains(&k))
}

pub(crate) fn std_map_path_module_ty() -> Ty {
    Ty::Named(STD_MAP_PATH_MODULE_TY_NAME.to_string(), Vec::new())
}

pub(crate) fn opaque_session_value_ty() -> Ty {
    Ty::Named(OPAQUE_SESSION_VALUE_TY_NAME.to_string(), Vec::new())
}

#[inline]
fn is_sentinel_or_reserved_qname(qname: &str) -> bool {
    qname == STD_MAP_PATH_MODULE_TY_NAME
        || qname == OPAQUE_SESSION_VALUE_TY_NAME
        || crate::common::is_reserved_builtin_type_name(
            crate::common::nominal_display_name(qname),
        )
}

#[inline]
fn is_builtin_effect_tag_name(name: &str) -> bool {
    name == "Condition"
        || name == "Warning"
        || name.starts_with("raise ")
        || name.starts_with("warn ")
}

fn portable_effect_row_has_generative_effects(
    eff: &crate::compiler::interface::PortableEffectRow,
    steps: &mut usize,
    max_steps: usize,
) -> bool {
    if let Some(resolved_tags) = &eff.resolved_tags {
        for tag in resolved_tags {
            *steps = steps.saturating_add(1);
            if *steps > max_steps {
                return true;
            }
            if tag.id >= 100 {
                return true;
            }
        }
        false
    } else {
        for tag_name in &eff.tags {
            *steps = steps.saturating_add(1);
            if *steps > max_steps {
                return true;
            }
            if !is_builtin_effect_tag_name(tag_name) {
                return true;
            }
        }
        false
    }
}

fn portable_type_expr_has_generative_effects(
    root: &PortableTypeExpr,
    steps: &mut usize,
    max_steps: usize,
) -> bool {
    let mut stack: Vec<&PortableTypeExpr> = vec![root];
    while let Some(cur) = stack.pop() {
        *steps = steps.saturating_add(1);
        if *steps > max_steps {
            return true;
        }
        match cur {
            PortableTypeExpr::Function { arg, ret, effects } => {
                if let Some(eff) = effects {
                    if portable_effect_row_has_generative_effects(eff, steps, max_steps) {
                        return true;
                    }
                }
                stack.push(arg);
                stack.push(ret);
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    *steps = steps.saturating_add(1);
                    if *steps > max_steps {
                        return true;
                    }
                    if let Some(eff) = &c.effect {
                        if portable_effect_row_has_generative_effects(eff, steps, max_steps) {
                            return true;
                        }
                    }
                }
                for hf in has_fields {
                    *steps = steps.saturating_add(1);
                    if *steps > max_steps {
                        return true;
                    }
                    for (_, fte) in &hf.fields {
                        stack.push(fte);
                    }
                }
                stack.push(ty);
            }
            PortableTypeExpr::Named(_, args) => {
                for a in args {
                    stack.push(a);
                }
            }
            PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => stack.push(e),
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    stack.push(x);
                }
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fte) in fields {
                    stack.push(fte);
                }
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Var(_)
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => {}
        }
    }
    false
}

/// Returns `true` when any `PortableTypeExpr` inside `def` references a
/// generative effect tag (`tag.id >= 100`) or an unresolved non-builtin effect
/// tag name, failing closed to `true` if traversal exceeds its step budget.
fn portable_type_def_has_generative_effects(
    def: &crate::compiler::interface::PortableTypeDef,
) -> bool {
    use crate::compiler::interface::PortableTypeDef;
    const MAX_STEPS: usize = 4096;
    let mut steps = 0usize;
    match def {
        PortableTypeDef::Adt(adt) => {
            for payload in adt.constructors.values().flatten() {
                if portable_type_expr_has_generative_effects(payload, &mut steps, MAX_STEPS) {
                    return true;
                }
            }
            false
        }
        PortableTypeDef::Record(rec) => {
            for (_, fte) in &rec.fields {
                if portable_type_expr_has_generative_effects(fte, &mut steps, MAX_STEPS) {
                    return true;
                }
            }
            false
        }
        PortableTypeDef::Alias { target, .. } => {
            portable_type_expr_has_generative_effects(target, &mut steps, MAX_STEPS)
        }
        PortableTypeDef::Contract { base, .. } => {
            portable_type_expr_has_generative_effects(base, &mut steps, MAX_STEPS)
        }
    }
}

/// Returns `true` when `def` is a sealed opaque nominal `Adt` or `Record`.
#[inline]
pub(in crate::compiler::unify) fn type_def_is_sealed(def: &TypeDef) -> bool {
    match def {
        TypeDef::Adt(adt) => adt.is_opaque && adt.sealed,
        TypeDef::Record(rec) => rec.is_opaque && rec.sealed,
        TypeDef::Alias { .. } | TypeDef::Contract { .. } => false,
    }
}

/// Event emitted in exact `hoist.rs` root-scope evaluation order by
/// [`Unifier::walk_session_root_events`].
enum SessionRootEvent<'a> {
    Assign {
        pat: &'a Pattern<UniqueSymbol>,
        rhs: &'a SST,
        stmt_idx: usize,
        is_direct_root_stmt: bool,
    },
    Effect {
        sym: UniqueSymbol,
        name: &'a str,
        stmt_idx: usize,
        is_direct_root_stmt: bool,
    },
    Trait {
        decl: &'a crate::construct::tree::TraitDecl<UniqueSymbol>,
        stmt_idx: usize,
        is_direct_root_stmt: bool,
    },
    Impl {
        decl: &'a crate::construct::tree::ImplDecl<Spanned<SST>, UniqueSymbol>,
        is_direct_root_stmt: bool,
    },
    TypeDecl {
        decl: &'a crate::construct::tree::TypeDecl<Spanned<SST>, UniqueSymbol>,
        is_direct_root_stmt: bool,
    },
    TypeUse {
        mod_expr: &'a SST,
        imports: &'a [(String, String)],
        is_direct_root_stmt: bool,
    },
}

/// Captured outer local type dependency table mapping `local_name -> (qname, is_sealed)`.
pub(crate) type SessionDepMap = BTreeMap<String, (String, bool)>;

/// Captured outer dependency sets for a top-level session contracted `TypeDecl`
/// or `impl`, tracking local type bindings, ADT constructors, provenance-qualified
/// canonical types, and fail-closed overflow / outer-effect / outer-module status.
#[derive(Debug, Clone, Default)]
pub(in crate::compiler::unify) struct CapturedSessionDeps {
    pub(in crate::compiler::unify) deps: SessionDepMap,
    pub(in crate::compiler::unify) ctor_deps: BTreeMap<String, String>,
    pub(in crate::compiler::unify) canonical_deps: BTreeMap<String, bool>,
    pub(in crate::compiler::unify) referenced_syms: BTreeSet<UniqueSymbol>,
    pub(in crate::compiler::unify) referenced_builtins: BTreeSet<&'static str>,
    pub(in crate::compiler::unify) overflowed: bool,
}

/// Active outer dependency capture frame pushed while checking a top-level user
/// contracted `TypeDecl` or top-level `impl` block in REPL session mode.
#[derive(Debug, Clone, Default)]
pub(in crate::compiler::unify) struct SessionDepCaptureFrame {
    pub(in crate::compiler::unify) self_name: Option<String>,
    pub(in crate::compiler::unify) self_qname: Option<String>,
    pub(in crate::compiler::unify) deps: SessionDepMap,
    pub(in crate::compiler::unify) ctor_deps: BTreeMap<String, String>,
    pub(in crate::compiler::unify) canonical_deps: BTreeMap<String, bool>,
    pub(in crate::compiler::unify) referenced_syms: BTreeSet<UniqueSymbol>,
    pub(in crate::compiler::unify) referenced_builtins: BTreeSet<&'static str>,
    pub(in crate::compiler::unify) locally_declared: HashMap<String, usize>,
    pub(in crate::compiler::unify) locally_declared_ctors: HashMap<String, usize>,
    pub(in crate::compiler::unify) locally_declared_effect_aliases: HashMap<String, usize>,
    pub(in crate::compiler::unify) locally_declared_qnames: HashSet<String>,
    pub(in crate::compiler::unify) start_next_mod_export_id: u64,
    pub(in crate::compiler::unify) start_next_effect_id: u64,
    pub(in crate::compiler::unify) start_next_ty_var_id: usize,
    pub(in crate::compiler::unify) start_next_row_var_id: usize,
    pub(in crate::compiler::unify) overflowed: bool,
}

impl SessionDepCaptureFrame {
    pub(in crate::compiler::unify) fn into_captured(self) -> CapturedSessionDeps {
        CapturedSessionDeps {
            deps: self.deps,
            ctor_deps: self.ctor_deps,
            canonical_deps: self.canonical_deps,
            referenced_syms: self.referenced_syms,
            referenced_builtins: self.referenced_builtins,
            overflowed: self.overflowed,
        }
    }
}

/// Monotonic provenance counters and pinned contracted-declaration canonical
/// names passed into [`Unifier::check_session_with_env_schemes`].
#[derive(Debug, Clone, Copy)]
pub(crate) struct SessionProvenance<'a> {
    pub next_local_mod_id: usize,
    pub next_decl_scope_id: usize,
    pub next_top_type_id: usize,
    pub next_effect_id: u64,
    pub is_session: bool,
    pub is_builtin_std: bool,
    pub pinned_type_qnames: Option<&'a HashMap<String, String>>,
}

impl SessionProvenance<'static> {
    pub(crate) const fn non_session() -> Self {
        Self {
            next_local_mod_id: 0,
            next_decl_scope_id: 0,
            next_top_type_id: 0,
            next_effect_id: 100,
            is_session: false,
            is_builtin_std: false,
            pinned_type_qnames: None,
        }
    }
}

/// Ground-truth metadata extracted for a newly declared top-level contracted
/// `TypeDecl` so `Session` replays it with its exact pinned provenance and
/// retires it into a sealed canonical stub if shadowed or if any referenced
/// local type, constructor, or canonical type changes provenance or sealed status.
#[derive(Debug, Clone)]
pub(crate) struct ExtractedContractedDecl {
    pub name: String,
    pub ordinal: usize,
    pub pinned_qname: String,
    pub dep_local_qnames: SessionDepMap,
    pub ctor_deps: BTreeMap<String, String>,
    pub canonical_deps: BTreeMap<String, bool>,
    pub dep_value_names: BTreeSet<String>,
    pub sealed_stub: Option<crate::compiler::interface::PortableTypeDef>,
    pub has_generative_effects: bool,
    pub dep_overflowed: bool,
}

/// Ground-truth metadata extracted for a newly declared top-level `impl` so
/// `Session` retires the `impl` if any referenced target or body local type,
/// constructor, canonical type, or outer binding changes provenance, sealed
/// status, or binding identity on a subsequent prompt.
#[derive(Debug, Clone)]
pub(crate) struct ExtractedImplDecl {
    pub ordinal: usize,
    pub dep_local_qnames: SessionDepMap,
    pub ctor_deps: BTreeMap<String, String>,
    pub canonical_deps: BTreeMap<String, bool>,
    pub dep_value_names: BTreeSet<String>,
}

/// Ground-truth metadata extracted for a newly declared replayable top-level
/// constrained polymorphic function so `Session` replays only the winning
/// statement ordinal and suspends/retires it if any referenced local type,
/// constructor, canonical type, or outer binding changes on a subsequent prompt.
#[derive(Debug, Clone)]
pub(crate) struct ExtractedConstrainedFnDecl {
    pub name: String,
    pub ordinal: usize,
    pub dep_local_qnames: SessionDepMap,
    pub ctor_deps: BTreeMap<String, String>,
    pub canonical_deps: BTreeMap<String, bool>,
    pub dep_value_names: BTreeSet<String>,
}

/// Persisted polymorphic function and submodule schemes carried across REPL
/// `Session` prompts so cross-turn calls preserve exact types and escape-sink
/// tracking.
#[derive(Debug, Clone, Default)]
pub(crate) struct SessionModuleSchemes {
    pub schemes: HashMap<String, Scheme>,
    pub nested: HashMap<String, SessionModuleSchemes>,
    pub std_map_path_exports: HashMap<String, u8>,
    /// `true` when extraction hit the nesting depth or export budget limit,
    /// forcing fail-closed opaque typing across prompts instead of falling
    /// back to structural runtime-value inference.
    pub truncated_opaque: bool,
    /// Resolved imported types persisted on the synthetic `"__repl_env"` entry
    /// so subsequent prompts restore imported inline-module types without
    /// raw-AST `TypeDecl` replay.
    pub imported_type_defs: BTreeMap<String, crate::compiler::interface::PortableTypeDef>,
    /// Supporting provenance-qualified canonical `PortableTypeDef`s referenced
    /// by `imported_type_defs` (populated on the synthetic `"__repl_env"` entry).
    pub imported_canonical_type_defs:
        BTreeMap<String, crate::compiler::interface::PortableTypeDef>,
    /// Chronological constructor ownership map (`ctor_name -> winning_adt_qname`)
    /// populated on `"__repl_env"` so `BTreeMap` iteration order in
    /// `imported_type_defs` never inverts constructor shadowing across prompts.
    pub imported_ctor_owners: Option<BTreeMap<String, String>>,
    /// Bare unconstrained top-level `effect` declarations carried across REPL
    /// prompts so subsequent prompts allocate fresh monomorphic `EffectHandle`s
    /// registered in `effect_tag_handles` without polymorphic generalization.
    pub unconstrained_effect_names: HashSet<String>,
}

/// Extracted top-level user schemes, imported types, and ground-truth binding
/// metadata produced by a session type-checking pass.
#[derive(Debug, Clone, Default)]
pub(crate) struct SessionExtractedSchemes {
    pub value_schemes: HashMap<String, Scheme>,
    pub module_schemes: HashMap<String, SessionModuleSchemes>,
    pub std_map_path_exports: HashMap<String, u8>,
    pub imported_type_defs: BTreeMap<String, crate::compiler::interface::PortableTypeDef>,
    pub imported_canonical_type_defs:
        BTreeMap<String, crate::compiler::interface::PortableTypeDef>,
    /// End-of-prompt chronological constructor ownership map (`ctor_name -> winning_adt_qname`).
    pub ctor_owners: BTreeMap<String, String>,
    /// Imported type names that could not be persisted safely (for example,
    /// contracted aliases) and must clear any stale entry in `Session::env_type_defs`.
    pub unpersisted_imported_type_names: HashSet<String>,
    /// Top-level type names whose surviving declaration in this prompt is a
    /// contracted `TypeDecl`, requiring `Session` to clear any prior entry in
    /// `env_type_defs` (preserving it in `env_canonical_type_defs` if still live).
    pub shadowed_by_contract_names: HashSet<String>,
    /// Newly declared active top-level contracted `TypeDecl`s from this prompt.
    pub contracted_type_decls: Vec<ExtractedContractedDecl>,
    /// Newly declared top-level `impl` blocks from this prompt.
    pub impl_decls: Vec<ExtractedImplDecl>,
    /// Exported top-level binding names whose active hoisted `UniqueSymbol` is
    /// mutable (`mut`), providing ground truth for `Session::mutable_names`.
    pub top_level_mut_names: HashSet<String>,
    /// Exported top-level binding names bound by user statements in this prompt
    /// (excluding synthetic `__repl_env` unpacks), providing ground truth for
    /// commit reconciliation.
    pub top_level_rebound_names: HashSet<String>,
    /// Top-level binding names whose lexical identity changed in this prompt
    /// (via `=`, `mut x =`, destructuring, `use`, `effect`, or `trait`,
    /// excluding pure `:=` mutations of an existing persisted `mut` binding),
    /// used to retire prior-prompt declarations referencing those bindings.
    pub top_level_shadowed_names: HashSet<String>,
    /// Exported top-level constrained polymorphic function names that are
    /// directly replayable from `decl_sources` (bound by top-level
    /// `Base::Assign(Pattern::Symbol(_), _)` with dictionary parameters,
    /// without unpersisted trait bounds, and with intact session deps).
    pub replayable_constrained_fn_names: HashSet<String>,
    /// Newly declared replayable top-level constrained polymorphic functions
    /// paired with their captured session type/constructor/canonical deps.
    pub constrained_fn_decls: Vec<ExtractedConstrainedFnDecl>,
    /// Exported binding names whose fail-closed `__StdMapPathModule` sentinel
    /// was triggered solely by an unbound type variable (for example, an
    /// unconstrained effect call `cached = Ask ()` or `mut xs = []`), allowing
    /// `Session` to lift the sentinel when the evaluated runtime `Data` is a
    /// safe scalar primitive or empty collection.
    pub unbound_var_only_fallbacks: HashSet<String>,
    /// Bare top-level `Base::Effect` declarations whose `arg` and `ret` stayed
    /// distinct unconstrained type variables throughout this prompt.
    pub unconstrained_effect_names: HashSet<String>,
    /// Monotonic inline-module provenance counter after type-checking this prompt.
    pub next_local_mod_id: usize,
    /// Monotonic nested declaration-scope provenance counter after type-checking this prompt.
    pub next_decl_scope_id: usize,
    /// Monotonic top-level REPL type provenance counter after type-checking this prompt.
    pub next_top_type_id: usize,
    /// Monotonic generative effect tag ID counter after type-checking this prompt.
    pub next_effect_id: u64,
}

/// ADT constructor visibility policy applied when checking whether a nominal
/// `TypeDef::Adt` can deliver a local effect handle outside an exiting scope.
pub(in crate::compiler::unify) enum AdtEscapeVisibility<'a> {
    /// Exiting a non-scope-closing `Base::Block` where all currently in-scope
    /// non-opaque/unsealed ADTs remain pattern-matchable in the enclosing block.
    ActiveScope,
    /// Exiting a lexical declaration scope (`pop_decl_scope`): ADTs declared
    /// within the exiting scope (`exiting_qnames`) are rolled back and cannot
    /// be pattern-matched by callers, while outer ADTs shadowed inside the
    /// scope (`restored_qnames`) become visible again on exit.
    ExitingLexicalScope {
        exiting_qnames: &'a HashSet<String>,
        excluded_type_def_keys: &'a HashSet<String>,
        restored_qnames: &'a HashSet<String>,
        excluded_mod_syms: &'a HashSet<UniqueSymbol>,
    },
    /// Exiting a module (`infer_module_detailed`): only ADTs exported by the
    /// module (or its exported submodules) or already in the outer active scope
    /// can be pattern-matched outside the module.
    ExitingModule { exported_qnames: &'a HashSet<String> },
}

/// Dynamically-dispatched escape payload recorded inside a non-root
/// local-effect scope (for types, effect rows, and field rows).
#[derive(Debug, Clone)]
pub(in crate::compiler::unify) enum EscapePayload {
    Ty(Ty),
    /// Local-only escape payload (e.g. from `SolveSinkKind::LocalOnly` during
    /// eager `==` / `!=` / `~~` resolution): checked against enclosing local
    /// `effect` scopes without spuriously propagating `has_escape_sink = true`
    /// onto a pure enclosing `impl` block.
    LocalOnlyTy(Ty),
    EffectRow(EffectRow),
    FieldRow(FieldRow),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct AdtDef {
    name: String,
    qualified_name: String,
    param_count: usize,
    constructors: BTreeMap<String, Option<PortableTypeExpr>>,
    ctor_order: Vec<String>,
    is_opaque: bool,
    sealed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RecordDef {
    name: String,
    qualified_name: String,
    param_count: usize,
    fields: Vec<(String, PortableTypeExpr)>,
    defaults: Arc<BTreeMap<String, Arc<crate::compiler::interface::PortableConst>>>,
    is_opaque: bool,
    sealed: bool,
    contract: Option<(DictAccess, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TypeDef {
    Adt(AdtDef),
    Record(RecordDef),
    Alias {
        name: String,
        qualified_name: String,
        param_count: usize,
        target: PortableTypeExpr,
    },
    Contract {
        name: String,
        qualified_name: String,
        param_count: usize,
        base: PortableTypeExpr,
        check_access: DictAccess,
        check_field_name: String,
        kind: ContractKind,
    },
}

impl TypeDef {
    #[inline]
    pub(super) fn qualified_name(&self) -> &str {
        match self {
            TypeDef::Adt(adt) => &adt.qualified_name,
            TypeDef::Record(rec) => &rec.qualified_name,
            TypeDef::Alias { qualified_name, .. } => qualified_name,
            TypeDef::Contract { qualified_name, .. } => qualified_name,
        }
    }

    /// Structural equality check between two lowered [`TypeDef`]s sharing a
    /// canonical provenance name, ignoring post-lowering metadata (`sealed` and
    /// inferred `Contract::kind`).
    pub(super) fn structurally_equal(&self, other: &Self) -> bool {
        match (self, other) {
            (TypeDef::Adt(a), TypeDef::Adt(b)) => {
                a.name == b.name
                    && a.qualified_name == b.qualified_name
                    && a.param_count == b.param_count
                    && a.constructors == b.constructors
                    && a.ctor_order == b.ctor_order
                    && a.is_opaque == b.is_opaque
            }
            (TypeDef::Record(a), TypeDef::Record(b)) => {
                a.name == b.name
                    && a.qualified_name == b.qualified_name
                    && a.param_count == b.param_count
                    && a.fields == b.fields
                    && a.is_opaque == b.is_opaque
                    && a.contract == b.contract
            }
            (
                TypeDef::Alias {
                    name: n1,
                    qualified_name: q1,
                    param_count: p1,
                    target: t1,
                },
                TypeDef::Alias {
                    name: n2,
                    qualified_name: q2,
                    param_count: p2,
                    target: t2,
                },
            ) => n1 == n2 && q1 == q2 && p1 == p2 && t1 == t2,
            (
                TypeDef::Contract {
                    name: n1,
                    qualified_name: q1,
                    param_count: p1,
                    base: b1,
                    check_access: ca1,
                    check_field_name: cf1,
                    ..
                },
                TypeDef::Contract {
                    name: n2,
                    qualified_name: q2,
                    param_count: p2,
                    base: b2,
                    check_access: ca2,
                    check_field_name: cf2,
                    ..
                },
            ) => {
                n1 == n2
                    && q1 == q2
                    && p1 == p2
                    && b1 == b2
                    && ca1 == ca2
                    && cf1 == cf2
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) enum TyVarState {
    Unbound {
        level: usize,
        kind: VarKind,
        record: Option<Box<RecordConstraint>>,
    },
    Link(Ty),
}

/// Hard step budget for `Unifier::unify` to stop adversarial exponential HM
/// type blowup (`f x = (x, x)` chains) cleanly before OOM.
pub(super) const MAX_UNIFY_STEPS: usize = 200_000;
/// Hard node-count cap when resolving, generalizing, or instantiating a type.
pub(in crate::compiler::unify) const MAX_RESOLVE_NODES: usize = 20_000;
/// Hard cumulative node budget across all `Unifier::instantiate` calls to block
/// repeated multi-kilobyte monomorphic/polymorphic scheme cloning OOM bombs.
pub(super) const MAX_INSTANTIATE_NODES: usize = 200_000;
/// Hard cumulative node-expansion budget for surface `TypeExpr` lowering
/// (`resolve_type_expr`), stopping exponential type-alias DAGs (`T1 -> (T0, T0, T0, T0)`).
pub(super) const MAX_TYPE_EXPR_NODES: usize = 50_000;
/// Cumulative `PortableConst` node/string-weight budget per single record declaration's defaults.
pub(super) const MAX_RECORD_DEFAULT_PER_RECORD_COST: usize = 2_048;
/// Cumulative `PortableConst` node/string-weight budget across all record default declarations in a compilation unit.
pub(super) const MAX_RECORD_DEFAULT_TOTAL_COST: usize = 16_384;
/// Cumulative `PortableConst` node/string-weight budget across all `Record { .. }` default-fill sites in a compilation unit.
pub(super) const MAX_RECORD_DEFAULT_FILL_COST: usize = 16_384;
/// Maximum nested speculative backtracking depth when checking against explicit
/// Hybrid B unions (`A | B`), eliminating exponential `O(2^N)` compile-time DoS.
pub(super) const MAX_HYBRID_BACKTRACK_DEPTH: usize = 12;
/// Maximum recursion depth for `Unifier::check_subtype`.
pub(super) const MAX_HYBRID_SUBTYPE_DEPTH: usize = 128;
/// Maximum recursion depth for `Unifier::check_expr`.
pub(super) const MAX_HYBRID_CHECK_DEPTH: usize = 128;
/// Maximum expression-tree recursion depth for `Unifier::infer`.
pub(super) const MAX_INFER_DEPTH: usize = 128;
/// Maximum structural recursion depth for recursive `Ty` / `FieldRow` walkers
/// (bounding stack usage safely on 2 MiB threads even for deep linear chains
/// such as `mut x0 = [1]; ...; mut x2999 = [x2998]`).
pub(in crate::compiler::unify) const MAX_TY_WALK_DEPTH: usize = 128;
/// Maximum number of trait constraints permitted on a single function signature,
/// `impl` header, or inferred polymorphic generalization (prevents unbounded
/// nested `ScopedLambda` dictionary-wrapping chains in `elaborate::wrap_with_dict_params`).
pub(in crate::compiler::unify) const MAX_CONSTRAINTS_PER_DECL: usize = 64;

/// WAM-style undo-trailed map providing `O(mutations)` rollback across
/// speculative type-checking trails with zero overhead when `recording_depth == 0`.
#[derive(Debug, Clone)]
pub(super) struct TrailMap<K, V> {
    map: HashMap<K, V>,
    trail: Vec<(K, Option<V>)>,
    recording_depth: usize,
}

impl<K, V> Default for TrailMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, V> TrailMap<K, V> {
    pub(in crate::compiler::unify) fn new() -> Self {
        Self {
            map: HashMap::new(),
            trail: Vec::new(),
            recording_depth: 0,
        }
    }

    pub(in crate::compiler::unify) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.map.iter()
    }

    #[inline]
    pub(in crate::compiler::unify) fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline]
    pub(in crate::compiler::unify) fn len(&self) -> usize {
        self.map.len()
    }

    pub(in crate::compiler::unify) fn clear(&mut self) {
        debug_assert_eq!(self.recording_depth, 0);
        self.map.clear();
        self.trail.clear();
    }

    pub(in crate::compiler::unify) fn mark(&mut self) -> usize {
        self.recording_depth += 1;
        self.trail.len()
    }

    pub(in crate::compiler::unify) fn commit(&mut self, _mark: usize) {
        self.recording_depth -= 1;
        if self.recording_depth == 0 {
            self.trail.clear();
        }
    }
}

impl<K: Eq + core::hash::Hash + Ord, V> TrailMap<K, V> {
    pub(in crate::compiler::unify) fn get(&self, k: &K) -> Option<&V> {
        self.map.get(k)
    }

    pub(in crate::compiler::unify) fn contains_key(&self, k: &K) -> bool {
        self.map.contains_key(k)
    }
}

impl<K: Eq + core::hash::Hash + Ord + Clone, V: Clone> TrailMap<K, V> {
    pub(in crate::compiler::unify) fn insert(&mut self, k: K, v: V) -> Option<V> {
        let recording = self.recording_depth > 0;
        let k_log = if recording { Some(k.clone()) } else { None };
        let prev = self.map.insert(k, v);
        if let Some(kl) = k_log {
            self.trail.push((kl, prev.clone()));
        }
        prev
    }

    pub(in crate::compiler::unify) fn remove(&mut self, k: &K) -> Option<V> {
        let prev = self.map.remove(k);
        if self.recording_depth > 0 && prev.is_some() {
            self.trail.push((k.clone(), prev.clone()));
        }
        prev
    }

    /// Undoes all mutations recorded since `mark` without exiting the active
    /// trail frame (`recording_depth` is unchanged; caller must still call
    /// `commit(mark)` or `rollback(mark)` to close the frame).
    pub(in crate::compiler::unify) fn rollback_to_mark(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (k, prev) = self.trail.pop().unwrap();
            match prev {
                Some(old) => {
                    self.map.insert(k, old);
                }
                None => {
                    self.map.remove(&k);
                }
            }
        }
    }

    /// Returns keys that were absent at `mark` and are still present in the
    /// map now, in `O(mutations)` time without scanning unchanged entries.
    pub(in crate::compiler::unify) fn newly_inserted_keys_since(&self, mark: usize) -> Vec<K> {
        let mut seen = HashSet::new();
        let mut newly_added = Vec::new();
        for (k, prev) in &self.trail[mark..] {
            if seen.insert(k.clone()) && prev.is_none() && self.map.contains_key(k) {
                newly_added.push(k.clone());
            }
        }
        newly_added
    }

    pub(in crate::compiler::unify) fn rollback(&mut self, mark: usize) {
        self.rollback_to_mark(mark);
        self.recording_depth -= 1;
        if self.recording_depth == 0 {
            self.trail.clear();
        }
    }
}

impl<K: Eq + core::hash::Hash + Ord, V> core::ops::Index<&K> for TrailMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        &self.map[key]
    }
}

impl<'a, K, V> IntoIterator for &'a TrailMap<K, V> {
    type Item = (&'a K, &'a V);
    #[cfg(feature = "std")]
    type IntoIter = std::collections::hash_map::Iter<'a, K, V>;
    #[cfg(not(feature = "std"))]
    type IntoIter = alloc::collections::btree_map::Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.map.iter()
    }
}

/// WAM-style undo entry restoring inline annotation scopes (`ann_var_scopes`
/// and `ann_eff_scopes`) across speculative trails without leaking rolled-back
/// `TyVarId` or `RowVarId` indices.
#[derive(Debug, Clone)]
enum AnnScopeUndoEntry {
    PushFrame,
    PopFrame {
        vars: HashMap<SharedSymbol, Ty>,
        effs: HashMap<SharedSymbol, RowVarId>,
    },
    SetVar {
        depth: usize,
        sym: SharedSymbol,
        prev: Option<Ty>,
    },
    SetEff {
        depth: usize,
        sym: SharedSymbol,
        prev: Option<RowVarId>,
    },
}

/// Saved WAM-style undo-trail watermark for `O(mutations)` rollback during
/// speculative Hybrid B union subtyping.
#[derive(Debug, Clone, Copy)]
pub(super) struct TrailMark {
    ty_trail_len: usize,
    row_trail_len: usize,
    ty_vars_len: usize,
    row_vars_len: usize,
    decimal_lit_vars_len: usize,
    field_access_sites_len: usize,
    inter_arm_bound_syms_stack_len: usize,
    inter_arm_bound_syms_top_len: usize,
    wanted_stack_len: usize,
    wanted_top_len: usize,
    smartmatch_stack_len: usize,
    smartmatch_top_len: usize,
    tuple_index_stack_len: usize,
    tuple_index_top_len: usize,
    solved_tuple_indices_trail_len: usize,
    smartmatch_sites_trail_len: usize,
    eq_sites_trail_len: usize,
    record_default_sites_trail_len: usize,
    given_dicts_len: usize,
    effect_scope_stack_len: usize,
    effect_scope_top_len: usize,
    effect_mut_ty_len: usize,
    effect_mut_row_len: usize,
    effect_payload_log_len: usize,
    closed_eff_cands_len: usize,
    decl_undo_len: usize,
    decl_scope_depth: usize,
    decl_scope_id: usize,
    in_root_block: bool,
    active_decl_scopes_len: usize,
    active_trait_shadow_log_len: usize,
    active_any_trait_shadows_len: usize,
    ann_scope_trail_len: usize,
    impls_len: usize,
    pub(in crate::compiler::unify) env_trail_len: usize,
    pub(in crate::compiler::unify) modules_trail_len: usize,
    pub(in crate::compiler::unify) mut_contracts_trail_len: usize,
    pub(in crate::compiler::unify) pending_forward_mut_trail_len: usize,
    pub(in crate::compiler::unify) uninit_forward_syms_trail_len: usize,
    contract_sym_to_qname_trail_len: usize,
    dead_mod_syms_trail_len: usize,
    effect_handles_trail_len: usize,
    escape_sink_vars_trail_len: usize,
    escape_sink_row_vars_trail_len: usize,
    live_mut_syms_len: usize,
    live_mod_syms_len: usize,
    side_expr_trail_len: usize,
    side_field_trail_len: usize,
    level: usize,
}

#[derive(Copy, Clone)]
enum ClampItem<'a> {
    Ty(&'a Ty),
    FieldRow(&'a FieldRow),
    EffectRow(&'a EffectRow),
}

/// Isolated snapshot of per-site elaboration maps in [`TraitPlan`], used to
/// keep failed speculative probes and Castagna intersection arms from leaking
/// or silently overwriting each other's static dispatch sites.
pub(in crate::compiler::unify) type RecordDefaultEntries =
    Vec<(String, Arc<crate::compiler::interface::PortableConst>)>;
pub(in crate::compiler::unify) type RecordDefaultSiteTrail =
    Vec<(crate::common::SpanKey, Option<RecordDefaultEntries>)>;

#[derive(Debug, Clone, Default)]
pub(super) struct TraitPlanSitesSnapshot {
    pub method_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), (String, DictExpr)>,
    pub field_method_sites: HashMap<crate::common::SpanKey, (String, DictExpr)>,
    pub call_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), Vec<DictExpr>>,
    pub field_call_sites: HashMap<crate::common::SpanKey, Vec<DictExpr>>,
    pub fn_dict_params: HashMap<UniqueSymbol, Vec<UniqueSymbol>>,
    pub impl_info: HashMap<UniqueSymbol, traits::ImplElabInfo>,
    pub contract_defs: HashMap<UniqueSymbol, traits::ContractKind>,
    pub contract_ascribe_sites: HashMap<crate::common::SpanKey, Vec<traits::ContractCheck>>,
    pub contract_assign_sites: HashMap<crate::common::SpanKey, Vec<traits::ContractCheck>>,
    pub contract_compound_assign_sites:
        HashMap<crate::common::SpanKey, Vec<(UniqueSymbol, Vec<traits::ContractCheck>)>>,
    pub contract_ctor_arg_sites: HashMap<crate::common::SpanKey, Vec<traits::ContractCheck>>,
    pub contract_ctor_fn_sites:
        HashMap<crate::common::SpanKey, (String, Vec<traits::ContractCheck>)>,
    pub contract_return_sites: HashMap<crate::common::SpanKey, Vec<traits::ContractCheck>>,
    pub contract_param_checks: HashMap<UniqueSymbol, Vec<traits::ContractCheck>>,
    pub struct_variant_ctors: HashSet<crate::common::SpanKey>,
    pub record_default_sites: HashMap<crate::common::SpanKey, RecordDefaultEntries>,
    pub record_default_sites_trail: RecordDefaultSiteTrail,
    pub eq_sites: HashMap<crate::common::SpanKey, DictExpr>,
    pub eq_sites_trail: Vec<(crate::common::SpanKey, Option<DictExpr>)>,
}

#[derive(Debug, Clone)]
pub(super) enum RowVarState {
    UnboundField {
        level: usize,
        /// Optional homogeneity constraint (set by `record-to-map`): every
        /// field unified into this row must unify with this element type.
        homogeneous: Option<Ty>,
        /// Rémy lacks constraints (set by `{ k, ..rest }`): none of these
        /// field names may be unified into this row variable.
        lacks: BTreeSet<String>,
    },
    /// Rigid skolem field row (used for `impl Trait { field: T, .. }` so method
    /// bodies cannot assume arbitrary fields beyond the declared record shape).
    SkolemField { name: String, level: usize },
    LinkField(FieldRow),
    UnboundEffect { level: usize },
    LinkEffect(EffectRow),
}

/// Unification variable store, WAM undo trail, and lexical generalization level.
#[derive(Debug, Clone)]
struct InferArena {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    /// WAM-style undo trail recording prior `ty_vars` states while `trail_depth > 0`.
    ty_trail: Vec<(usize, TyVarState)>,
    /// WAM-style undo trail recording prior `row_vars` states while `trail_depth > 0`.
    row_trail: Vec<(usize, RowVarState)>,
    trail_depth: usize,
    level: usize,
    next_skolem_id: u64,
}

impl Default for InferArena {
    fn default() -> Self {
        InferArena {
            ty_vars: Vec::new(),
            row_vars: Vec::new(),
            ty_trail: Vec::new(),
            row_trail: Vec::new(),
            trail_depth: 0,
            level: 0,
            next_skolem_id: 1,
        }
    }
}

/// Depth and step guardrails preventing exponential backtracking or alias OOM.
#[derive(Debug, Clone)]
struct CheckLimits {
    unify_steps: usize,
    unify_depth: usize,
    infer_depth: usize,
    hybrid_backtrack_depth: usize,
    hybrid_subtype_depth: usize,
    hybrid_check_depth: usize,
    /// Guard depth for transparent `type` alias expansion to catch cyclic aliases.
    alias_depth: usize,
    /// Cumulative node budget for `resolve_type_expr` to prevent exponential alias DAG OOM.
    resolve_type_budget: usize,
    /// Cumulative node budget across `Unifier::instantiate` calls.
    instantiate_node_budget: usize,
    /// Cumulative `PortableConst` budget across all record default declarations in this unit.
    record_default_const_budget: usize,
    /// Cumulative `PortableConst` budget across all `Record { .. }` default-fill sites in this unit.
    record_default_fill_budget: usize,
    /// When `true` (exclusively while resolving `impl Trait for Target`), lower
    /// `{ field :: T, .. }` to structural `Ty::Record(FieldRow::from_fields(..., Some(rv)))`
    /// instead of a `HasFields`-constrained type variable.
    resolve_open_record_as_row: bool,
    /// Nesting depth of speculative mismatch probes (`check_subtype_speculative`,
    /// `bind_or_pattern` probes, `check_subtype_right_union` candidate retries).
    /// While `> 0`, mismatch error formatters skip expensive `resolve_ty` +
    /// `format` diagnostic rendering and return lightweight `"Type mismatch"`.
    pub(in crate::compiler::unify) silent_mismatch_depth: usize,
}

impl Default for CheckLimits {
    fn default() -> Self {
        CheckLimits {
            unify_steps: 0,
            unify_depth: 0,
            infer_depth: 0,
            hybrid_backtrack_depth: 0,
            hybrid_subtype_depth: 0,
            hybrid_check_depth: 0,
            alias_depth: 0,
            resolve_type_budget: MAX_TYPE_EXPR_NODES,
            instantiate_node_budget: MAX_INSTANTIATE_NODES,
            record_default_const_budget: MAX_RECORD_DEFAULT_TOTAL_COST,
            record_default_fill_budget: MAX_RECORD_DEFAULT_FILL_COST,
            resolve_open_record_as_row: false,
            silent_mismatch_depth: 0,
        }
    }
}

/// Active lexical local-effect scope frame capturing both generative `EffectTag`s
/// declared in (or propagated into) this scope and the arena/mutation watermarks
/// needed to detect local effects escaping through mutated pre-existing outer
/// `TyVarId`s or `RowVarId`s.
#[derive(Debug, Clone)]
pub(in crate::compiler::unify) struct EffectScopeFrame {
    pub(in crate::compiler::unify) tags: Vec<EffectTag>,
    pub(in crate::compiler::unify) pre_ty_vars_len: usize,
    pub(in crate::compiler::unify) pre_row_vars_len: usize,
    pub(in crate::compiler::unify) pre_mut_ty_log_len: usize,
    pub(in crate::compiler::unify) pre_mut_row_log_len: usize,
    pub(in crate::compiler::unify) pre_payload_log_len: usize,
    pub(in crate::compiler::unify) pre_constraint_id: usize,
}

/// Generative algebraic effect state, aliases, scope escape stack, and Skolem levels.
#[derive(Debug, Clone)]
struct EffectCtx {
    next_effect_id: u64,
    /// When compiling a standalone module unit, its content-addressed [`ModuleId`]
    /// used to derive deterministic cross-module `EffectTag` IDs (`>= 1u64 << 63`)
    /// and tag exported `impl` origins for diamond deduplication.
    module_id: Option<ModuleId>,
    /// Monotonic per-module effect declaration index mixed with `module_id`.
    local_effect_counter: u64,
    /// Non-builtin `effect Name` handle signatures `(arg_ty, ret_ty, span)` keyed
    /// by generative `EffectTag` so residual unhandled host effects can be
    /// statically verified against `Host`'s registered `on_effect` types.
    effect_tag_handles: TrailMap<EffectTag, (Ty, Ty, crate::common::Span)>,
    /// When `true` (Pass 1 of union member matching), covariant effect subtyping
    /// rejects candidates that would mutate an open effect row to absorb extra tags.
    strict_effect_match: bool,
    /// Optional `(min_fresh_row_var_id, candidates)` collector active during
    /// call-argument subtyping (`arg_ty <: fn_arg`) so freshly instantiated
    /// open effect-row tails matched strictly against closed argument effect
    /// rows can be closed afterward when they occur only covariantly in `fn_ret`/`fn_eff`.
    closed_eff_candidates: Option<(usize, Vec<crate::common::RowVarId>)>,
    /// Active effect tags in scope keyed by effect name (for `can Eff` annotations).
    effect_tags_by_name: HashMap<String, EffectTag>,
    /// Polymorphic effect handle schemes keyed by generative `EffectTag` (e.g.
    /// `std.par`'s `Par-Map`) so every `handle` arm referencing that tag —
    /// whether directly, via a record field, or via a non-generalized binding —
    /// is unconditionally instantiated with rigid scoped Skolems.
    poly_effect_schemes: HashMap<EffectTag, Scheme>,
    /// Lexical scope level of each rigid `Ty::Skolem(id, _)` so outer-level
    /// unification variables can never capture or leak an inner arm's Skolem.
    skolem_levels: HashMap<u64, usize>,
    /// Lexical scope level of each rigid `RowVarState::SkolemField` so outer
    /// unification variables can never capture or leak an inner `impl` record row.
    skolem_row_levels: HashMap<RowVarId, usize>,
    /// Rigid dynamic-record row variables produced by narrowing `not Never`
    /// with `is-record` (guaranteed non-opaque `Data::Record` at runtime, so
    /// `record-to-map` lifts cleanly to `Map[String, not Never]` without
    /// allowing unchecked `.field` projection or nominal record coercion).
    dynamic_record_rows: HashSet<RowVarId>,
    /// Lexical scope level of each rigid `impl` effect-parameter `EffectTag` ID
    /// so outer bindings and effect rows can never capture an inner `impl` effect.
    skolem_effect_levels: HashMap<u64, usize>,
    /// Structural effect groups / aliases (`effect Net-IO = (Tcp-Open, ...)`).
    effect_aliases: HashMap<String, Vec<EffectTag>>,
    /// Stack of generative `EffectTag` frames owned by each active non-root scope,
    /// used to reject closure-private local effects that escape without their handle.
    effect_scope_stack: Vec<EffectScopeFrame>,
    /// Log of pre-existing outer `TyVarId`s mutated while at least one
    /// `effect_scope_stack` frame is active (cleared once back at root depth).
    mutated_ty_vars: Vec<TyVarId>,
    /// Log of pre-existing outer `RowVarId`s mutated while at least one
    /// `effect_scope_stack` frame is active (cleared once back at root depth).
    mutated_row_vars: Vec<RowVarId>,
    /// Log of dynamically-dispatched escape payloads (`raise`, `warn`,
    /// `k.restart`, `k.try-restart`, and instantiated/linked sink variables)
    /// observed while at least one `effect_scope_stack` frame is active.
    escape_payloads: Vec<EscapePayload>,
    /// Trail-aware set of `TyVarId`s (both unbound and linked, memoized in O(1))
    /// that flow into a dynamically-typed escape sink (`raise`, `warn`,
    /// `k.restart`, `k.try-restart`, or effectful trait methods).
    escape_sink_ty_vars: TrailMap<TyVarId, ()>,
    /// Trail-aware set of `RowVarId`s (effect and field rows, memoized in O(1))
    /// that flow into a dynamically-typed escape sink.
    escape_sink_row_vars: TrailMap<RowVarId, ()>,
    /// `true` when entering the top-level program block or a `mod { ... }` root block.
    in_root_block: bool,
}

impl Default for EffectCtx {
    fn default() -> Self {
        EffectCtx {
            next_effect_id: 100,
            module_id: None,
            local_effect_counter: 0,
            effect_tag_handles: TrailMap::new(),
            strict_effect_match: false,
            closed_eff_candidates: None,
            effect_tags_by_name: HashMap::new(),
            poly_effect_schemes: HashMap::new(),
            skolem_levels: HashMap::new(),
            skolem_row_levels: HashMap::new(),
            dynamic_record_rows: HashSet::new(),
            skolem_effect_levels: HashMap::new(),
            effect_aliases: HashMap::new(),
            effect_scope_stack: Vec::new(),
            mutated_ty_vars: Vec::new(),
            mutated_row_vars: Vec::new(),
            escape_payloads: Vec::new(),
            escape_sink_ty_vars: TrailMap::new(),
            escape_sink_row_vars: TrailMap::new(),
            in_root_block: true,
        }
    }
}

/// Undo entry restoring lexical declaration tables (`trait_defs`,
/// `backing_trait_defs`, `type_defs`, `canonical_type_defs`, `ctor_to_adt`,
/// `effect_aliases`, `effect_tags_by_name`) when leaving a nested scope or
/// rolling back a speculative trail.
#[derive(Debug, Clone)]
enum DeclUndoEntry {
    TraitDef(String, Option<TraitDef>),
    BackingTraitDef(String, Option<TraitDef>),
    TypeDef(String, Option<TypeDef>),
    TypeDefRebind(String, Option<TypeDef>),
    CanonicalTypeDef(String, Option<TypeDef>),
    CtorToAdt(String, Option<String>),
    EffectAlias(String, Option<Vec<EffectTag>>),
    EffectTagByName(String, Option<EffectTag>),
    LiveModNameOwner(String, Option<(UniqueSymbol, (usize, usize))>),
}

/// Tagged undo log record distinguishing lexical `with_decl_scope` declarations
/// (`owner_scope_depth: Some(depth)`), active `module do ... end` mutations
/// (`owner_mod_depth: Some(mod_depth)`), and root-level speculative trail
/// records (`None`, `None`).
#[derive(Debug, Clone)]
struct DeclUndoRecord {
    entry: DeclUndoEntry,
    owner_scope_depth: Option<usize>,
    owner_mod_depth: Option<usize>,
}

/// Watermark of an active lexical declaration scope or `module do ... end`
/// body used to enforce lexical isolation of local `impl` / `trait`
/// declarations across multi-frame constraint drains and probes.
#[derive(Debug, Clone, Copy)]
pub(super) struct ActiveDeclScope {
    pub(super) constraint_start_id: usize,
    pub(super) impls_len: usize,
}

/// Checkpoint saved when entering a nested lexical declaration scope.
#[derive(Debug, Clone, Copy)]
pub(in crate::compiler::unify) struct DeclScopeMark {
    undo_len: usize,
    impls_len: usize,
    constraint_start_id: usize,
    prev_scope_id: usize,
    live_mut_syms_len: usize,
    live_mod_syms_len: usize,
    active_decl_scopes_len: usize,
    prev_in_root_block: bool,
}

type VarianceTable = Arc<HashMap<String, Vec<hybrid::Variance>>>;

/// Pending boundary-contract metadata for a forward-referenced `mut` binding
/// whose declaring statement has not yet executed in Pass 2.
#[derive(Debug, Clone)]
pub(super) struct PendingForwardMutDecl {
    pub(super) decl_scope_key: (usize, usize),
    pub(super) anns: Vec<Spanned<crate::construct::tree::TypeExpr>>,
    /// Index in the declaring block of the latest statement before `decl_stmt`
    /// containing a `TypeDecl` or `TypeUse` that may declare, import, or shadow
    /// a type name appearing in `anns` (`Some(usize::MAX)` when such a
    /// declaration/import occurs inside the same nested statement before
    /// `decl_stmt`). Cleared to `None` once that statement completes in Pass 2.
    pub(super) blocked_until_stmt_idx: Option<usize>,
}

/// Lexical value/module/type environments, prelude authentication anchors, and
/// scoped type-annotation bindings.
#[derive(Debug, Clone)]
struct TypeEnv {
    /// Lexical type environment mapping hoisted `UniqueSymbol`s to polymorphic schemes.
    env: TrailMap<UniqueSymbol, Scheme>,
    /// Arbitrary-depth static export tables (schemes, traits, impls, types,
    /// contracts, and nested submodules) for statically known module bindings.
    modules: TrailMap<UniqueSymbol, Arc<ModuleExports>>,
    /// `std.map` nested-path combinator symbols (`1 = map-get-in`, `2 = map-assoc-in`,
    /// `3 = map-update-in`) for sound static nested-map peeling in `infer_call`.
    std_map_path_fns: HashMap<UniqueSymbol, u8>,
    /// Exact `UniqueSymbol` bound to prelude's `not` (authenticated via
    /// `Source::is_builtin_std()`), preventing user shadowing of `not` from
    /// inverting occurrence-typing narrowing.
    prelude_not_sym: Option<UniqueSymbol>,
    /// Exact `UniqueSymbol` bound to built-in `std` root module (`Source::is_builtin_std()`).
    std_root_sym: Option<UniqueSymbol>,
    /// Exact `UniqueSymbol`s aliased directly to built-in `std.map`.
    std_map_mod_syms: HashSet<UniqueSymbol>,
    /// Pointer address of the synthetic REPL session export record node
    /// (`compile_session_wrapper` Pass 2) whose direct symbol fields may
    /// reference `std.map` nested-path combinators for session persistence.
    session_export_record_ptr: Option<usize>,
    /// True only while evaluating direct symbol entries of the synthetic
    /// REPL session export record.
    allow_bare_std_map_path_sym: bool,
    /// Symbols explicitly declared mutable with `mut` (never generalized).
    mutable_symbols: HashSet<UniqueSymbol>,
    /// Stack of `(sym, deferred_closed)` `mut` symbols tracked for O(1)
    /// pre-scope snapshots during local effect escape checking. Entries whose
    /// declaring lexical scope has closed while still reaching an open
    /// unification variable are marked `deferred_closed = true` so enclosing
    /// scope exits keep them in O(1) without re-scanning their type graphs.
    live_mut_syms: Vec<(UniqueSymbol, bool)>,
    /// Human-readable source names for diagnostics.
    symbol_names: HashMap<UniqueSymbol, String>,
    /// Scoped type-variable bindings for inline annotations (e.g. `(x: a) -> x: a`).
    ann_var_scopes: Vec<HashMap<SharedSymbol, Ty>>,
    /// Scoped effect-row variable bindings for inline annotations (e.g. `(a -> b / e, [a]) -> [b] / e`).
    ann_eff_scopes: Vec<HashMap<SharedSymbol, RowVarId>>,
    /// WAM undo log for `ann_var_scopes` and `ann_eff_scopes` while `trail_depth > 0`.
    ann_scope_trail: Vec<AnnScopeUndoEntry>,
    /// Named algebraic data types and transparent type aliases declared via `type`
    /// keyed by lexical binding name in the active scope.
    type_defs: HashMap<String, TypeDef>,
    /// Deterministic provenance-qualified registry of every nominal `TypeDef`
    /// declared or imported during compilation (`qualified_name -> TypeDef`).
    canonical_type_defs: BTreeMap<String, TypeDef>,
    /// Active cycle-detection guard storing `qualified_name`s of nominal `record`
    /// declarations whose Variant A constant default field values are currently
    /// being validated and lowered.
    visiting_record_defaults: HashSet<String>,
    /// Monotonic epoch bumped on every mutation or rollback of `type_defs` or
    /// `canonical_type_defs` to invalidate `variance_cache`.
    variance_epoch: u64,
    /// Cached fixed-point parameter variance table keyed by `variance_epoch`.
    variance_cache: Option<(u64, VarianceTable)>,
    /// Provenance prefix stamped onto newly declared nominal types in the
    /// current module (`""` for built-in `prelude`/`std.*`, hex `ModuleId` for
    /// user file modules, `"root"` or `"<parent>.m<idx>"` for inline modules).
    module_provenance_prefix: String,
    /// Monotonic counter generating distinct provenance tags for inline `mod` blocks.
    next_local_mod_id: usize,
    /// Monotonic counter stamping each inline user `ModuleExports` with a unique
    /// `ModuleOrigin::LocalUser(id)` (starting at `1`).
    next_mod_export_id: u64,
    /// Monotonic counter generating globally disjoint top-level REPL type
    /// provenance tags (`root.t<N>`) across prompts.
    next_top_type_id: usize,
    /// `true` when checking a user REPL `Session` prompt so top-level `TypeDecl`s
    /// receive monotonic `root.t<N>` provenance (or reuse a pinned qname).
    session_top_type_mode: bool,
    /// `true` when checking any REPL `Session` prompt (including built-in
    /// `prelude`/`std.*`) so top-level contracted `TypeDecl`s and `impl`s
    /// capture their defining-site outer local type dependencies live.
    session_dep_capture_enabled: bool,
    /// Pinned `local_name -> canonical_qname` map consumed once by replayed
    /// active contracted `TypeDecl`s so their provenance never drifts across turns.
    pinned_type_qnames: HashMap<String, String>,
    /// Active outer local type-dependency capture frames pushed while checking
    /// top-level user contracted `TypeDecl`s and top-level user `impl` blocks.
    session_dep_capture_stack: Vec<SessionDepCaptureFrame>,
    /// Captured `(dep_local_state, overflowed)` for each top-level user
    /// contracted `TypeDecl` checked in Pass 2, keyed by canonical `qualified_name`.
    session_contract_deps: HashMap<String, CapturedSessionDeps>,
    /// Captured `(dep_local_state, overflowed)` for each top-level `impl`
    /// checked in Pass 2 (including replayed `__impl_hist_*` impls), keyed by
    /// `ImplDecl::dict_field_name`.
    session_impl_deps: HashMap<String, CapturedSessionDeps>,
    /// Captured `(dep_local_state, overflowed)` for each direct top-level
    /// constrained polymorphic function binding checked in session mode.
    pub(super) session_constrained_fn_deps: HashMap<UniqueSymbol, CapturedSessionDeps>,
    /// Pointer address of the currently executing direct root statement node
    /// (or the `Base::TypeUse` child of a direct root lowered `[TypeUse, Assign]`
    /// `use` block) inside the session root `Base::Block`.
    pub(super) session_direct_root_node_ptr: Option<usize>,
    /// Canonical `qualified_name`s introduced by non-direct `Base::TypeDecl` or
    /// `Base::TypeUse` expressions at session root declaration scope (such as
    /// `_ = do type Local = Int; () end`) that are not persisted across turns.
    pub(super) session_unpersisted_leaked_type_qnames: HashSet<String>,
    /// Local type name bindings (`local_name -> qname`) introduced by
    /// non-direct `Base::TypeDecl` or `Base::TypeUse` expressions at session
    /// root declaration scope (cleared if rebound by a direct root decl/use).
    pub(super) session_unpersisted_leaked_type_bindings: HashMap<String, String>,
    /// ADT constructor bindings (`ctor -> owner_qname`) introduced by
    /// non-direct `Base::TypeDecl` or `Base::TypeUse` expressions at session
    /// root declaration scope (cleared if rebound by a direct root decl/use).
    pub(super) session_unpersisted_leaked_ctors: HashMap<String, String>,
    /// Top-level `UniqueSymbol`s bound in the session root hoist scope so
    /// session dependency capture records every outer root symbol reference.
    session_root_syms: HashSet<UniqueSymbol>,
    /// Stack of `(bare_name, qualified_name)` pairs declared inside each active
    /// `module do ... end` body so opaque sealing covers every locally declared
    /// canonical type even when its bare name is later shadowed by another
    /// declaration or `use` import.
    local_declared_types_stack: Vec<Vec<(String, String)>>,
    /// Stack of trait names declared inside each active `module do ... end` body so
    /// shadowed or renamed `@pub` traits are exported accurately.
    local_declared_traits_stack: Vec<HashSet<String>>,
    /// Stack of trait names imported via `use` at top level of each active
    /// `module do ... end` body so `@pub` trait re-exports succeed even when
    /// duplicate-origin trait imports take the O(1) fast path.
    local_imported_traits_stack: Vec<HashSet<String>>,
    /// Stack of exact `(local_sym -> local_trait_name)` bindings imported via
    /// runtime module `use` destructuring at top level of each active
    /// `module do ... end` body so the dynamic-functor `sm.exports` fallback
    /// exports a trait only when its own symbol is exported (never when an
    /// unrelated runtime value or grammar shares the trait name).
    local_imported_trait_syms_stack: Vec<HashMap<UniqueSymbol, String>>,
    /// Reverse index from ADT constructor name (`"Leaf"`) to owning ADT (`"Tree"`).
    ctor_to_adt: HashMap<String, String>,
    /// Tracks boundary contracts attached to `mut` bindings so later `x := ...`
    /// mutations enforce the same contract as the initial declaration.
    mut_sym_contracts: TrailMap<UniqueSymbol, Vec<traits::ContractCheck>>,
    /// Tracks declaring statement metadata for forward-referenced `mut` bindings
    /// until their annotated type names are resolved in their declaring scope or
    /// their declaring statement executes in Pass 2.
    pending_forward_mut_decls: TrailMap<UniqueSymbol, PendingForwardMutDecl>,
    /// Tracks forward-referenced symbols whose declaring `Base::Assign` statement
    /// (identified by statement pointer) has not yet executed in Pass 2.
    uninitialized_forward_syms: TrailMap<UniqueSymbol, usize>,
    /// Maps a local `__contract_*` checker symbol destructured from a `use`
    /// import or declared locally back to its canonical
    /// `(qualified_name, ContractKind)` so enclosing and nested modules can
    /// forward private contracts cleanly.
    contract_sym_to_qname: TrailMap<UniqueSymbol, (String, ContractKind)>,
    /// Module-local `UniqueSymbol`s belonging to `module do ... end` scopes that
    /// have already exited; any `DictAccess` rooted at a symbol in this set is
    /// dead at runtime and must be rebound to a live outer `ModulePath`.
    dead_mod_syms: TrailMap<UniqueSymbol, ()>,
    /// Stack of local module `UniqueSymbol`s inserted into `modules` during
    /// nested lexical scopes so `pop_decl_scope` excludes scope-local modules
    /// from outer ADT handle-delivery visibility.
    live_mod_syms: Vec<UniqueSymbol>,
    /// Tracks the currently unshadowed lexical module binding
    /// `(mod_sym, (decl_scope_id, module_nesting_depth))` per source name so
    /// same-scope shadowing (`m = mod ...; m = 42`) retires the superseded
    /// module symbol into `dead_mod_syms`, undone automatically
    /// via `DeclUndoEntry::LiveModNameOwner` on scope/module/trail exit.
    live_mod_name_owner: HashMap<String, (UniqueSymbol, (usize, usize))>,
    /// Active nested lexical declaration scope depth (`0` at program root).
    /// Never zeroed while entering a `mod` body so inner speculative trails
    /// cannot clear enclosing `with_decl_scope` undo records.
    decl_scope_depth: usize,
    /// Stack of `decl_scope_depth` baselines recorded on entering each active
    /// `module do ... end` body (`local_decl_scope_depth() = decl_scope_depth - base`).
    module_decl_base_stack: Vec<usize>,
    /// Unique monotonic identifier of the active nested declaration scope (`0` at root).
    decl_scope_id: usize,
    /// Counter generating fresh `decl_scope_id`s so sibling nested scopes never
    /// collide on nominal type provenance.
    next_decl_scope_id: usize,
    /// Undo log restoring declaration table mutations upon leaving nested scopes
    /// or rolling back speculative trails.
    decl_undo_stack: Vec<DeclUndoRecord>,
    /// Active enclosing lexical declaration scopes and `module do ... end`
    /// bodies whose local `impl` / `trait` declarations must stay hidden from
    /// constraints originating outside them (`origin_id < constraint_start_id`).
    active_decl_scopes: Vec<ActiveDeclScope>,
    /// Secondary index mapping each shadowed/local trait name to the strictly
    /// ascending stack of `active_decl_scopes` indices that introduced a
    /// `TraitDef` or `BackingTraitDef` for that name, enabling O(1) blocked
    /// checks after binary search on `active_decl_scopes`.
    active_trait_shadows: HashMap<String, Vec<usize>>,
    /// Strictly ascending stack of `active_decl_scopes` indices that
    /// introduced any `TraitDef` or `BackingTraitDef`, enabling O(1)
    /// smartmatch blocked checks after binary search on `active_decl_scopes`.
    active_any_trait_shadows: Vec<usize>,
    /// Append-only log of `(scope_idx, trait_name)` entries pushed onto
    /// `active_trait_shadows`, enabling O(mutations) unwinding on scope exit
    /// and speculative trail rollback.
    active_trait_shadow_log: Vec<(usize, String)>,
}

/// Static trait/impl tables, wanted constraint stacks, and elaboration plan.
#[derive(Debug, Clone)]
struct TraitCtx {
    /// Declared static single-parameter traits keyed by trait name.
    trait_defs: HashMap<String, TraitDef>,
    /// Non-exported backing trait definitions imported solely for internal
    /// solver, generalizer, instantiator, and transitive re-export metadata.
    /// Surface `impl` declarations and surface trait constraints consult only
    /// `trait_defs` and never this table.
    backing_trait_defs: HashMap<String, TraitDef>,
    /// Maps a trait method's `UniqueSymbol` to `(trait_name, method_name)`.
    trait_method_syms: HashMap<UniqueSymbol, (String, String)>,
    /// In-scope static `impl` declarations (ordered lexically).
    impl_defs: Vec<Arc<ImplDef>>,
    /// Secondary index mapping `trait_name -> Vec<impl_idx>` (strictly ascending,
    /// kept in lockstep with `impl_defs` across push/truncate/split_off/rollback).
    impl_by_trait: HashMap<String, Vec<usize>>,
    /// Count of in-scope non-prelude canonical `impl Eq` definitions
    /// (`trait_name == "Eq" && has_canonical_eq_sig && !is_canonical_eq`),
    /// kept in lockstep with `impl_defs` across push/truncate/split_off so
    /// `find_overlapping_canonical_eq_impl_from` exits in `O(1)` when zero.
    custom_canonical_eq_count: usize,
    /// Indices into `impl_defs` that were imported at session root level via
    /// an unpersisted `use` statement or declared in a non-root `do ... end`.
    pub(super) session_use_impl_indices: HashSet<usize>,
    /// Generalized constrained binding symbols tainted at generalization time by
    /// an unpersisted session trait bound (captured immediately before any later
    /// `trait` declaration can shadow the trait name).
    pub(super) session_tainted_constrained_syms: HashSet<UniqueSymbol>,
    /// Per-module stack capturing `@pub use` re-exported impl dictionaries bound
    /// to local symbols even when the same-origin impl was already imported into
    /// `impl_defs` via a prior non-pub `use` or enclosing scope.
    reexported_impls_stack: Vec<Vec<Arc<ImplDef>>>,
    /// Local given dictionaries (from constrained `impl`s and `Trait a => ...`).
    given_dicts: Vec<GivenDict>,
    /// Enclosing `impl` blocks allowing zero-allocation direct recursive method calls.
    active_self_impls: Vec<ActiveSelfImpl>,
    /// Indices into `impl_defs` for `impl` blocks currently being type-checked
    /// (whose `has_escape_sink` has not yet been finalized across all methods).
    active_impl_indices: Vec<usize>,
    /// `given_dicts` start offset for each enclosing `impl` currently being
    /// type-checked, distinguishing this `impl`'s own sub-constraint givens
    /// from outer constrained-function givens.
    active_impl_given_start: Vec<usize>,
    /// Stack of unsolved wanted trait constraints per generalization scope.
    wanted_stack: Vec<Vec<WantedConstraint>>,
    /// Stack of deferred `lhs ~~ rhs` constraints aligned 1-to-1 with `wanted_stack`.
    smartmatch_stack: Vec<Vec<DeferredSmartMatch>>,
    /// Stack of deferred `target.index` tuple-projection constraints aligned 1-to-1 with `wanted_stack`.
    tuple_index_stack: Vec<Vec<DeferredTupleIndex>>,
    /// Trail-tracked IDs of `DeferredTupleIndex` entries solved while `trail_depth > 0`
    /// so speculative backtracking never mutates outer `tuple_index_stack` frames.
    solved_tuple_indices: TrailMap<usize, ()>,
    /// Undo trail for `trait_plan.smartmatch_sites` mutations during speculative backtracking.
    smartmatch_sites_trail: Vec<(crate::common::SpanKey, Option<DictExpr>)>,
    /// Undo trail for `trait_plan.eq_sites` mutations during speculative backtracking.
    eq_sites_trail: Vec<(crate::common::SpanKey, Option<DictExpr>)>,
    /// Undo trail for `trait_plan.record_default_sites` mutations during speculative backtracking.
    record_default_sites_trail: RecordDefaultSiteTrail,
    /// Optional detailed diagnostic hint recorded when structural `Eq` solving rejects a type.
    last_eq_rejection_hint: Option<String>,
    /// Next unique wanted-constraint ID for `DictExpr::Deferred`.
    next_constraint_id: usize,
    /// Next fresh synthetic `UniqueSymbol` ID for impl-local method bindings.
    next_synthetic_sym: usize,
    /// Monotonic origin ID assigned to each `TraitDef` declaration so identical
    /// re-imports skip cloning and undo-log writes in O(1).
    next_trait_origin_id: u64,
    /// Output compile-time dictionary elaboration plan consumed by `elaborate.rs`.
    trait_plan: TraitPlan,
}

impl TraitCtx {
    /// Looks up a canonical trait definition across surface `trait_defs` and
    /// private `backing_trait_defs` without borrowing sibling `Unifier`
    /// sub-contexts. Surface alias entries (`td.name != name`) are skipped so
    /// an imported alias never shadows the canonical backing `TraitDef`.
    #[inline]
    pub(in crate::compiler::unify) fn lookup_any(&self, name: &str) -> Option<&TraitDef> {
        self.trait_defs
            .get(name)
            .filter(|td| td.name == name)
            .or_else(|| self.backing_trait_defs.get(name))
    }
}

/// Canonical per-bound key `(trait_name, eq_sig_filter, ty_arity, has_eff_var)`
/// used to verify dictionary calling-convention consistency across Castagna
/// intersection arms (including nested intersections whose inner arms roll back
/// `scopes.env` before returning to an enclosing arm).
pub(super) type InterBoundKey = (String, crate::common::EqSigFilter, usize, bool);

/// Post-check lowering trackers (decimal defaulting, field-slot hints,
/// Castagna intersection arm diagnostics, and opt-in LSP side-table).
#[derive(Debug, Clone, Default)]
struct ElaborateTrackers {
    /// Tracks `(span_key, ty_var)` for bare `Lit::Decimal` literals so
    /// unconstrained fractionals default cleanly to `Rat` while float-constrained
    /// decimals lower to `Data::Float`.
    decimal_lit_vars: Vec<(crate::common::SpanKey, TyVarId)>,
    /// Tracks non-module `Base::Field(rec, field)` sites so closed/nominal
    /// records with `<= SMALL_RECORD_LIMIT` fields can emit guarded `FieldAt`.
    field_access_sites: Vec<(crate::common::SpanKey, Ty, String)>,
    /// Active Castagna function-intersection arm context for pinpointed diagnostics
    /// and per-arm match-branch skipping.
    intersection_arm_ctx: Option<IntersectionArmCtx>,
    /// Optional per-arm source spans from an outer `TypeExpr::Intersection`
    /// annotation, consumed when entering the annotated lambda so diagnostics
    /// can point directly at the violated signature arm.
    pending_inter_arm_spans: Option<Vec<crate::common::Span>>,
    /// Per-active-intersection-arm stack capturing `(sym, trait_bounds)` pairs
    /// propagated upward from completed nested intersections whose arms have
    /// already rolled back `scopes.env`.
    inter_arm_bound_syms_stack: Vec<Vec<(UniqueSymbol, Vec<InterBoundKey>)>>,
    /// Opt-in side-table collector enabled exclusively by editor/LSP inspection
    /// (`inspect`). Stored behind `Option<Box<_>>` (8 bytes) so normal
    /// compilation allocates zero side-table maps and stays stack-lean.
    side_table: Option<Box<RawSideTable>>,
}

/// Hindley-Milner + Rémy row + effect-row type checker and inference engine.
#[derive(Debug, Clone)]
pub struct Unifier {
    arena: InferArena,
    limits: CheckLimits,
    effects: EffectCtx,
    scopes: TypeEnv,
    traits: TraitCtx,
    trackers: ElaborateTrackers,
}

#[derive(Debug, Clone, Default)]
pub(super) struct RawSideTable {
    pub(super) expr_types: TrailMap<crate::common::SpanKey, Ty>,
    pub(super) field_resolutions: TrailMap<crate::common::SpanKey, RawFieldResolution>,
}

/// Resolution of a `Base::Field(recv, name)` expression recorded by [`Unifier`]
/// for editor/LSP hover and go-to-definition.
#[derive(Debug, Clone)]
pub(crate) enum FieldResolution {
    /// Static module field lookup (`m.export` or `a.b.export`).
    ModuleExport { field: String, scheme: Box<Scheme> },
    /// Structural or nominal record field projection (`rec.field`).
    RecordField { field: String, ty: Ty },
}

#[derive(Debug, Clone)]
pub(super) enum RawFieldResolution {
    ModuleExport { field: String, scheme: Box<Scheme> },
    RecordField { field: String, ty: Ty },
}

/// Opt-in side-table emitted by [`Unifier`] during document inspection,
/// providing resolved expression types (including occurrence-narrowed symbols)
/// and record/module field projections without re-running type inference.
#[derive(Debug, Clone, Default)]
pub(crate) struct TypedSideTable {
    pub expr_types: HashMap<crate::common::SpanKey, Ty>,
    pub field_resolutions: HashMap<crate::common::SpanKey, FieldResolution>,
}

/// Active Castagna function-intersection arm context carried while checking
/// each arm of `(A1 -> B1) & (A2 -> B2) & ...` so errors report the exact
/// failing arm signature, input slice, catch-all interception site, and
/// mismatching return expression.
#[derive(Debug, Clone)]
pub(super) struct IntersectionArmCtx {
    pub(super) arm_index: usize,
    pub(super) total_arms: usize,
    pub(super) arm_sig: Arc<str>,
    pub(super) arm_span: Option<crate::common::Span>,
    pub(super) param_name: Option<String>,
    pub(super) active_input: Option<Ty>,
    pub(super) catchall_pat_span: Option<crate::common::Span>,
}

/// Borrowed arguments passed to [`Unifier::pop_decl_scope`] to run local-effect
/// escape checking before declaration rollback and `live_mut_syms` pruning.
pub(in crate::compiler::unify) type LocalEffectCheck<'a> = (
    EffectScopeFrame,
    &'a Ty,
    &'a [&'a Ty],
    &'a [&'a EffectRow],
    &'a EffectRow,
    &'a Span,
);

impl Unifier {
    /// Runs `f` while `self.limits.silent_mismatch_depth` is incremented so
    /// speculative mismatch probes skip `resolve_ty` + diagnostic formatting
    /// while propagating complexity-limit errors, restoring the counter on
    /// both `Ok` and `Err`.
    #[inline]
    pub(in crate::compiler::unify) fn with_silent_mismatch<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.limits.silent_mismatch_depth += 1;
        let res = f(self);
        self.limits.silent_mismatch_depth -= 1;
        res
    }

    fn new(meta: &HoistMeta) -> Self {
        Unifier {
            arena: InferArena::default(),
            limits: CheckLimits::default(),
            effects: EffectCtx::default(),
            scopes: TypeEnv {
                env: TrailMap::new(),
                modules: TrailMap::new(),
                std_map_path_fns: HashMap::new(),
                prelude_not_sym: None,
                std_root_sym: None,
                std_map_mod_syms: HashSet::new(),
                session_export_record_ptr: None,
                allow_bare_std_map_path_sym: false,
                mutable_symbols: meta.mutable_symbols.clone(),
                live_mut_syms: Vec::new(),
                symbol_names: meta.symbol_names.clone(),
                ann_var_scopes: vec![HashMap::new()],
                ann_eff_scopes: vec![HashMap::new()],
                ann_scope_trail: Vec::new(),
                type_defs: HashMap::new(),
                canonical_type_defs: BTreeMap::new(),
                visiting_record_defaults: HashSet::new(),
                variance_epoch: 0,
                variance_cache: None,
                module_provenance_prefix: String::from("root"),
                next_local_mod_id: 0,
                next_mod_export_id: 1,
                next_top_type_id: 0,
                session_top_type_mode: false,
                session_dep_capture_enabled: false,
                pinned_type_qnames: HashMap::new(),
                session_dep_capture_stack: Vec::new(),
                session_contract_deps: HashMap::new(),
                session_impl_deps: HashMap::new(),
                session_constrained_fn_deps: HashMap::new(),
                session_direct_root_node_ptr: None,
                session_unpersisted_leaked_type_qnames: HashSet::new(),
                session_unpersisted_leaked_type_bindings: HashMap::new(),
                session_unpersisted_leaked_ctors: HashMap::new(),
                session_root_syms: HashSet::new(),
                local_declared_types_stack: Vec::new(),
                local_declared_traits_stack: Vec::new(),
                local_imported_traits_stack: Vec::new(),
                local_imported_trait_syms_stack: Vec::new(),
                ctor_to_adt: HashMap::new(),
                mut_sym_contracts: TrailMap::new(),
                pending_forward_mut_decls: TrailMap::new(),
                uninitialized_forward_syms: TrailMap::new(),
                contract_sym_to_qname: TrailMap::new(),
                dead_mod_syms: TrailMap::new(),
                live_mod_syms: Vec::new(),
                live_mod_name_owner: HashMap::new(),
                decl_scope_depth: 0,
                module_decl_base_stack: Vec::new(),
                decl_scope_id: 0,
                next_decl_scope_id: 0,
                decl_undo_stack: Vec::new(),
                active_decl_scopes: Vec::new(),
                active_trait_shadows: HashMap::new(),
                active_any_trait_shadows: Vec::new(),
                active_trait_shadow_log: Vec::new(),
            },
            traits: TraitCtx {
                trait_defs: HashMap::new(),
                backing_trait_defs: HashMap::new(),
                trait_method_syms: HashMap::new(),
                impl_defs: Vec::new(),
                impl_by_trait: HashMap::new(),
                custom_canonical_eq_count: 0,
                session_use_impl_indices: HashSet::new(),
                session_tainted_constrained_syms: HashSet::new(),
                reexported_impls_stack: Vec::new(),
                given_dicts: Vec::new(),
                active_self_impls: Vec::new(),
                active_impl_indices: Vec::new(),
                active_impl_given_start: Vec::new(),
                wanted_stack: vec![Vec::new()],
                smartmatch_stack: vec![Vec::new()],
                tuple_index_stack: vec![Vec::new()],
                solved_tuple_indices: TrailMap::new(),
                smartmatch_sites_trail: Vec::new(),
                eq_sites_trail: Vec::new(),
                record_default_sites_trail: Vec::new(),
                last_eq_rejection_hint: None,
                next_constraint_id: 0,
                next_synthetic_sym: meta.next_unique_id + 1,
                next_trait_origin_id: 1,
                trait_plan: TraitPlan::default(),
            },
            trackers: ElaborateTrackers::default(),
        }
    }

    /// Active nested lexical declaration depth relative to the innermost
    /// enclosing `module do ... end` body (`0` at program root or module root).
    #[inline]
    pub(in crate::compiler::unify) fn local_decl_scope_depth(&self) -> usize {
        self.scopes
            .decl_scope_depth
            .saturating_sub(self.scopes.module_decl_base_stack.last().copied().unwrap_or(0))
    }

    #[inline]
    pub(in crate::compiler::unify) fn is_session_root_level(&self) -> bool {
        self.scopes.session_dep_capture_enabled
            && self.local_decl_scope_depth() == 0
            && self.scopes.module_decl_base_stack.is_empty()
            && self.effects.effect_scope_stack.is_empty()
    }

    /// Returns `true` when declarations/imports install into the session root
    /// declaration scope (including `Base::Block` wrappers such as `[TypeUse, Assign]`
    /// lowered from `use`, which push an effect scope without pushing a lexical
    /// declaration scope).
    #[inline]
    pub(in crate::compiler::unify) fn is_session_root_decl_scope(&self) -> bool {
        self.scopes.session_dep_capture_enabled
            && self.local_decl_scope_depth() == 0
            && self.scopes.module_decl_base_stack.is_empty()
    }

    #[inline]
    pub(in crate::compiler::unify) fn push_session_dep_capture(
        &mut self,
        self_name: Option<String>,
        self_qname: Option<String>,
    ) {
        self.scopes
            .session_dep_capture_stack
            .push(SessionDepCaptureFrame {
                self_name,
                self_qname,
                deps: BTreeMap::new(),
                ctor_deps: BTreeMap::new(),
                canonical_deps: BTreeMap::new(),
                referenced_syms: BTreeSet::new(),
                referenced_builtins: BTreeSet::new(),
                locally_declared: HashMap::new(),
                locally_declared_ctors: HashMap::new(),
                locally_declared_effect_aliases: HashMap::new(),
                locally_declared_qnames: HashSet::new(),
                start_next_mod_export_id: self.scopes.next_mod_export_id,
                start_next_effect_id: self.effects.next_effect_id,
                start_next_ty_var_id: self.arena.ty_vars.len(),
                start_next_row_var_id: self.arena.row_vars.len(),
                overflowed: false,
            });
    }

    #[inline]
    pub(in crate::compiler::unify) fn pop_session_dep_capture(
        &mut self,
    ) -> Option<SessionDepCaptureFrame> {
        let mut frame = self.scopes.session_dep_capture_stack.pop()?;
        if !frame.overflowed
            && (!self.scopes.session_unpersisted_leaked_type_qnames.is_empty()
                || !self.scopes.session_unpersisted_leaked_type_bindings.is_empty()
                || !self.scopes.session_unpersisted_leaked_ctors.is_empty())
        {
            let hits_leaked = frame.deps.iter().any(|(local_name, (qname, _))| {
                self.scopes
                    .session_unpersisted_leaked_type_qnames
                    .contains(qname)
                    || self
                        .scopes
                        .session_unpersisted_leaked_type_bindings
                        .get(local_name)
                        == Some(qname)
            }) || frame.ctor_deps.iter().any(|(ctor, owner_qname)| {
                self.scopes
                    .session_unpersisted_leaked_type_qnames
                    .contains(owner_qname)
                    || self.scopes.session_unpersisted_leaked_ctors.get(ctor) == Some(owner_qname)
            }) || frame.canonical_deps.keys().any(|qname| {
                self.scopes
                    .session_unpersisted_leaked_type_qnames
                    .contains(qname)
            });
            if hits_leaked {
                frame.overflowed = true;
            }
        }
        Some(frame)
    }

    #[inline]
    pub(in crate::compiler::unify) fn is_lowered_use_block(stmts: &[Spanned<SST>]) -> bool {
        use crate::construct::tree::Base;
        if stmts.len() != 2
            || stmts[0].span != stmts[1].span
            || stmts[0].span.key() != stmts[1].span.key()
        {
            return false;
        }
        let SST::Base(Base::TypeUse(tu)) = &stmts[0].item else {
            return false;
        };
        let SST::Base(Base::Assign(pat, rhs)) = &stmts[1].item else {
            return false;
        };
        if !matches!(
            &pat.item,
            Pattern::Record {
                name: None,
                open: true,
                ..
            }
        ) {
            return false;
        }
        match (
            Self::extract_module_path(&tu.0.item),
            Self::extract_module_path(&rhs.item),
        ) {
            (Some(tu_path), Some(rhs_path)) => tu_path == rhs_path,
            _ => false,
        }
    }

    pub(in crate::compiler::unify) fn record_session_root_type_decl_binding(
        &mut self,
        local_name: &str,
        is_direct_root_stmt: bool,
    ) {
        if is_direct_root_stmt {
            self.scopes
                .session_unpersisted_leaked_type_bindings
                .remove(local_name);
            if let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(local_name) {
                for ctor in &adt.ctor_order {
                    self.scopes.session_unpersisted_leaked_ctors.remove(ctor);
                }
            }
        } else {
            if let Some(def) = self.scopes.type_defs.get(local_name) {
                let qname = def.qualified_name().to_string();
                self.scopes
                    .session_unpersisted_leaked_type_qnames
                    .insert(qname.clone());
                self.scopes
                    .session_unpersisted_leaked_type_bindings
                    .insert(local_name.to_string(), qname.clone());
                if let TypeDef::Adt(adt) = def {
                    for ctor in &adt.ctor_order {
                        self.scopes
                            .session_unpersisted_leaked_ctors
                            .insert(ctor.clone(), qname.clone());
                    }
                }
            }
            if !self.scopes.session_dep_capture_stack.is_empty() {
                self.mark_session_dep_capture_overflow();
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn mark_session_dep_capture_overflow(&mut self) {
        for frame in &mut self.scopes.session_dep_capture_stack {
            frame.overflowed = true;
        }
    }

    #[inline]
    fn is_custom_canonical_eq(imp: &ImplDef) -> bool {
        imp.trait_name == "Eq" && imp.has_canonical_eq_sig && !imp.is_canonical_eq
    }

    #[inline]
    pub(in crate::compiler::unify) fn push_impl_def(&mut self, imp: Arc<ImplDef>) -> usize {
        let idx = self.traits.impl_defs.len();
        if Self::is_custom_canonical_eq(&imp) {
            self.traits.custom_canonical_eq_count += 1;
        }
        self.traits
            .impl_by_trait
            .entry(imp.trait_name.clone())
            .or_default()
            .push(idx);
        self.traits.impl_defs.push(imp);
        idx
    }

    #[inline]
    pub(in crate::compiler::unify) fn truncate_impl_defs(&mut self, len: usize) {
        while self.traits.impl_defs.len() > len {
            let removed_idx = self.traits.impl_defs.len() - 1;
            let removed = self.traits.impl_defs.pop().unwrap();
            if Self::is_custom_canonical_eq(&removed) {
                debug_assert!(self.traits.custom_canonical_eq_count > 0);
                self.traits.custom_canonical_eq_count =
                    self.traits.custom_canonical_eq_count.saturating_sub(1);
            }
            if let Some(bucket) = self.traits.impl_by_trait.get_mut(&removed.trait_name) {
                let popped = bucket.pop();
                debug_assert_eq!(popped, Some(removed_idx));
                if bucket.is_empty() {
                    self.traits.impl_by_trait.remove(&removed.trait_name);
                }
            }
        }
        if !self.traits.session_use_impl_indices.is_empty() {
            self.traits
                .session_use_impl_indices
                .retain(|&idx| idx < len);
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn split_off_impl_defs(&mut self, len: usize) -> Vec<Arc<ImplDef>> {
        let popped = self.traits.impl_defs.split_off(len);
        for (offset, imp) in popped.iter().enumerate().rev() {
            let removed_idx = len + offset;
            if Self::is_custom_canonical_eq(imp) {
                debug_assert!(self.traits.custom_canonical_eq_count > 0);
                self.traits.custom_canonical_eq_count =
                    self.traits.custom_canonical_eq_count.saturating_sub(1);
            }
            if let Some(bucket) = self.traits.impl_by_trait.get_mut(&imp.trait_name) {
                let popped_idx = bucket.pop();
                debug_assert_eq!(popped_idx, Some(removed_idx));
                if bucket.is_empty() {
                    self.traits.impl_by_trait.remove(&imp.trait_name);
                }
            }
        }
        if !self.traits.session_use_impl_indices.is_empty() {
            self.traits
                .session_use_impl_indices
                .retain(|&idx| idx < len);
        }
        popped
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_sym_ref(&mut self, sym: UniqueSymbol) {
        if self.scopes.session_dep_capture_stack.is_empty()
            || !self.scopes.session_root_syms.contains(&sym)
        {
            return;
        }
        Self::record_session_sym_ref_slow(&mut self.scopes.session_dep_capture_stack, sym);
        if let Some(captured) = self.scopes.session_constrained_fn_deps.get(&sym) {
            Self::record_session_captured_deps_on(
                &mut self.scopes.session_dep_capture_stack,
                captured,
            );
        }
    }

    #[inline(never)]
    fn record_session_sym_ref_slow(stack: &mut [SessionDepCaptureFrame], sym: UniqueSymbol) {
        for frame in stack.iter_mut() {
            if frame.overflowed || frame.referenced_syms.contains(&sym) {
                continue;
            }
            if frame.referenced_syms.len() >= MAX_SESSION_IMPORTED_TYPES {
                frame.overflowed = true;
            } else {
                frame.referenced_syms.insert(sym);
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_builtin_ref(&mut self, name: &'static str) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        Self::record_session_builtin_ref_slow(&mut self.scopes.session_dep_capture_stack, name);
    }

    #[inline(never)]
    fn record_session_builtin_ref_slow(
        stack: &mut [SessionDepCaptureFrame],
        name: &'static str,
    ) {
        for frame in stack.iter_mut() {
            if frame.overflowed || frame.referenced_builtins.contains(name) {
                continue;
            }
            if frame.referenced_builtins.len() >= MAX_SESSION_IMPORTED_TYPES {
                frame.overflowed = true;
            } else {
                frame.referenced_builtins.insert(name);
            }
        }
    }

    pub(in crate::compiler::unify) fn record_session_captured_deps_on(
        stack: &mut [SessionDepCaptureFrame],
        captured: &CapturedSessionDeps,
    ) {
        if stack.is_empty() {
            return;
        }
        for frame in stack.iter_mut() {
            if frame.overflowed {
                continue;
            }
            if captured.overflowed {
                frame.overflowed = true;
                continue;
            }
            for (local_name, (qname, is_sealed)) in &captured.deps {
                if frame.self_name.as_deref() == Some(local_name.as_str()) {
                    if frame.self_qname.as_deref() != Some(qname.as_str()) {
                        frame.overflowed = true;
                        break;
                    }
                    continue;
                }
                if let Some((existing_qname, existing_sealed)) = frame.deps.get(local_name) {
                    if existing_qname != qname || existing_sealed != is_sealed {
                        frame.overflowed = true;
                        break;
                    }
                    continue;
                }
                if frame.deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                    break;
                }
                frame
                    .deps
                    .insert(local_name.clone(), (qname.clone(), *is_sealed));
            }
            if frame.overflowed {
                continue;
            }
            for (ctor, owner_qname) in &captured.ctor_deps {
                if let Some(existing_owner) = frame.ctor_deps.get(ctor) {
                    if existing_owner != owner_qname {
                        frame.overflowed = true;
                        break;
                    }
                    continue;
                }
                if frame.ctor_deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                    break;
                }
                frame
                    .ctor_deps
                    .insert(ctor.clone(), owner_qname.clone());
            }
            if frame.overflowed {
                continue;
            }
            for (qname, is_sealed) in &captured.canonical_deps {
                if frame.self_qname.as_deref() == Some(qname.as_str()) {
                    continue;
                }
                if let Some(existing_sealed) = frame.canonical_deps.get(qname) {
                    if existing_sealed != is_sealed {
                        frame.overflowed = true;
                        break;
                    }
                    continue;
                }
                if frame.canonical_deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                    break;
                }
                frame.canonical_deps.insert(qname.clone(), *is_sealed);
            }
            if frame.overflowed {
                continue;
            }
            for &sym in &captured.referenced_syms {
                if frame.referenced_syms.contains(&sym) {
                    continue;
                }
                if frame.referenced_syms.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                    break;
                }
                frame.referenced_syms.insert(sym);
            }
            if frame.overflowed {
                continue;
            }
            for &bname in &captured.referenced_builtins {
                if frame.referenced_builtins.contains(bname) {
                    continue;
                }
                if frame.referenced_builtins.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                    break;
                }
                frame.referenced_builtins.insert(bname);
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_dep_lookup_on(
        stack: &mut [SessionDepCaptureFrame],
        local_name: &str,
        def: &TypeDef,
    ) {
        if stack.is_empty() {
            return;
        }
        Self::record_session_dep_lookup_slow(stack, local_name, def);
    }

    #[inline(never)]
    fn record_session_dep_lookup_slow(
        stack: &mut [SessionDepCaptureFrame],
        local_name: &str,
        def: &TypeDef,
    ) {
        if crate::common::is_reserved_builtin_type_name(local_name) {
            return;
        }
        let qname = def.qualified_name();
        if is_sentinel_or_reserved_qname(qname) {
            return;
        }
        let is_sealed = type_def_is_sealed(def);
        for frame in stack.iter_mut() {
            if frame.self_name.as_deref() == Some(local_name)
                || frame.locally_declared.contains_key(local_name)
            {
                continue;
            }
            if !frame.deps.contains_key(local_name) {
                if frame.deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                } else {
                    frame
                        .deps
                        .insert(local_name.to_string(), (qname.to_string(), is_sealed));
                }
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_ctor_dep_lookup_on(
        stack: &mut [SessionDepCaptureFrame],
        ctor: &str,
        owner_def: &TypeDef,
    ) {
        if stack.is_empty() {
            return;
        }
        Self::record_session_ctor_dep_lookup_slow(stack, ctor, owner_def);
    }

    #[inline(never)]
    fn record_session_ctor_dep_lookup_slow(
        stack: &mut [SessionDepCaptureFrame],
        ctor: &str,
        owner_def: &TypeDef,
    ) {
        let qname = owner_def.qualified_name();
        if is_sentinel_or_reserved_qname(qname) {
            return;
        }
        for frame in stack.iter_mut() {
            if frame.locally_declared_ctors.contains_key(ctor) {
                continue;
            }
            if !frame.ctor_deps.contains_key(ctor) {
                if frame.ctor_deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                } else {
                    frame.ctor_deps.insert(ctor.to_string(), qname.to_string());
                }
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_canonical_dep_lookup_on(
        stack: &mut [SessionDepCaptureFrame],
        def: &TypeDef,
    ) {
        if stack.is_empty() {
            return;
        }
        Self::record_session_canonical_dep_qname_slow(
            stack,
            def.qualified_name(),
            type_def_is_sealed(def),
        );
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_canonical_dep_qname_on(
        stack: &mut [SessionDepCaptureFrame],
        qname: &str,
        is_sealed: bool,
    ) {
        if stack.is_empty() {
            return;
        }
        Self::record_session_canonical_dep_qname_slow(stack, qname, is_sealed);
    }

    #[inline(never)]
    fn record_session_canonical_dep_qname_slow(
        stack: &mut [SessionDepCaptureFrame],
        qname: &str,
        is_sealed: bool,
    ) {
        if !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
            || is_sentinel_or_reserved_qname(qname)
        {
            return;
        }
        for frame in stack.iter_mut() {
            if frame.self_qname.as_deref() == Some(qname)
                || frame.locally_declared_qnames.contains(qname)
            {
                continue;
            }
            if !frame.canonical_deps.contains_key(qname) {
                if frame.canonical_deps.len() >= MAX_SESSION_IMPORTED_TYPES {
                    frame.overflowed = true;
                } else {
                    frame.canonical_deps.insert(qname.to_string(), is_sealed);
                }
            }
        }
    }

    #[inline]
    fn record_session_effect_tag_id_on(stack: &mut [SessionDepCaptureFrame], tag_id: u64) {
        if !stack.is_empty() && tag_id >= 100 {
            for frame in stack.iter_mut() {
                if tag_id < frame.start_next_effect_id {
                    frame.overflowed = true;
                }
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_effect_tag_lookup(&mut self, tag: &EffectTag) {
        Self::record_session_effect_tag_id_on(
            &mut self.scopes.session_dep_capture_stack,
            tag.id,
        );
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_effect_alias_lookup(&mut self, name: &str) {
        if !self.scopes.session_dep_capture_stack.is_empty() {
            for frame in &mut self.scopes.session_dep_capture_stack {
                if !frame.locally_declared_effect_aliases.contains_key(name) {
                    frame.overflowed = true;
                }
            }
        }
    }

    pub(in crate::compiler::unify) fn record_session_effect_names(&mut self, names: &[String]) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        for name in names {
            if let Some(tag) = self.effects.effect_tags_by_name.get(name) {
                Self::record_session_effect_tag_id_on(
                    &mut self.scopes.session_dep_capture_stack,
                    tag.id,
                );
            } else if let Some(expanded) = self.effects.effect_aliases.get(name) {
                for frame in &mut self.scopes.session_dep_capture_stack {
                    if !frame.locally_declared_effect_aliases.contains_key(name) {
                        frame.overflowed = true;
                    }
                }
                for tag in expanded {
                    Self::record_session_effect_tag_id_on(
                        &mut self.scopes.session_dep_capture_stack,
                        tag.id,
                    );
                }
            }
        }
    }

    /// Allocates a fresh `ModuleOrigin::LocalUser(id)` stamp for user-owned
    /// module bindings and inline `mod` blocks.
    #[inline]
    pub(in crate::compiler::unify) fn alloc_local_mod_export_id(&mut self) -> u64 {
        let id = self.scopes.next_mod_export_id;
        self.scopes.next_mod_export_id = id.saturating_add(1);
        id
    }

    /// Retags a [`ModuleExports`] bound into a non-builtin user variable or
    /// stored as a nested submodule of a non-builtin user module so built-in
    /// `std` / `std.*` aliases never retain [`ModuleOrigin::BuiltinOrEnv`].
    ///
    /// When `parent_origin` identifies an older outer user module
    /// (`PersistedUser` or `LocalUser(pid)`), nested submodules extracted from
    /// that user alias inherit the older user origin so they cannot bypass an
    /// active capture frame's `start_next_mod_export_id` watermark.
    pub(in crate::compiler::unify) fn retag_user_module_origin(
        &mut self,
        exports: Arc<ModuleExports>,
        parent_origin: Option<ModuleOrigin>,
    ) -> Arc<ModuleExports> {
        let target_origin = match (exports.origin, parent_origin) {
            (ModuleOrigin::BuiltinOrEnv, Some(ModuleOrigin::PersistedUser)) => {
                Some(ModuleOrigin::PersistedUser)
            }
            (ModuleOrigin::BuiltinOrEnv, Some(ModuleOrigin::LocalUser(pid))) => {
                Some(ModuleOrigin::LocalUser(pid))
            }
            (ModuleOrigin::BuiltinOrEnv, _) => {
                Some(ModuleOrigin::LocalUser(self.alloc_local_mod_export_id()))
            }
            (ModuleOrigin::LocalUser(_), Some(ModuleOrigin::PersistedUser)) => {
                Some(ModuleOrigin::PersistedUser)
            }
            (ModuleOrigin::LocalUser(eid), Some(ModuleOrigin::LocalUser(pid))) if pid < eid => {
                Some(ModuleOrigin::LocalUser(pid))
            }
            _ => None,
        };
        match target_origin {
            Some(new_origin) => Arc::new(ModuleExports {
                data: Arc::clone(&exports.data),
                origin: new_origin,
            }),
            None => exports,
        }
    }

    /// Returns the oldest non-builtin [`ModuleOrigin`] encountered along
    /// `mod_expr`'s module projection path (`root`, `root.a`, ...), preferring
    /// `PersistedUser` over `LocalUser` and smaller `LocalUser` IDs over larger
    /// ones.
    pub(in crate::compiler::unify) fn oldest_module_path_origin(
        &self,
        mod_expr: &Spanned<SST>,
    ) -> Option<ModuleOrigin> {
        let (root_sym, segs) = Self::extract_module_path(&mod_expr.item)?;
        let mut cur = self.scopes.modules.get(&root_sym)?;
        let mut oldest: Option<ModuleOrigin> = None;
        let mut consider = |origin: ModuleOrigin| match (oldest, origin) {
            (_, ModuleOrigin::BuiltinOrEnv) => {}
            (_, ModuleOrigin::PersistedUser) => oldest = Some(ModuleOrigin::PersistedUser),
            (Some(ModuleOrigin::PersistedUser), ModuleOrigin::LocalUser(_)) => {}
            (Some(ModuleOrigin::LocalUser(cur_id)), ModuleOrigin::LocalUser(id)) => {
                if id < cur_id {
                    oldest = Some(ModuleOrigin::LocalUser(id));
                }
            }
            (None | Some(ModuleOrigin::BuiltinOrEnv), ModuleOrigin::LocalUser(id)) => {
                oldest = Some(ModuleOrigin::LocalUser(id));
            }
        };
        consider(cur.origin);
        for seg in &segs {
            cur = match cur.nested.get(seg) {
                Some(next) => next,
                None => break,
            };
            consider(cur.origin);
        }
        oldest
    }

    /// Records an outer user-module dependency for every module segment along
    /// `mod_expr`'s projection path (`root`, `root.a`, ...) so accessing a
    /// nested submodule through a user-owned root or intermediate module always
    /// observes their origins.
    pub(in crate::compiler::unify) fn record_outer_user_module_path_use(
        &mut self,
        mod_expr: &Spanned<SST>,
    ) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        let Some((root_sym, segs)) = Self::extract_module_path(&mod_expr.item) else {
            return;
        };
        let mut cur = match self.scopes.modules.get(&root_sym) {
            Some(m) => m.clone(),
            None => return,
        };
        self.record_outer_user_module_use(&cur);
        for seg in &segs {
            let Some(next) = cur.nested.get(seg).cloned() else {
                break;
            };
            self.record_outer_user_module_use(&next);
            cur = next;
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_outer_user_module_use(
        &mut self,
        exports: &ModuleExports,
    ) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        match exports.origin {
            ModuleOrigin::BuiltinOrEnv => {}
            ModuleOrigin::PersistedUser => {
                for frame in &mut self.scopes.session_dep_capture_stack {
                    frame.overflowed = true;
                }
            }
            ModuleOrigin::LocalUser(id) => {
                for frame in &mut self.scopes.session_dep_capture_stack {
                    if id < frame.start_next_mod_export_id {
                        frame.overflowed = true;
                    }
                }
            }
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn record_session_ty_deps(&mut self, root_ty: &Ty) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        Self::record_session_ty_deps_slow(
            &self.arena,
            &self.scopes.canonical_type_defs,
            &mut self.scopes.session_dep_capture_stack,
            root_ty,
        );
    }

    #[inline(never)]
    fn record_session_ty_deps_slow<'a>(
        arena: &'a InferArena,
        canonical_type_defs: &'a BTreeMap<String, TypeDef>,
        stack: &mut [SessionDepCaptureFrame],
        root_ty: &'a Ty,
    ) {
        const MAX_STEPS: usize = 4096;
        let mut steps = 0usize;
        let mut ty_stack: Vec<&'a Ty> = vec![root_ty];
        let mut visited_vars: HashSet<TyVarId> = HashSet::new();
        let mut visited_rows: HashSet<RowVarId> = HashSet::new();
        let mut visited_named: HashSet<&'a str> = HashSet::new();

        macro_rules! mark_overflow_and_return {
            () => {{
                for frame in stack.iter_mut() {
                    frame.overflowed = true;
                }
                return;
            }};
        }

        while let Some(cur) = ty_stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_STEPS {
                mark_overflow_and_return!();
            }
            match cur {
                Ty::Var(id) => {
                    if visited_vars.insert(*id) {
                        match arena.ty_vars.get(id.0) {
                            Some(TyVarState::Link(next)) => {
                                ty_stack.push(next);
                            }
                            Some(TyVarState::Unbound { record, .. }) => {
                                for frame in stack.iter_mut() {
                                    if id.0 < frame.start_next_ty_var_id {
                                        frame.overflowed = true;
                                    }
                                }
                                if let Some(rc) = record.as_ref() {
                                    let next_steps = steps.saturating_add(rc.fields.len());
                                    if next_steps > MAX_STEPS {
                                        mark_overflow_and_return!();
                                    }
                                    for fty in rc.fields.values() {
                                        ty_stack.push(fty);
                                    }
                                    if let Some(hty) = rc.homogeneous.as_ref() {
                                        ty_stack.push(hty);
                                    }
                                }
                            }
                            None => {}
                        }
                    }
                }
                Ty::EffectHandle { tag, arg, ret } => {
                    Self::record_session_effect_tag_id_on(stack, tag.id);
                    ty_stack.push(arg);
                    ty_stack.push(ret);
                }
                Ty::Function { arg, ret, effect } => {
                    ty_stack.push(arg);
                    ty_stack.push(ret);
                    let mut er = effect;
                    loop {
                        steps = steps.saturating_add(1);
                        if steps > MAX_STEPS {
                            mark_overflow_and_return!();
                        }
                        match er {
                            EffectRow::Empty => break,
                            EffectRow::Extend { tag, tail } => {
                                Self::record_session_effect_tag_id_on(stack, tag.id);
                                er = tail;
                            }
                            EffectRow::Var(rv) => {
                                if !visited_rows.insert(*rv) {
                                    break;
                                }
                                match arena.row_vars.get(rv.0) {
                                    Some(RowVarState::LinkEffect(next)) => er = next,
                                    Some(RowVarState::UnboundEffect { .. }) => {
                                        for frame in stack.iter_mut() {
                                            if rv.0 < frame.start_next_row_var_id {
                                                frame.overflowed = true;
                                            }
                                        }
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
                }
                Ty::Named(qname, args) => {
                    if qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
                        && visited_named.insert(qname.as_str())
                    {
                        if let Some(def) = canonical_type_defs.get(qname) {
                            Self::record_session_canonical_dep_lookup_on(stack, def);
                        }
                    }
                    let next_steps = steps.saturating_add(args.len());
                    if next_steps > MAX_STEPS {
                        mark_overflow_and_return!();
                    }
                    for a in args {
                        ty_stack.push(a);
                    }
                }
                Ty::List(inner) | Ty::Set(inner) | Ty::Neg(inner) => {
                    ty_stack.push(inner);
                }
                Ty::Map(k, v) => {
                    ty_stack.push(k);
                    ty_stack.push(v);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    let next_steps = steps.saturating_add(xs.len());
                    if next_steps > MAX_STEPS {
                        mark_overflow_and_return!();
                    }
                    for x in xs {
                        ty_stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut fr = row;
                    loop {
                        steps = steps.saturating_add(1);
                        if steps > MAX_STEPS {
                            mark_overflow_and_return!();
                        }
                        match fr {
                            FieldRow::Empty => break,
                            FieldRow::Extend { ty, tail, .. } => {
                                ty_stack.push(ty);
                                fr = tail;
                            }
                            FieldRow::Var(rv) => {
                                if !visited_rows.insert(*rv) {
                                    break;
                                }
                                match arena.row_vars.get(rv.0) {
                                    Some(RowVarState::LinkField(next)) => fr = next,
                                    Some(RowVarState::UnboundField { homogeneous, .. }) => {
                                        for frame in stack.iter_mut() {
                                            if rv.0 < frame.start_next_row_var_id {
                                                frame.overflowed = true;
                                            }
                                        }
                                        if let Some(hty) = homogeneous.as_ref() {
                                            ty_stack.push(hty);
                                        }
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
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
                | Ty::Skolem(_, _) => {}
                _ => mark_overflow_and_return!(),
            }
        }
    }

    #[inline]
    fn record_decl_undo(&mut self, entry: DeclUndoEntry) {
        let owner_scope_depth =
            (self.local_decl_scope_depth() > 0).then_some(self.scopes.decl_scope_depth);
        let owner_mod_depth = (!self.scopes.module_decl_base_stack.is_empty())
            .then_some(self.scopes.module_decl_base_stack.len());
        if owner_scope_depth.is_some() || owner_mod_depth.is_some() || self.arena.trail_depth > 0 {
            if !self.scopes.session_dep_capture_stack.is_empty()
                && (owner_scope_depth.is_some() || owner_mod_depth.is_some())
            {
                match &entry {
                    DeclUndoEntry::TypeDef(name, _) => {
                        for frame in &mut self.scopes.session_dep_capture_stack {
                            *frame.locally_declared.entry(name.clone()).or_insert(0) += 1;
                        }
                    }
                    DeclUndoEntry::CtorToAdt(ctor, _) => {
                        for frame in &mut self.scopes.session_dep_capture_stack {
                            *frame
                                .locally_declared_ctors
                                .entry(ctor.clone())
                                .or_insert(0) += 1;
                        }
                    }
                    DeclUndoEntry::EffectAlias(name, _) => {
                        for frame in &mut self.scopes.session_dep_capture_stack {
                            *frame
                                .locally_declared_effect_aliases
                                .entry(name.clone())
                                .or_insert(0) += 1;
                        }
                    }
                    _ => {}
                }
            }
            self.scopes.decl_undo_stack.push(DeclUndoRecord {
                entry,
                owner_scope_depth,
                owner_mod_depth,
            });
        }
    }

    /// Records a `trait_defs` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail. When an alias
    /// entry (`def.name != name`) displaces a canonical `TraitDef` whose own
    /// name equals `name`, preserves the displaced canonical definition in
    /// `backing_trait_defs[name]` and mirrors the aliased canonical definition
    /// under `backing_trait_defs[def.name]` when absent so internal solver,
    /// generalizer, instantiator, and export lookups retain canonical metadata.
    pub(in crate::compiler::unify) fn insert_scoped_trait_def(
        &mut self,
        name: String,
        def: TraitDef,
    ) {
        let new_is_alias = def.name != name;
        let mirror_def = (new_is_alias && !self.traits.backing_trait_defs.contains_key(&def.name))
            .then(|| (def.name.clone(), def.clone()));
        let prev = self.traits.trait_defs.insert(name.clone(), def);
        if new_is_alias {
            if let Some(ref old) = prev {
                if old.name == name {
                    let already_backed =
                        self.traits
                            .backing_trait_defs
                            .get(&name)
                            .is_some_and(|b| {
                                b.base_origin_id() != 0
                                    && b.base_origin_id() == old.base_origin_id()
                                    && b.name == old.name
                                    && b.is_unpersisted_session_trait()
                                        == old.is_unpersisted_session_trait()
                            });
                    if !already_backed {
                        self.insert_scoped_backing_trait_def(name.clone(), old.clone());
                    }
                }
            }
            if let Some((canon_name, canon_def)) = mirror_def {
                self.insert_scoped_backing_trait_def(canon_name, canon_def);
            }
        }
        self.record_active_trait_shadow(&name);
        self.record_decl_undo(DeclUndoEntry::TraitDef(name, prev));
    }

    /// Records a `backing_trait_defs` insertion with automatic undo when inside
    /// a nested lexical declaration scope, module body, or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_backing_trait_def(
        &mut self,
        name: String,
        def: TraitDef,
    ) {
        let prev = self.traits.backing_trait_defs.insert(name.clone(), def);
        self.record_active_trait_shadow(&name);
        self.record_decl_undo(DeclUndoEntry::BackingTraitDef(name, prev));
    }

    #[inline]
    fn record_active_trait_shadow(&mut self, name: &str) {
        let Some(scope_idx) = self.scopes.active_decl_scopes.len().checked_sub(1) else {
            return;
        };
        let pushed = if let Some(indices) = self.scopes.active_trait_shadows.get_mut(name) {
            if indices.last() != Some(&scope_idx) {
                indices.push(scope_idx);
                true
            } else {
                false
            }
        } else {
            self.scopes
                .active_trait_shadows
                .insert(name.to_string(), vec![scope_idx]);
            true
        };
        if pushed {
            self.scopes
                .active_trait_shadow_log
                .push((scope_idx, name.to_string()));
        }
        if self.scopes.active_any_trait_shadows.last() != Some(&scope_idx) {
            self.scopes.active_any_trait_shadows.push(scope_idx);
        }
    }

    #[inline]
    fn pop_active_trait_shadow_entry(&mut self) {
        if let Some((s, name)) = self.scopes.active_trait_shadow_log.pop() {
            if let Some(indices) = self.scopes.active_trait_shadows.get_mut(&name) {
                if indices.last() == Some(&s) {
                    indices.pop();
                }
                if indices.is_empty() {
                    self.scopes.active_trait_shadows.remove(&name);
                }
            }
        }
    }

    /// Truncates `active_decl_scopes` down to `new_len` and unwinds every
    /// trait-shadow index entry belonging to scopes at or above `new_len`.
    pub(super) fn truncate_active_decl_scopes(&mut self, new_len: usize) {
        self.scopes.active_decl_scopes.truncate(new_len);
        while self
            .scopes
            .active_any_trait_shadows
            .last()
            .is_some_and(|&s| s >= new_len)
        {
            self.scopes.active_any_trait_shadows.pop();
        }
        while self
            .scopes
            .active_trait_shadow_log
            .last()
            .is_some_and(|(s, _)| *s >= new_len)
        {
            self.pop_active_trait_shadow_entry();
        }
    }

    #[inline]
    fn finish_pop_decl_scope_state(&mut self, mark: &DeclScopeMark) {
        self.truncate_active_decl_scopes(mark.active_decl_scopes_len);
        self.scopes.decl_scope_depth = self.scopes.decl_scope_depth.saturating_sub(1);
        self.scopes.decl_scope_id = mark.prev_scope_id;
        self.effects.in_root_block = mark.prev_in_root_block;
    }

    /// Looks up a trait definition across surface `trait_defs` and private
    /// `backing_trait_defs` for internal solver, generalizer, instantiator,
    /// and transitive re-export queries.
    #[inline]
    pub(in crate::compiler::unify) fn lookup_trait_def_any(&self, name: &str) -> Option<&TraitDef> {
        self.traits.lookup_any(name)
    }

    #[inline]
    pub(in crate::compiler::unify) fn bump_variance_epoch(&mut self) {
        self.scopes.variance_epoch = self.scopes.variance_epoch.wrapping_add(1);
    }

    /// Records a genuinely newly declared or imported `type_defs` insertion
    /// with automatic undo when inside a nested lexical declaration scope or
    /// speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_type_def(
        &mut self,
        name: String,
        def: TypeDef,
    ) {
        let prev = self.scopes.type_defs.insert(name.clone(), def);
        self.bump_variance_epoch();
        self.record_decl_undo(DeclUndoEntry::TypeDef(name, prev));
    }

    /// Records an in-place contract-access rebind on `type_defs` with automatic
    /// undo when inside a nested lexical declaration scope or speculative trail,
    /// without marking `name` as locally declared in active session-dep capture
    /// frames.
    pub(in crate::compiler::unify) fn insert_scoped_type_def_rebind(
        &mut self,
        name: String,
        def: TypeDef,
    ) {
        let prev = self.scopes.type_defs.insert(name.clone(), def);
        self.bump_variance_epoch();
        self.record_decl_undo(DeclUndoEntry::TypeDefRebind(name, prev));
    }

    /// Records a `canonical_type_defs` insertion with automatic undo when inside
    /// a nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_canonical_type_def(
        &mut self,
        qualified_name: String,
        def: TypeDef,
    ) {
        let prev = self
            .scopes
            .canonical_type_defs
            .insert(qualified_name.clone(), def);
        if prev.is_none() && !self.scopes.session_dep_capture_stack.is_empty() {
            for frame in &mut self.scopes.session_dep_capture_stack {
                frame
                    .locally_declared_qnames
                    .insert(qualified_name.clone());
            }
        }
        self.bump_variance_epoch();
        self.record_decl_undo(DeclUndoEntry::CanonicalTypeDef(qualified_name, prev));
    }

    /// Records a `ctor_to_adt` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_ctor_to_adt(
        &mut self,
        ctor: String,
        adt: String,
    ) {
        let prev = self.scopes.ctor_to_adt.insert(ctor.clone(), adt);
        self.record_decl_undo(DeclUndoEntry::CtorToAdt(ctor, prev));
    }

    /// Records an `effect_aliases` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_effect_alias(
        &mut self,
        name: String,
        tags: Vec<EffectTag>,
    ) {
        let prev = self.effects.effect_aliases.insert(name.clone(), tags);
        self.record_decl_undo(DeclUndoEntry::EffectAlias(name, prev));
    }

    /// Records an `effect_tags_by_name` insertion with automatic undo when
    /// inside a nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_effect_tag_by_name(
        &mut self,
        name: String,
        tag: EffectTag,
    ) {
        let prev = self.effects.effect_tags_by_name.insert(name.clone(), tag);
        self.record_decl_undo(DeclUndoEntry::EffectTagByName(name, prev));
    }

    /// Enters a nested lexical declaration scope (`lambda`, non-root block,
    /// `if` branch, `match` arm, `handle`, `restart`, `defer`) in amortized O(1).
    pub(in crate::compiler::unify) fn push_decl_scope(&mut self) -> DeclScopeMark {
        self.scopes.decl_scope_depth += 1;
        let prev_scope_id = self.scopes.decl_scope_id;
        self.scopes.next_decl_scope_id += 1;
        self.scopes.decl_scope_id = self.scopes.next_decl_scope_id;
        let prev_in_root_block = core::mem::replace(&mut self.effects.in_root_block, false);
        let undo_len = self.scopes.decl_undo_stack.len();
        let impls_len = self.traits.impl_defs.len();
        let constraint_start_id = self.traits.next_constraint_id;
        let active_decl_scopes_len = self.scopes.active_decl_scopes.len();
        self.scopes.active_decl_scopes.push(ActiveDeclScope {
            constraint_start_id,
            impls_len,
        });
        DeclScopeMark {
            undo_len,
            impls_len,
            constraint_start_id,
            prev_scope_id,
            live_mut_syms_len: self.scopes.live_mut_syms.len(),
            live_mod_syms_len: self.scopes.live_mod_syms.len(),
            active_decl_scopes_len,
            prev_in_root_block,
        }
    }

    /// Returns `true` when any active lexical declaration scope or `module`
    /// body entered after `origin_id` (`origin_id < scope.constraint_start_id`)
    /// introduced a local `impl` or local/shadowed `trait` for `trait_name`.
    pub(super) fn is_constraint_blocked_by_active_decl_scopes(
        &self,
        origin_id: usize,
        trait_name: &str,
    ) -> bool {
        let scopes = &self.scopes.active_decl_scopes;
        if scopes.is_empty() {
            return false;
        }
        let first_idx = scopes.partition_point(|s| s.constraint_start_id <= origin_id);
        if first_idx >= scopes.len() {
            return false;
        }
        let min_impls_len = scopes[first_idx].impls_len;
        self.traits
            .impl_by_trait
            .get(trait_name)
            .and_then(|indices| indices.last())
            .is_some_and(|&idx| idx >= min_impls_len)
            || self
                .scopes
                .active_trait_shadows
                .get(trait_name)
                .and_then(|indices| indices.last())
                .is_some_and(|&s_idx| s_idx >= first_idx)
    }

    /// Returns `true` when an outer deferred `~~` smartmatch (`sm_id <
    /// scope.constraint_start_id`) must stay pending while any active inner
    /// lexical declaration scope, `module` body, local `GivenDict`, or active
    /// `ActiveSelfImpl` introduced after `sm_id` is in scope (blocking inner
    /// `impl`s, local/shadowed `trait`s, self-impl shortcuts, and transitive
    /// sub-constraint `impl`s of `Eq` from hijacking outer `~~` sites).
    pub(super) fn is_smartmatch_blocked_by_active_decl_scopes(&self, sm_id: usize) -> bool {
        if self
            .traits
            .given_dicts
            .last()
            .is_some_and(|g| sm_id < g.constraint_start_id)
            || self
                .traits
                .active_self_impls
                .last()
                .is_some_and(|a| sm_id < a.constraint_start_id)
        {
            return true;
        }
        let scopes = &self.scopes.active_decl_scopes;
        if scopes.is_empty() {
            return false;
        }
        let first_idx = scopes.partition_point(|s| s.constraint_start_id <= sm_id);
        if first_idx >= scopes.len() {
            return false;
        }
        self.traits.impl_defs.len() > scopes[first_idx].impls_len
            || self
                .scopes
                .active_any_trait_shadows
                .last()
                .is_some_and(|&s_idx| s_idx >= first_idx)
    }

    fn apply_decl_undo_entry(&mut self, entry: DeclUndoEntry, is_scoped: bool) {
        match entry {
            DeclUndoEntry::TraitDef(k, prev) => match prev {
                Some(v) => {
                    self.traits.trait_defs.insert(k, v);
                }
                None => {
                    self.traits.trait_defs.remove(&k);
                }
            },
            DeclUndoEntry::BackingTraitDef(k, prev) => match prev {
                Some(v) => {
                    self.traits.backing_trait_defs.insert(k, v);
                }
                None => {
                    self.traits.backing_trait_defs.remove(&k);
                }
            },
            DeclUndoEntry::TypeDef(k, prev) => {
                if is_scoped && !self.scopes.session_dep_capture_stack.is_empty() {
                    for frame in &mut self.scopes.session_dep_capture_stack {
                        if let Some(cnt) = frame.locally_declared.get_mut(&k) {
                            *cnt = cnt.saturating_sub(1);
                            if *cnt == 0 {
                                frame.locally_declared.remove(&k);
                            }
                        }
                    }
                }
                match prev {
                    Some(v) => {
                        self.scopes.type_defs.insert(k, v);
                    }
                    None => {
                        self.scopes.type_defs.remove(&k);
                    }
                }
                self.bump_variance_epoch();
            }
            DeclUndoEntry::TypeDefRebind(k, prev) => {
                match prev {
                    Some(v) => {
                        self.scopes.type_defs.insert(k, v);
                    }
                    None => {
                        self.scopes.type_defs.remove(&k);
                    }
                }
                self.bump_variance_epoch();
            }
            DeclUndoEntry::CanonicalTypeDef(k, prev) => {
                match prev {
                    Some(v) => {
                        self.scopes.canonical_type_defs.insert(k, v);
                    }
                    None => {
                        self.scopes.canonical_type_defs.remove(&k);
                    }
                }
                self.bump_variance_epoch();
            }
            DeclUndoEntry::CtorToAdt(k, prev) => {
                if is_scoped && !self.scopes.session_dep_capture_stack.is_empty() {
                    for frame in &mut self.scopes.session_dep_capture_stack {
                        if let Some(cnt) = frame.locally_declared_ctors.get_mut(&k) {
                            *cnt = cnt.saturating_sub(1);
                            if *cnt == 0 {
                                frame.locally_declared_ctors.remove(&k);
                            }
                        }
                    }
                }
                match prev {
                    Some(v) => {
                        self.scopes.ctor_to_adt.insert(k, v);
                    }
                    None => {
                        self.scopes.ctor_to_adt.remove(&k);
                    }
                }
            }
            DeclUndoEntry::EffectAlias(k, prev) => {
                if is_scoped && !self.scopes.session_dep_capture_stack.is_empty() {
                    for frame in &mut self.scopes.session_dep_capture_stack {
                        if let Some(cnt) = frame.locally_declared_effect_aliases.get_mut(&k) {
                            *cnt = cnt.saturating_sub(1);
                            if *cnt == 0 {
                                frame.locally_declared_effect_aliases.remove(&k);
                            }
                        }
                    }
                }
                match prev {
                    Some(v) => {
                        self.effects.effect_aliases.insert(k, v);
                    }
                    None => {
                        self.effects.effect_aliases.remove(&k);
                    }
                }
            }
            DeclUndoEntry::EffectTagByName(k, prev) => match prev {
                Some(v) => {
                    self.effects.effect_tags_by_name.insert(k, v);
                }
                None => {
                    self.effects.effect_tags_by_name.remove(&k);
                }
            },
            DeclUndoEntry::LiveModNameOwner(k, prev) => match prev {
                Some(v) => {
                    self.scopes.live_mod_name_owner.insert(k, v);
                }
                None => {
                    self.scopes.live_mod_name_owner.remove(&k);
                }
            },
        }
    }

    /// Retires every module `UniqueSymbol` pushed onto `live_mod_syms` at or
    /// after `start_len` into `dead_mod_syms` before truncating,
    /// preventing out-of-scope modules from granting ADT escape visibility.
    pub(in crate::compiler::unify) fn retire_live_mod_syms_from(&mut self, start_len: usize) {
        if let Some(exiting) = self.scopes.live_mod_syms.get(start_len..) {
            for &sym in exiting {
                self.scopes.dead_mod_syms.insert(sym, ());
            }
        }
        self.scopes.live_mod_syms.truncate(start_len);
    }

    /// Returns `true` when `ty` resolves to the universal Castagna top type
    /// (`not Never`).
    #[inline]
    pub(in crate::compiler::unify) fn is_top_ty(&self, ty: &Ty) -> bool {
        matches!(
            self.prune_ty_ref(ty),
            Ty::Neg(inner) if matches!(self.prune_ty_ref(inner), Ty::Never)
        )
    }

    /// Registers a live lexical module binding `sym -> exports`, retiring any
    /// prior module binding with the same lexical name in the same scope.
    /// Mutable bindings are never registered so `mut m = module do ... end`
    /// cannot smuggle polymorphic module exports across reassignments.
    pub(in crate::compiler::unify) fn register_live_module(
        &mut self,
        sym: UniqueSymbol,
        exports: Arc<ModuleExports>,
    ) {
        if self.scopes.mutable_symbols.contains(&sym) {
            return;
        }
        self.scopes.modules.insert(sym, exports);
        self.scopes.live_mod_syms.push(sym);
        if let Some(name) = self.scopes.symbol_names.get(&sym).cloned() {
            self.update_live_mod_name_owner(name, Some(sym));
        }
    }

    /// Records that `sym` bound a non-module lexical name, retiring any prior
    /// module binding with the same name in the same lexical scope.
    pub(in crate::compiler::unify) fn note_non_module_binding(&mut self, sym: UniqueSymbol) {
        if self.scopes.live_mod_name_owner.is_empty() {
            return;
        }
        let Some(name) = self.scopes.symbol_names.get(&sym).cloned() else {
            return;
        };
        if let Some(&(prev_sym, _)) = self.scopes.live_mod_name_owner.get(&name) {
            if prev_sym == sym {
                return;
            }
            self.update_live_mod_name_owner(name, None);
        }
    }

    fn update_live_mod_name_owner(&mut self, name: String, new_mod_sym: Option<UniqueSymbol>) {
        let cur_scope = (
            self.scopes.decl_scope_id,
            self.scopes.module_decl_base_stack.len(),
        );
        let prev = self.scopes.live_mod_name_owner.get(&name).copied();
        if let Some((prev_sym, prev_scope)) = prev {
            if Some(prev_sym) == new_mod_sym && prev_scope == cur_scope {
                return;
            }
            if prev_scope == cur_scope && Some(prev_sym) != new_mod_sym {
                self.scopes.dead_mod_syms.insert(prev_sym, ());
            }
        } else if new_mod_sym.is_none() {
            return;
        }
        self.record_decl_undo(DeclUndoEntry::LiveModNameOwner(name.clone(), prev));
        match new_mod_sym {
            Some(sym) => {
                self.scopes.live_mod_name_owner.insert(name, (sym, cur_scope));
            }
            None => {
                self.scopes.live_mod_name_owner.remove(&name);
            }
        }
    }

    fn replay_decl_undo_to(&mut self, target_len: usize) {
        while self.scopes.decl_undo_stack.len() > target_len {
            if let Some(rec) = self.scopes.decl_undo_stack.pop() {
                let is_scoped =
                    rec.owner_scope_depth.is_some() || rec.owner_mod_depth.is_some();
                self.apply_decl_undo_entry(rec.entry, is_scoped);
            }
        }
    }

    /// Replays undo entries belonging to the popped lexical declaration scope
    /// (`owner_scope_depth >= min_scope_depth`) while preserving trail-only
    /// module canonical definitions (`owner_scope_depth: None`) so an enclosing
    /// speculative `rollback_trail` can still revert them cleanly.
    fn replay_decl_scope_undo_to(&mut self, target_len: usize, min_scope_depth: usize) {
        let mut preserved = Vec::new();
        while self.scopes.decl_undo_stack.len() > target_len {
            if let Some(rec) = self.scopes.decl_undo_stack.pop() {
                if rec.owner_scope_depth.is_some_and(|d| d >= min_scope_depth) {
                    self.apply_decl_undo_entry(rec.entry, true);
                } else {
                    preserved.push(rec);
                }
            }
        }
        for rec in preserved.into_iter().rev() {
            self.scopes.decl_undo_stack.push(rec);
        }
    }

    /// Drains scope-local deferred tuple-index projections (`id >= constraint_start_id`),
    /// active tuple indices across frames (when `active_ti_span` is `Some`),
    /// scope-local deferred smartmatches (`id >= constraint_start_id`), and
    /// active/scope-local multi-parameter wanted constraints in a bounded
    /// fixed-point loop so multi-step `wanted <-> ti <-> sm` chains resolve
    /// before scope exit.
    fn drain_scope_tuple_indices_and_smartmatches(
        &mut self,
        constraint_start_id: usize,
        allow_defer_compound: bool,
        active_ti_span: Option<&Span>,
    ) -> Result<(), Syntax> {
        let mut pending_ti = if let Some(top_ti) = self.traits.tuple_index_stack.last_mut() {
            if top_ti.iter().any(|ti| ti.id >= constraint_start_id) {
                let mut kept = Vec::with_capacity(top_ti.len());
                let mut extracted = Vec::new();
                for ti in core::mem::take(top_ti) {
                    if ti.id >= constraint_start_id {
                        if self.traits.solved_tuple_indices.remove(&ti.id).is_none() {
                            extracted.push(ti);
                        }
                    } else {
                        kept.push(ti);
                    }
                }
                *top_ti = kept;
                extracted
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };
        let mut pending_sm = if let Some(top_sm) = self.traits.smartmatch_stack.last_mut() {
            if top_sm.iter().any(|sm| sm.id >= constraint_start_id) {
                let mut kept = Vec::with_capacity(top_sm.len());
                let mut extracted = Vec::new();
                for sm in core::mem::take(top_sm) {
                    if sm.id >= constraint_start_id {
                        extracted.push(sm);
                    } else {
                        kept.push(sm);
                    }
                }
                *top_sm = kept;
                extracted
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };
        let mut extra_wanted = Vec::new();
        let res: Result<(), Syntax> = (|| {
            loop {
                let pending_ti_changed = if !pending_ti.is_empty() {
                    let (rem_ti, changed) = self
                        .drain_resolved_tuple_indices_progress(core::mem::take(&mut pending_ti))?;
                    pending_ti = rem_ti;
                    changed
                } else {
                    false
                };
                let active_ti_changed = if let Some(sp) = active_ti_span {
                    self.drain_active_tuple_indices_progress(sp)?
                } else {
                    false
                };
                let sm_changed = if !pending_sm.is_empty() {
                    let (still_pending, changed) = self.drain_resolved_smartmatches_progress(
                        core::mem::take(&mut pending_sm),
                        &mut extra_wanted,
                        allow_defer_compound,
                    )?;
                    pending_sm = still_pending;
                    changed
                } else {
                    false
                };
                let wanted_changed = self.improve_wanted_slice_progress(&extra_wanted)?;
                let mut active_wanted_changed = false;
                let wanted_frame_count = self.traits.wanted_stack.len();
                for w_idx in (0..wanted_frame_count).rev() {
                    if self.traits.wanted_stack[w_idx].is_empty() {
                        continue;
                    }
                    let frame_w = core::mem::take(&mut self.traits.wanted_stack[w_idx]);
                    let imp_res = self.improve_wanted_slice_progress(&frame_w);
                    let extra = core::mem::replace(&mut self.traits.wanted_stack[w_idx], frame_w);
                    self.traits.wanted_stack[w_idx].extend(extra);
                    if imp_res? {
                        active_wanted_changed = true;
                    }
                }
                let any_changed = pending_ti_changed
                    || active_ti_changed
                    || sm_changed
                    || wanted_changed
                    || active_wanted_changed;
                if !any_changed {
                    break;
                }
                if pending_ti.is_empty()
                    && pending_sm.is_empty()
                    && !wanted_changed
                    && !active_wanted_changed
                    && (active_ti_span.is_none() || !self.has_pending_tuple_indices())
                {
                    break;
                }
                if let Some(step_span) = active_ti_span
                    .or_else(|| pending_sm.first().map(|s| &s.span))
                    .or_else(|| pending_ti.first().map(|t| &t.span))
                    .or_else(|| extra_wanted.first().map(|w| &w.span))
                    .or_else(|| {
                        self.traits
                            .wanted_stack
                            .iter()
                            .rev()
                            .find_map(|f| f.first().map(|w| &w.span))
                    })
                {
                    cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1,
                        "Type inference exceeded unification complexity limit while resolving smartmatches",
                        step_span,
                    )?;
                }
            }
            Ok(())
        })();
        if let Some(top_ti) = self.traits.tuple_index_stack.last_mut() {
            top_ti.extend(pending_ti);
        }
        if let Some(top_sm) = self.traits.smartmatch_stack.last_mut() {
            top_sm.extend(pending_sm);
        }
        if !extra_wanted.is_empty() {
            if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                top_w.extend(extra_wanted);
            } else {
                self.traits.wanted_stack.push(extra_wanted);
            }
        }
        res
    }

    /// Exits a nested lexical declaration scope, resolving any concrete or
    /// local-trait constraints added inside the scope while local `impl`
    /// dictionaries are still in scope, then rolling back all local `impl`,
    /// `trait`, `type`, `ctor`, and `effect` declarations so no inner
    /// dictionary or contract checker symbol can ever escape to an outer scope.
    pub(in crate::compiler::unify) fn pop_decl_scope(
        &mut self,
        mark: DeclScopeMark,
        resolve_local: bool,
        local_effect_check: Option<LocalEffectCheck<'_>>,
    ) -> Result<(), Syntax> {
        let popped_depth = self.scopes.decl_scope_depth;
        let has_undo = self.scopes.decl_undo_stack.len() > mark.undo_len;
        let has_impls = self.traits.impl_defs.len() > mark.impls_len;
        if !has_undo && !has_impls {
            if resolve_local {
                if let Some((frame, result_ty, non_handle_tys, extra_effs, eff, span)) =
                    local_effect_check
                {
                    if !frame.tags.is_empty() {
                        if let Err(err) = self.drain_scope_tuple_indices_and_smartmatches(
                            mark.constraint_start_id,
                            true,
                            Some(span),
                        ) {
                            self.maybe_clear_effect_mut_logs();
                            self.scopes.live_mut_syms.truncate(mark.live_mut_syms_len);
                            self.retire_live_mod_syms_from(mark.live_mod_syms_len);
                            self.finish_pop_decl_scope_state(&mark);
                            return Err(err);
                        }
                        let empty_set: HashSet<String> = HashSet::new();
                        let excluded_mod_syms: HashSet<UniqueSymbol> = self
                            .scopes
                            .live_mod_syms
                            .get(mark.live_mod_syms_len..)
                            .unwrap_or(&[])
                            .iter()
                            .copied()
                            .collect();
                        let adt_vis = AdtEscapeVisibility::ExitingLexicalScope {
                            exiting_qnames: &empty_set,
                            excluded_type_def_keys: &empty_set,
                            restored_qnames: &empty_set,
                            excluded_mod_syms: &excluded_mod_syms,
                        };
                        if let Err(err) = self.check_no_escaping_local_effects_many(
                            frame,
                            &[result_ty],
                            non_handle_tys,
                            extra_effs,
                            &[],
                            eff,
                            mark.live_mut_syms_len,
                            &adt_vis,
                            span,
                        ) {
                            self.maybe_clear_effect_mut_logs();
                            self.scopes.live_mut_syms.truncate(mark.live_mut_syms_len);
                            self.retire_live_mod_syms_from(mark.live_mod_syms_len);
                            self.finish_pop_decl_scope_state(&mark);
                            return Err(err);
                        }
                    }
                }
                self.maybe_clear_effect_mut_logs();
                self.prune_closed_mut_syms_from(mark.live_mut_syms_len);
            } else {
                self.maybe_clear_effect_mut_logs();
                self.scopes.live_mut_syms.truncate(mark.live_mut_syms_len);
            }
            self.retire_live_mod_syms_from(mark.live_mod_syms_len);
            self.finish_pop_decl_scope_state(&mark);
            return Ok(());
        }

        let mut resolve_res: Result<(), Syntax> = Ok(());
        if resolve_local {
            let local_trait_names: HashSet<String> = self
                .scopes
                .decl_undo_stack
                .get(mark.undo_len..)
                .unwrap_or(&[])
                .iter()
                .filter_map(|rec| match (&rec.entry, rec.owner_scope_depth) {
                    (
                        DeclUndoEntry::TraitDef(name, _)
                        | DeclUndoEntry::BackingTraitDef(name, _),
                        Some(d),
                    ) if d >= popped_depth => Some(name.clone()),
                    _ => None,
                })
                .collect();
            let has_local_trait = !local_trait_names.is_empty();
            let local_effect_span = local_effect_check
                .as_ref()
                .and_then(|(frame, .., span)| (!frame.tags.is_empty()).then_some(*span));
            let has_local_effect = local_effect_span.is_some();
            if has_impls || has_local_trait {
                resolve_res = (|| {
                    loop {
                        self.drain_scope_tuple_indices_and_smartmatches(
                            mark.constraint_start_id,
                            false,
                            local_effect_span,
                        )?;
                        let new_wanted = if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                            if top_w
                                .iter()
                                .any(|wc| wc.origin_id >= mark.constraint_start_id)
                            {
                                let mut kept = Vec::with_capacity(top_w.len());
                                let mut extracted = Vec::new();
                                for wc in core::mem::take(top_w) {
                                    if wc.origin_id >= mark.constraint_start_id {
                                        extracted.push(wc);
                                    } else {
                                        kept.push(wc);
                                    }
                                }
                                *top_w = kept;
                                extracted
                            } else {
                                Vec::new()
                            }
                        } else {
                            Vec::new()
                        };
                        let resolved_before = self.traits.trait_plan.resolved_constraints.len();
                        let wanted_span = new_wanted.first().map(|w| w.span.clone());
                        if !new_wanted.is_empty() {
                            let _ = self.resolve_wanted_for_scope(
                                new_wanted,
                                None,
                                None,
                                None,
                                false,
                            )?;
                        }
                        let wanted_solved =
                            self.traits.trait_plan.resolved_constraints.len() > resolved_before;
                        if !wanted_solved {
                            break;
                        }
                        if let Some(step_span) = local_effect_span.or(wanted_span.as_ref()) {
                            cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                1,
                                "Type inference exceeded unification complexity limit while resolving scope constraints",
                                step_span,
                            )?;
                        }
                    }
                    if has_local_trait {
                        if let Some(top_w) = self.traits.wanted_stack.last() {
                            for wc in top_w
                                .iter()
                                .filter(|wc| wc.origin_id >= mark.constraint_start_id)
                            {
                                if local_trait_names.contains(&wc.trait_name) {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Local trait `{}` constraint cannot escape its lexical scope",
                                            wc.trait_name
                                        ),
                                        &wc.span,
                                    )
                                    .with_hint(
                                        "constrain the operand to a concrete type with an in-scope `impl`, or move `trait` to an outer scope",
                                    ));
                                }
                            }
                        }
                        if local_trait_names.contains("Accepts") {
                            if let Some(top_sm) = self.traits.smartmatch_stack.last() {
                                if let Some(sm) =
                                    top_sm.iter().find(|sm| sm.id >= mark.constraint_start_id)
                                {
                                    return Err(Syntax::error(
                                        "Local trait `Accepts` smartmatch constraint cannot escape its lexical scope",
                                        &sm.span,
                                    ));
                                }
                            }
                        }
                    }
                    Ok(())
                })();
            } else if has_local_effect {
                resolve_res = self.drain_scope_tuple_indices_and_smartmatches(
                    mark.constraint_start_id,
                    true,
                    local_effect_span,
                );
            }
        }

        if resolve_local && resolve_res.is_ok() {
            if let Some((frame, result_ty, non_handle_tys, extra_effs, eff, span)) =
                local_effect_check
            {
                if !frame.tags.is_empty() {
                    if let Err(err) = self.drain_active_tuple_indices(span) {
                        resolve_res = Err(err);
                    }
                }
                if resolve_res.is_ok() && !frame.tags.is_empty() {
                    let mut exiting_qnames: HashSet<String> = HashSet::new();
                    let mut excluded_type_def_keys: HashSet<String> = HashSet::new();
                    let mut restored_qnames: HashSet<String> = HashSet::new();
                    let mut seen_type_def_keys: HashSet<String> = HashSet::new();
                    for rec in self
                        .scopes
                        .decl_undo_stack
                        .get(mark.undo_len..)
                        .unwrap_or(&[])
                    {
                        if !rec.owner_scope_depth.is_some_and(|d| d >= popped_depth) {
                            continue;
                        }
                        match &rec.entry {
                            DeclUndoEntry::CanonicalTypeDef(qname, None) => {
                                if matches!(
                                    self.scopes.canonical_type_defs.get(qname),
                                    Some(TypeDef::Adt(_))
                                ) {
                                    exiting_qnames.insert(qname.clone());
                                }
                            }
                            DeclUndoEntry::TypeDef(key, prev)
                            | DeclUndoEntry::TypeDefRebind(key, prev) => {
                                excluded_type_def_keys.insert(key.clone());
                                // Only the earliest `TypeDef` undo record per
                                // key survives reverse replay in
                                // `replay_decl_scope_undo_to`.
                                if seen_type_def_keys.insert(key.clone()) {
                                    if let Some(TypeDef::Adt(prev_adt)) = prev {
                                        if !prev_adt.is_opaque && !prev_adt.sealed {
                                            restored_qnames
                                                .insert(prev_adt.qualified_name.clone());
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    let excluded_mod_syms: HashSet<UniqueSymbol> = self
                        .scopes
                        .live_mod_syms
                        .get(mark.live_mod_syms_len..)
                        .unwrap_or(&[])
                        .iter()
                        .copied()
                        .collect();
                    let adt_vis = AdtEscapeVisibility::ExitingLexicalScope {
                        exiting_qnames: &exiting_qnames,
                        excluded_type_def_keys: &excluded_type_def_keys,
                        restored_qnames: &restored_qnames,
                        excluded_mod_syms: &excluded_mod_syms,
                    };
                    resolve_res = self.check_no_escaping_local_effects_many(
                        frame,
                        &[result_ty],
                        non_handle_tys,
                        extra_effs,
                        &[],
                        eff,
                        mark.live_mut_syms_len,
                        &adt_vis,
                        span,
                    );
                }
            }
        }
        self.maybe_clear_effect_mut_logs();

        self.truncate_impl_defs(mark.impls_len);
        self.replay_decl_scope_undo_to(mark.undo_len, popped_depth);
        self.finish_pop_decl_scope_state(&mark);
        self.retire_live_mod_syms_from(mark.live_mod_syms_len);
        if resolve_local && resolve_res.is_ok() {
            self.prune_closed_mut_syms_from(mark.live_mut_syms_len);
        } else {
            self.scopes.live_mut_syms.truncate(mark.live_mut_syms_len);
        }
        resolve_res
    }

    pub(in crate::compiler::unify) fn take_trait_plan_sites(
        &mut self,
    ) -> Box<TraitPlanSitesSnapshot> {
        let p = &mut self.traits.trait_plan;
        Box::new(TraitPlanSitesSnapshot {
            method_sites: core::mem::take(&mut p.method_sites),
            field_method_sites: core::mem::take(&mut p.field_method_sites),
            call_sites: core::mem::take(&mut p.call_sites),
            field_call_sites: core::mem::take(&mut p.field_call_sites),
            fn_dict_params: core::mem::take(&mut p.fn_dict_params),
            impl_info: core::mem::take(&mut p.impl_info),
            contract_defs: core::mem::take(&mut p.contract_defs),
            contract_ascribe_sites: core::mem::take(&mut p.contract_ascribe_sites),
            contract_assign_sites: core::mem::take(&mut p.contract_assign_sites),
            contract_compound_assign_sites: core::mem::take(&mut p.contract_compound_assign_sites),
            contract_ctor_arg_sites: core::mem::take(&mut p.contract_ctor_arg_sites),
            contract_ctor_fn_sites: core::mem::take(&mut p.contract_ctor_fn_sites),
            contract_return_sites: core::mem::take(&mut p.contract_return_sites),
            contract_param_checks: core::mem::take(&mut p.contract_param_checks),
            struct_variant_ctors: core::mem::take(&mut p.struct_variant_ctors),
            record_default_sites: core::mem::take(&mut p.record_default_sites),
            record_default_sites_trail: core::mem::take(&mut self.traits.record_default_sites_trail),
            eq_sites: core::mem::take(&mut p.eq_sites),
            eq_sites_trail: core::mem::take(&mut self.traits.eq_sites_trail),
        })
    }

    pub(in crate::compiler::unify) fn restore_trait_plan_sites(
        &mut self,
        snap: Box<TraitPlanSitesSnapshot>,
    ) {
        let snap = *snap;
        let p = &mut self.traits.trait_plan;
        p.method_sites = snap.method_sites;
        p.field_method_sites = snap.field_method_sites;
        p.call_sites = snap.call_sites;
        p.field_call_sites = snap.field_call_sites;
        p.fn_dict_params = snap.fn_dict_params;
        p.impl_info = snap.impl_info;
        p.contract_defs = snap.contract_defs;
        p.contract_ascribe_sites = snap.contract_ascribe_sites;
        p.contract_assign_sites = snap.contract_assign_sites;
        p.contract_compound_assign_sites = snap.contract_compound_assign_sites;
        p.contract_ctor_arg_sites = snap.contract_ctor_arg_sites;
        p.contract_ctor_fn_sites = snap.contract_ctor_fn_sites;
        p.contract_return_sites = snap.contract_return_sites;
        p.contract_param_checks = snap.contract_param_checks;
        p.struct_variant_ctors = snap.struct_variant_ctors;
        p.record_default_sites = snap.record_default_sites;
        self.traits.record_default_sites_trail = snap.record_default_sites_trail;
        p.eq_sites = snap.eq_sites;
        self.traits.eq_sites_trail = snap.eq_sites_trail;
    }

    pub(in crate::compiler::unify) fn merge_trait_plan_sites(
        &mut self,
        additions: Box<TraitPlanSitesSnapshot>,
    ) {
        let additions = *additions;
        let p = &mut self.traits.trait_plan;
        for (k, v) in additions.method_sites {
            p.method_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.field_method_sites {
            p.field_method_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.call_sites {
            p.call_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.field_call_sites {
            p.field_call_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.fn_dict_params {
            p.fn_dict_params.entry(k).or_insert(v);
        }
        for (k, v) in additions.impl_info {
            p.impl_info.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_defs {
            p.contract_defs.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_ascribe_sites {
            p.contract_ascribe_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_assign_sites {
            p.contract_assign_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_compound_assign_sites {
            p.contract_compound_assign_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_ctor_arg_sites {
            p.contract_ctor_arg_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_ctor_fn_sites {
            p.contract_ctor_fn_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_return_sites {
            p.contract_return_sites.entry(k).or_insert(v);
        }
        for (k, v) in additions.contract_param_checks {
            p.contract_param_checks.entry(k).or_insert(v);
        }
        p.struct_variant_ctors.extend(additions.struct_variant_ctors);
        let trail_active = self.arena.trail_depth > 0;
        for (k, v) in additions.record_default_sites {
            let mut inserted = false;
            p.record_default_sites.entry(k).or_insert_with(|| {
                inserted = true;
                v
            });
            if inserted && trail_active {
                self.traits.record_default_sites_trail.push((k, None));
            }
        }
        for (k, v) in additions.eq_sites {
            let mut inserted = false;
            p.eq_sites.entry(k).or_insert_with(|| {
                inserted = true;
                v
            });
            if inserted && trail_active {
                self.traits.eq_sites_trail.push((k, None));
            }
        }
    }

    /// Pushes a new local-effect scope frame recording the pre-scope arena and
    /// outer-mutation log watermarks.
    #[inline]
    pub(in crate::compiler::unify) fn push_effect_scope(&mut self) {
        self.effects.effect_scope_stack.push(EffectScopeFrame {
            tags: Vec::new(),
            pre_ty_vars_len: self.arena.ty_vars.len(),
            pre_row_vars_len: self.arena.row_vars.len(),
            pre_mut_ty_log_len: self.effects.mutated_ty_vars.len(),
            pre_mut_row_log_len: self.effects.mutated_row_vars.len(),
            pre_payload_log_len: self.effects.escape_payloads.len(),
            pre_constraint_id: self.traits.next_constraint_id,
        });
    }

    /// Pops the innermost local-effect scope frame. Callers MUST invoke
    /// `maybe_clear_effect_mut_logs()` after finishing any escape check on the
    /// returned frame (or immediately on error exit).
    #[inline]
    pub(in crate::compiler::unify) fn pop_effect_scope(&mut self) -> EffectScopeFrame {
        self.effects.effect_scope_stack.pop().unwrap_or(EffectScopeFrame {
            tags: Vec::new(),
            pre_ty_vars_len: self.arena.ty_vars.len(),
            pre_row_vars_len: self.arena.row_vars.len(),
            pre_mut_ty_log_len: self.effects.mutated_ty_vars.len(),
            pre_mut_row_log_len: self.effects.mutated_row_vars.len(),
            pre_payload_log_len: self.effects.escape_payloads.len(),
            pre_constraint_id: self.traits.next_constraint_id,
        })
    }

    /// Clears the outer-variable mutation logs once back at root effect-scope
    /// depth with no active speculative trail.
    #[inline]
    pub(in crate::compiler::unify) fn maybe_clear_effect_mut_logs(&mut self) {
        if self.effects.effect_scope_stack.is_empty() && self.arena.trail_depth == 0 {
            self.effects.mutated_ty_vars.clear();
            self.effects.mutated_row_vars.clear();
            self.effects.escape_payloads.clear();
        }
    }

    /// Records a dynamically-dispatched escape payload type (`raise`, `warn`,
    /// `k.restart`, `k.try-restart`, or an instantiated/linked sink variable)
    /// while inside a non-root local-effect scope.
    #[inline]
    pub(in crate::compiler::unify) fn note_effect_escape_payload(&mut self, ty: &Ty) {
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects.escape_payloads.push(EscapePayload::Ty(ty.clone()));
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn note_effect_escape_payload_local_only(&mut self, ty: &Ty) {
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects
                .escape_payloads
                .push(EscapePayload::LocalOnlyTy(ty.clone()));
        }
    }

    /// Records a dynamically-dispatched escape payload effect row while inside
    /// a non-root local-effect scope.
    #[inline]
    pub(in crate::compiler::unify) fn note_effect_escape_effect_row(&mut self, row: EffectRow) {
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects
                .escape_payloads
                .push(EscapePayload::EffectRow(row));
        }
    }

    /// Records a dynamically-dispatched escape payload field row while inside
    /// a non-root local-effect scope.
    #[inline]
    pub(in crate::compiler::unify) fn note_effect_escape_field_row(&mut self, row: FieldRow) {
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects
                .escape_payloads
                .push(EscapePayload::FieldRow(row));
        }
    }

    /// Shared iterative worklist marking every reachable `TyVarId` (both
    /// unbound and linked) and `RowVarId` (effect and field rows) in
    /// `escape_sink_ty_vars` / `escape_sink_row_vars` with O(1) memoization
    /// and fail-closed `MAX_UNIFY_STEPS` metering. Returns `false` if
    /// `MAX_UNIFY_STEPS` is exceeded.
    fn note_escape_sink_worklist<'a>(
        arena: &'a InferArena,
        effects: &mut EffectCtx,
        limits: &mut CheckLimits,
        mut ty_stack: Vec<&'a Ty>,
        mut eff_stack: Vec<&'a EffectRow>,
        mut field_stack: Vec<&'a FieldRow>,
    ) -> bool {
        loop {
            if let Some(cur) = ty_stack.pop() {
                limits.unify_steps = limits.unify_steps.saturating_add(1);
                if limits.unify_steps > MAX_UNIFY_STEPS {
                    return false;
                }
                match cur {
                    Ty::Var(start_id) => {
                        let mut id = *start_id;
                        loop {
                            if effects.escape_sink_ty_vars.contains_key(&id) {
                                break;
                            }
                            effects.escape_sink_ty_vars.insert(id, ());
                            match arena.ty_vars.get(id.0) {
                                Some(TyVarState::Link(Ty::Var(next))) => {
                                    limits.unify_steps = limits.unify_steps.saturating_add(1);
                                    if limits.unify_steps > MAX_UNIFY_STEPS {
                                        return false;
                                    }
                                    id = *next;
                                }
                                Some(TyVarState::Link(target)) => {
                                    ty_stack.push(target);
                                    break;
                                }
                                Some(TyVarState::Unbound { record, .. }) => {
                                    if let Some(rc) = record {
                                        for fty in rc.fields.values() {
                                            ty_stack.push(fty);
                                        }
                                        if let Some(ref hom) = rc.homogeneous {
                                            ty_stack.push(hom);
                                        }
                                    }
                                    break;
                                }
                                None => break,
                            }
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        eff_stack.push(effect);
                    }
                    Ty::EffectHandle { arg, ret, .. } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                    }
                    Ty::Tuple(xs)
                    | Ty::Named(_, xs)
                    | Ty::Union(xs)
                    | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::List(x) | Ty::Set(x) | Ty::Neg(x) => ty_stack.push(x),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        field_stack.push(row);
                    }
                    Ty::Unit
                    | Ty::Bool
                    | Ty::Int
                    | Ty::Float
                    | Ty::Rat
                    | Ty::String
                    | Ty::Keyword
                    | Ty::Bytes
                    | Ty::FloatArray
                    | Ty::Regex
                    | Ty::Never
                    | Ty::Skolem(_, _)
                    | Ty::Singleton(_)
                    | _ => {}
                }
            } else if let Some(mut cur_eff) = eff_stack.pop() {
                loop {
                    limits.unify_steps = limits.unify_steps.saturating_add(1);
                    if limits.unify_steps > MAX_UNIFY_STEPS {
                        return false;
                    }
                    match cur_eff {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tail, .. } => cur_eff = tail,
                        EffectRow::Var(rv) => {
                            if effects.escape_sink_row_vars.contains_key(rv) {
                                break;
                            }
                            effects.escape_sink_row_vars.insert(*rv, ());
                            match arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkEffect(next)) => cur_eff = next,
                                _ => break,
                            }
                        }
                    }
                }
            } else if let Some(mut cur_field) = field_stack.pop() {
                loop {
                    limits.unify_steps = limits.unify_steps.saturating_add(1);
                    if limits.unify_steps > MAX_UNIFY_STEPS {
                        return false;
                    }
                    match cur_field {
                        FieldRow::Empty => break,
                        FieldRow::Extend { ty, tail, .. } => {
                            ty_stack.push(ty);
                            cur_field = tail;
                        }
                        FieldRow::Var(rv) => {
                            if effects.escape_sink_row_vars.contains_key(rv) {
                                break;
                            }
                            effects.escape_sink_row_vars.insert(*rv, ());
                            match arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkField(next)) => cur_field = next,
                                Some(RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    ty_stack.push(hom);
                                    break;
                                }
                                _ => break,
                            }
                        }
                    }
                }
            } else {
                return true;
            }
        }
    }

    #[inline]
    fn escape_sink_limit_err(span: &Span) -> Syntax {
        Syntax::error(
            "Type inference exceeded unification complexity limit while tracking escape payloads",
            span,
        )
    }

    /// Marks every reachable `TyVarId` and `RowVarId` inside `root_ty` as
    /// flowing into a dynamically-typed escape sink (`raise`, `warn`,
    /// `k.restart`, `k.try-restart`, or an effectful trait method) with O(1)
    /// memoization and fail-closed `MAX_UNIFY_STEPS` metering.
    pub(in crate::compiler::unify) fn note_ty_escape_sink_vars(
        &mut self,
        root_ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        if matches!(
            root_ty,
            Ty::Unit
                | Ty::Bool
                | Ty::Int
                | Ty::Float
                | Ty::Rat
                | Ty::String
                | Ty::Keyword
                | Ty::Bytes
                | Ty::FloatArray
                | Ty::Regex
                | Ty::Never
                | Ty::Skolem(_, _)
                | Ty::Singleton(_)
        ) {
            return Ok(());
        }
        if let Ty::Var(id) = root_ty {
            if self.effects.escape_sink_ty_vars.contains_key(id) {
                return Ok(());
            }
        }
        let ok = Self::note_escape_sink_worklist(
            &self.arena,
            &mut self.effects,
            &mut self.limits,
            vec![root_ty],
            Vec::new(),
            Vec::new(),
        );
        if ok {
            Ok(())
        } else {
            Err(Self::escape_sink_limit_err(span))
        }
    }

    /// Marks every reachable `RowVarId` inside `row` as flowing into a
    /// dynamically-typed escape sink.
    pub(in crate::compiler::unify) fn note_effect_row_escape_sink_vars(
        &mut self,
        row: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let ok = Self::note_escape_sink_worklist(
            &self.arena,
            &mut self.effects,
            &mut self.limits,
            Vec::new(),
            vec![row],
            Vec::new(),
        );
        if ok {
            Ok(())
        } else {
            Err(Self::escape_sink_limit_err(span))
        }
    }

    /// Propagates escape-sink membership from `id` after `arena.ty_vars[id.0]`
    /// has been linked or given a `RecordConstraint`, logging
    /// `EscapePayload::Ty(Ty::Var(id))` in O(1) with zero cloning.
    /// Returns `false` if `MAX_UNIFY_STEPS` is exceeded.
    #[inline]
    fn propagate_escape_sink_ty_var_raw(&mut self, id: TyVarId) -> bool {
        if self.effects.escape_sink_ty_vars.is_empty()
            || !self.effects.escape_sink_ty_vars.contains_key(&id)
        {
            return true;
        }
        let mut ty_stack: Vec<&Ty> = Vec::new();
        let should_log = match self.arena.ty_vars.get(id.0) {
            Some(TyVarState::Link(target)) => {
                ty_stack.push(target);
                true
            }
            Some(TyVarState::Unbound {
                record: Some(rc), ..
            }) => {
                for fty in rc.fields.values() {
                    ty_stack.push(fty);
                }
                if let Some(ref hom) = rc.homogeneous {
                    ty_stack.push(hom);
                }
                true
            }
            _ => false,
        };
        if !should_log {
            return true;
        }
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects
                .escape_payloads
                .push(EscapePayload::Ty(Ty::Var(id)));
        }
        if ty_stack.is_empty() {
            return true;
        }
        Self::note_escape_sink_worklist(
            &self.arena,
            &mut self.effects,
            &mut self.limits,
            ty_stack,
            Vec::new(),
            Vec::new(),
        )
    }

    /// Fallible wrapper around `propagate_escape_sink_ty_var_raw` returning a
    /// fail-closed complexity error immediately on overflow.
    #[inline]
    pub(in crate::compiler::unify) fn propagate_escape_sink_ty_var(
        &mut self,
        id: TyVarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.propagate_escape_sink_ty_var_raw(id) {
            Ok(())
        } else {
            Err(Self::escape_sink_limit_err(span))
        }
    }

    /// Propagates escape-sink membership from `rv` after `arena.row_vars[rv.0]`
    /// has been linked or given a `homogeneous` element type, logging the row
    /// variable in O(1) with zero cloning. Returns `false` if
    /// `MAX_UNIFY_STEPS` is exceeded.
    #[inline]
    fn propagate_escape_sink_row_var_raw(&mut self, rv: RowVarId) -> bool {
        if self.effects.escape_sink_row_vars.is_empty()
            || !self.effects.escape_sink_row_vars.contains_key(&rv)
        {
            return true;
        }
        let mut ty_stack: Vec<&Ty> = Vec::new();
        let mut eff_stack: Vec<&EffectRow> = Vec::new();
        let mut field_stack: Vec<&FieldRow> = Vec::new();
        let log_payload = match self.arena.row_vars.get(rv.0) {
            Some(RowVarState::LinkEffect(next)) => {
                eff_stack.push(next);
                Some(EscapePayload::EffectRow(EffectRow::Var(rv)))
            }
            Some(RowVarState::LinkField(next)) => {
                field_stack.push(next);
                Some(EscapePayload::FieldRow(FieldRow::Var(rv)))
            }
            Some(RowVarState::UnboundField {
                homogeneous: Some(hom),
                ..
            }) => {
                ty_stack.push(hom);
                Some(EscapePayload::FieldRow(FieldRow::Var(rv)))
            }
            _ => None,
        };
        let Some(payload) = log_payload else {
            return true;
        };
        if !self.effects.effect_scope_stack.is_empty() {
            self.effects.escape_payloads.push(payload);
        }
        Self::note_escape_sink_worklist(
            &self.arena,
            &mut self.effects,
            &mut self.limits,
            ty_stack,
            eff_stack,
            field_stack,
        )
    }

    /// Records a mutation to a pre-existing outer `TyVarId` while inside a
    /// non-root local-effect scope.
    #[inline]
    pub(in crate::compiler::unify) fn note_effect_mutated_ty_var(&mut self, id: TyVarId) {
        if let Some(top) = self.effects.effect_scope_stack.last() {
            if id.0 < top.pre_ty_vars_len {
                self.effects.mutated_ty_vars.push(id);
            }
        }
    }

    /// Records a mutation to a pre-existing outer `RowVarId` while inside a
    /// non-root local-effect scope.
    #[inline]
    pub(in crate::compiler::unify) fn note_effect_mutated_row_var(&mut self, id: RowVarId) {
        if let Some(top) = self.effects.effect_scope_stack.last() {
            if id.0 < top.pre_row_vars_len {
                self.effects.mutated_row_vars.push(id);
            }
        }
    }

    /// Pushes `tag` onto `scope` unless a tag with the same generative `id` is
    /// already present.
    pub(in crate::compiler::unify) fn push_effect_tag_dedup(
        scope: &mut Vec<EffectTag>,
        tag: EffectTag,
    ) {
        if !scope.iter().any(|existing| existing.id == tag.id) {
            scope.push(tag);
        }
    }

    /// Propagates local generative effect tags from a non-scope-closing
    /// `Base::Block` up into the enclosing lexical scope frame, deduplicating
    /// by `EffectTag::id`.
    pub(in crate::compiler::unify) fn propagate_effect_tags_to_parent(
        &mut self,
        tags: Vec<EffectTag>,
    ) {
        if let Some(parent) = self.effects.effect_scope_stack.last_mut() {
            for tag in tags {
                Self::push_effect_tag_dedup(&mut parent.tags, tag);
            }
        }
    }

    #[inline(never)]
    pub(in crate::compiler::unify) fn finish_decl_scope_and_effects_ty(
        &mut self,
        mark: DeclScopeMark,
        res: Result<Ty, Syntax>,
        non_handle_tys: &[&Ty],
        extra_effs: &[&EffectRow],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let frame = self.pop_effect_scope();
        match res {
            Ok(ty) => {
                self.pop_decl_scope(
                    mark,
                    true,
                    Some((frame, &ty, non_handle_tys, extra_effs, eff, span)),
                )?;
                Ok(ty)
            }
            Err(err) => {
                let _ = self.pop_decl_scope(mark, false, None);
                Err(err)
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(in crate::compiler::unify) fn finish_decl_scope_and_effects_unit(
        &mut self,
        mark: DeclScopeMark,
        res: Result<(), Syntax>,
        result_ty: &Ty,
        non_handle_tys: &[&Ty],
        extra_effs: &[&EffectRow],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let frame = self.pop_effect_scope();
        match res {
            Ok(()) => self.pop_decl_scope(
                mark,
                true,
                Some((frame, result_ty, non_handle_tys, extra_effs, eff, span)),
            ),
            Err(err) => {
                let _ = self.pop_decl_scope(mark, false, None);
                Err(err)
            }
        }
    }

    /// Runs `f` inside a nested lexical declaration and effect scope, returning
    /// its inferred `Ty` after rolling back local declarations and verifying
    /// that no local generative `effect` escapes through the returned `Ty`,
    /// `eff`, mutated outer unification variables, or outer `mut` bindings
    /// without its handle.
    pub(in crate::compiler::unify) fn with_decl_scope_and_effects_ty(
        &mut self,
        eff: &EffectRow,
        span: &Span,
        f: impl FnOnce(&mut Self) -> Result<Ty, Syntax>,
    ) -> Result<Ty, Syntax> {
        let mark = self.push_decl_scope();
        self.push_effect_scope();
        let res = f(self);
        self.finish_decl_scope_and_effects_ty(mark, res, &[], &[], eff, span)
    }

    /// Variant of [`with_decl_scope_and_effects_ty`](Self::with_decl_scope_and_effects_ty)
    /// that additionally scans contravariant non-handle-delivering types (such
    /// as lambda parameters) and extra enclosing effect rows (such as `handle`
    /// `body_eff`).
    pub(in crate::compiler::unify) fn with_decl_scope_and_effects_ty_extra(
        &mut self,
        eff: &EffectRow,
        non_handle_tys: &[&Ty],
        extra_effs: &[&EffectRow],
        span: &Span,
        f: impl FnOnce(&mut Self) -> Result<Ty, Syntax>,
    ) -> Result<Ty, Syntax> {
        let mark = self.push_decl_scope();
        self.push_effect_scope();
        let res = f(self);
        self.finish_decl_scope_and_effects_ty(mark, res, non_handle_tys, extra_effs, eff, span)
    }

    /// Runs `f` inside a nested lexical declaration and effect scope checked
    /// against an externally known `result_ty` (such as bidirectional checking
    /// or `ScopedDefer`'s `Ty::Unit`), popping both scopes on success and error
    /// and rejecting any escaping local generative `effect`.
    pub(in crate::compiler::unify) fn with_decl_scope_and_effects_unit(
        &mut self,
        result_ty: &Ty,
        eff: &EffectRow,
        span: &Span,
        f: impl FnOnce(&mut Self) -> Result<(), Syntax>,
    ) -> Result<(), Syntax> {
        let mark = self.push_decl_scope();
        self.push_effect_scope();
        let res = f(self);
        self.finish_decl_scope_and_effects_unit(mark, res, result_ty, &[], &[], eff, span)
    }

    /// Variant of [`with_decl_scope_and_effects_unit`](Self::with_decl_scope_and_effects_unit)
    /// that additionally scans contravariant non-handle-delivering types (such
    /// as bidirectional lambda `exp_arg`) and extra enclosing effect rows.
    pub(in crate::compiler::unify) fn with_decl_scope_and_effects_unit_extra(
        &mut self,
        result_ty: &Ty,
        eff: &EffectRow,
        non_handle_tys: &[&Ty],
        extra_effs: &[&EffectRow],
        span: &Span,
        f: impl FnOnce(&mut Self) -> Result<(), Syntax>,
    ) -> Result<(), Syntax> {
        let mark = self.push_decl_scope();
        self.push_effect_scope();
        let res = f(self);
        self.finish_decl_scope_and_effects_unit(
            mark,
            res,
            result_ty,
            non_handle_tys,
            extra_effs,
            eff,
            span,
        )
    }

    /// Enables opt-in side-table recording for editor/LSP inspection.
    pub(crate) fn enable_side_table(&mut self) {
        self.trackers.side_table = Some(Box::new(RawSideTable::default()));
    }

    /// Finalizes the opt-in [`TypedSideTable`] after type-checking by pruning
    /// all captured expression types and field projections against the final
    /// unification substitution.
    pub(crate) fn finish_side_table(&self) -> TypedSideTable {
        let Some(ref raw) = self.trackers.side_table else {
            return TypedSideTable::default();
        };
        let expr_types = raw
            .expr_types
            .iter()
            .map(|(&k, ty)| (k, self.resolve_ty(ty)))
            .collect();
        let field_resolutions = raw
            .field_resolutions
            .iter()
            .map(|(&k, res)| {
                let resolved = match res {
                    RawFieldResolution::ModuleExport { field, scheme } => {
                        FieldResolution::ModuleExport {
                            field: field.clone(),
                            scheme: Box::new(self.resolve_scheme(scheme)),
                        }
                    }
                    RawFieldResolution::RecordField { field, ty } => {
                        FieldResolution::RecordField {
                            field: field.clone(),
                            ty: self.resolve_ty(ty),
                        }
                    }
                };
                (k, resolved)
            })
            .collect();
        TypedSideTable {
            expr_types,
            field_resolutions,
        }
    }

    /// Formats the canonical polymorphic Hindley-Milner signature of a built-in
    /// VM primitive (used by LSP hovers, completions, and signature help).
    pub(crate) fn builtin_signature(builtin: crate::common::Builtin) -> String {
        #[cfg(feature = "std")]
        {
            static CACHE: std::sync::OnceLock<
                HashMap<crate::common::Builtin, String>,
            > = std::sync::OnceLock::new();
            let map = CACHE.get_or_init(|| {
                let meta = HoistMeta::default();
                let mut unifier = Unifier::new(&meta);
                let mut table = HashMap::with_capacity(crate::common::Builtin::ALL.len());
                for spec in crate::common::Builtin::ALL {
                    unifier.arena.level += 1;
                    let ty = unifier.infer_builtin(spec.builtin);
                    unifier.arena.level -= 1;
                    table.insert(spec.builtin, unifier.generalize_unbounded(&ty).to_string());
                }
                table
            });
            if let Some(sig) = map.get(&builtin) {
                return sig.clone();
            }
        }
        let meta = HoistMeta::default();
        let mut unifier = Unifier::new(&meta);
        unifier.arena.level += 1;
        let ty = unifier.infer_builtin(builtin);
        unifier.arena.level -= 1;
        unifier.generalize_unbounded(&ty).to_string()
    }

    /// Infers and verifies the static type and residual effect row of a hoisted
    /// [`SST`] program using KikkoScript's canonical Hybrid B type system
    /// (strict Hindley-Milner + Leijen Scoped Labels + Koka Effect Rows +
    /// explicit opt-in `A | B` unions + flow-sensitive occurrence typing).
    pub fn check(sst: &Spanned<SST>, meta: &HoistMeta) -> Result<InferredType, Syntax> {
        Ok(Self::check_with_global_tys_and_resolutions(sst, meta, &BTreeMap::new())?.0)
    }

    /// Infers and verifies the static type and residual effect row of a hoisted
    /// [`SST`] program with statically typed host globals, returning both the
    /// set of `Lit::Decimal` span keys that resolved to `Ty::Float` and the
    /// compiled [`TraitPlan`] for static dictionary elaboration.
    pub(crate) fn check_with_global_tys_and_resolutions(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
    ) -> Result<(InferredType, HashSet<crate::common::SpanKey>, TraitPlan, usize), Syntax> {
        Self::check_with_globals_and_env_schemes(sst, meta, global_tys, None)
    }

    /// Like [`Unifier::check_with_global_tys_and_resolutions`], optionally
    /// registering polymorphic field schemes on a wrapper lambda parameter
    /// (used by REPL [`Session`](crate::Session) wrappers so persisted prelude
    /// functions like `assert-eq`, `map`, and `fold` stay polymorphic during
    /// static trait and boundary-contract elaboration).
    pub(crate) fn check_with_globals_and_env_schemes(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
        env_schemes: Option<(&str, &HashMap<String, Scheme>, Option<&crate::compiler::interface::ModuleInterface>)>,
    ) -> Result<(InferredType, HashSet<crate::common::SpanKey>, TraitPlan, usize), Syntax> {
        Self::check_with_globals_effects_and_env_schemes(
            sst,
            meta,
            global_tys,
            &BTreeMap::new(),
            env_schemes,
        )
    }

    /// Like [`Unifier::check_with_globals_and_env_schemes`], also importing
    /// persisted user module schemes and optionally extracting resolved
    /// top-level value and module schemes for REPL [`Session`](crate::Session)
    /// persistence.
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    pub(crate) fn check_session_with_env_schemes(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
        env_param_name: &str,
        env_schemes: &HashMap<String, Scheme>,
        env_module_schemes: &HashMap<String, SessionModuleSchemes>,
        std_bundle: Option<&crate::compiler::interface::ModuleInterface>,
        extract_names: Option<&[String]>,
        initial_provenance: SessionProvenance<'_>,
        hist_stmt_count: usize,
    ) -> Result<
        (
            InferredType,
            HashSet<crate::common::SpanKey>,
            TraitPlan,
            usize,
            SessionExtractedSchemes,
        ),
        Syntax,
    > {
        Self::check_with_globals_effects_and_env_schemes_inner(
            sst,
            meta,
            global_tys,
            &BTreeMap::new(),
            Some((env_param_name, env_schemes, env_module_schemes, std_bundle)),
            extract_names,
            initial_provenance,
            hist_stmt_count,
        )
    }

    /// Like [`Unifier::check_with_globals_and_env_schemes`], also checking any
    /// residual (unhandled) user-declared effects escaping to the host against
    /// `host_effect_sigs` (`effect_name -> (arg_ty, ret_ty)`).
    pub(crate) fn check_with_globals_effects_and_env_schemes(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
        host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
        env_schemes: Option<(&str, &HashMap<String, Scheme>, Option<&crate::compiler::interface::ModuleInterface>)>,
    ) -> Result<(InferredType, HashSet<crate::common::SpanKey>, TraitPlan, usize), Syntax> {
        let empty_mods: HashMap<String, SessionModuleSchemes> = HashMap::new();
        let env_opt = env_schemes.map(|(n, m, b)| (n, m, &empty_mods, b));
        let (inferred, floats, plan, next_sym, _) =
            Self::check_with_globals_effects_and_env_schemes_inner(
                sst,
                meta,
                global_tys,
                host_effect_sigs,
                env_opt,
                None,
                SessionProvenance::non_session(),
                0,
            )?;
        Ok((inferred, floats, plan, next_sym))
    }

    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    fn check_with_globals_effects_and_env_schemes_inner(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
        host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
        env_schemes: Option<(
            &str,
            &HashMap<String, Scheme>,
            &HashMap<String, SessionModuleSchemes>,
            Option<&crate::compiler::interface::ModuleInterface>,
        )>,
        extract_names: Option<&[String]>,
        initial_provenance: SessionProvenance<'_>,
        hist_stmt_count: usize,
    ) -> Result<
        (
            InferredType,
            HashSet<crate::common::SpanKey>,
            TraitPlan,
            usize,
            SessionExtractedSchemes,
        ),
        Syntax,
    > {
        let mut unifier = Unifier::new(meta);
        unifier.scopes.next_local_mod_id = initial_provenance.next_local_mod_id;
        unifier.scopes.next_decl_scope_id = initial_provenance.next_decl_scope_id;
        unifier.scopes.next_top_type_id = initial_provenance.next_top_type_id;
        unifier.scopes.session_top_type_mode =
            initial_provenance.is_session && !initial_provenance.is_builtin_std;
        unifier.scopes.session_dep_capture_enabled = initial_provenance.is_session;
        if initial_provenance.is_builtin_std {
            unifier.scopes.module_provenance_prefix = String::new();
        }
        if let Some(pinned) = initial_provenance.pinned_type_qnames {
            unifier.scopes.pinned_type_qnames = pinned.clone();
        }
        unifier.effects.next_effect_id = initial_provenance.next_effect_id.max(100);

        let root_eff = unifier.fresh_effect_row();
        let target = if !global_tys.is_empty()
            || env_schemes.is_some_and(|(_, m, ms, b)| !m.is_empty() || !ms.is_empty() || b.is_some())
        {
            if let SST::ScopedLambda(outer) = &sst.item {
                let mut param_syms = Vec::new();
                collect_wrapper_param_syms(&outer.arg.item, &mut param_syms);
                for sym in param_syms {
                    if let Some(name) = meta.symbol_names.get(&sym) {
                        let lookup_name = name
                            .strip_prefix(crate::prelude::HOST_GLOBAL_PARAM_PREFIX)
                            .unwrap_or(name.as_str());
                        if let Some(template_ty) = global_tys.get(lookup_name) {
                            // If this global is a HostModule record, register
                            // per-field polymorphic schemes so raw/polymorphic
                            // host methods can be instantiated at multiple types.
                            if let Ty::Record(row) = template_ty {
                                let (fields, tail) = row.flatten();
                                if tail.is_none() {
                                    let mut field_schemes = HashMap::new();
                                    for (fname, fty) in &fields {
                                        let sch = unifier.template_ty_to_scheme(fty);
                                        field_schemes.insert(fname.clone(), sch);
                                    }
                                    unifier.scopes.modules.insert(
                                        sym,
                                        Arc::new(ModuleExports::from_schemes(field_schemes)),
                                    );
                                }
                            }
                            let scheme = unifier.template_ty_to_scheme(template_ty);
                            unifier.scopes.env.insert(sym, scheme);
                        }
                        if let Some((env_param_name, scheme_map, mod_scheme_map, std_bundle)) =
                            env_schemes
                        {
                            if name == env_param_name
                                && (!scheme_map.is_empty()
                                    || !mod_scheme_map.is_empty()
                                    || std_bundle.is_some())
                            {
                                if !unifier.scopes.env.contains_key(&sym) {
                                    let fresh = unifier.fresh_ty_var(VarKind::Any);
                                    unifier.scopes.env.insert(sym, Scheme::mono(fresh));
                                }
                                if !scheme_map.is_empty() {
                                    let mut import_ctx = ModuleImportCtx::default();
                                    let mut imported: Vec<(String, Scheme)> =
                                        Vec::with_capacity(scheme_map.len());
                                    for (fname, ext_sch) in scheme_map {
                                        let imp = unifier.import_scheme_with_ctx(
                                            ext_sch,
                                            &mut import_ctx,
                                            &sst.span,
                                        )?;
                                        if let Ty::EffectHandle { ref tag, .. } = imp.ty {
                                            if !imp.ty_vars.is_empty() {
                                                unifier
                                                    .effects
                                                    .poly_effect_schemes
                                                    .insert(tag.clone(), imp.clone());
                                            }
                                            unifier.insert_scoped_effect_tag_by_name(
                                                fname.clone(),
                                                tag.clone(),
                                            );
                                        }
                                        imported.push((fname.clone(), imp));
                                    }
                                    let mut entry = unifier
                                        .scopes
                                        .modules
                                        .get(&sym)
                                        .cloned()
                                        .unwrap_or_else(|| Arc::new(ModuleExports::default()));
                                    let inner = Arc::make_mut(&mut entry).data_mut();
                                    if imported.iter().any(|(_, sch)| {
                                        !sch.trait_bounds.is_empty()
                                            || matches!(
                                                unifier.prune_ty(&sch.ty),
                                                Ty::Named(ref qn, _)
                                                    if qn == STD_MAP_PATH_MODULE_TY_NAME
                                            )
                                    }) {
                                        inner.has_opaque_module_ty_in_subtree = true;
                                    }
                                    inner.schemes.extend(imported);
                                    unifier.scopes.modules.insert(sym, entry);
                                }
                                if !mod_scheme_map.is_empty() {
                                    let mut import_ctx = ModuleImportCtx::default();
                                    let mut imported_mods: Vec<(String, Arc<ModuleExports>)> =
                                        Vec::new();
                                    let mut root_path_exports: Vec<(String, u8)> = Vec::new();
                                    let mut root_trait_types: Vec<ImportedSessionTypeEntry> =
                                        Vec::new();
                                    let mut root_unconstrained_effects: Vec<String> = Vec::new();
                                    for (mname, smods) in mod_scheme_map {
                                        if mname == env_param_name {
                                            root_path_exports.extend(
                                                smods
                                                    .std_map_path_exports
                                                    .iter()
                                                    .map(|(k, &v)| (k.clone(), v)),
                                            );
                                            if !smods.imported_type_defs.is_empty()
                                                || !smods.imported_canonical_type_defs.is_empty()
                                            {
                                                root_trait_types.extend(
                                                    unifier.import_session_type_defs(
                                                        &smods.imported_type_defs,
                                                        &smods.imported_canonical_type_defs,
                                                        smods.imported_ctor_owners.as_ref(),
                                                    ),
                                                );
                                            }
                                            root_unconstrained_effects.extend(
                                                smods.unconstrained_effect_names.iter().cloned(),
                                            );
                                        } else {
                                            imported_mods.push((
                                                mname.clone(),
                                                unifier.import_session_module_schemes(
                                                    smods,
                                                    &mut import_ctx,
                                                    &sst.span,
                                                )?,
                                            ));
                                        }
                                    }
                                    root_unconstrained_effects.sort();
                                    root_unconstrained_effects.dedup();
                                    let mut root_effect_schemes: Vec<(String, Scheme)> = Vec::new();
                                    for eff_name in root_unconstrained_effects {
                                        if scheme_map.contains_key(&eff_name) {
                                            continue;
                                        }
                                        let tag = unifier.fresh_effect_tag(eff_name.clone());
                                        let arg = unifier.fresh_ty_var(VarKind::Any);
                                        let ret = unifier.fresh_ty_var(VarKind::Any);
                                        unifier.effects.effect_tag_handles.insert(
                                            tag.clone(),
                                            (arg.clone(), ret.clone(), sst.span.clone()),
                                        );
                                        unifier.insert_scoped_effect_tag_by_name(
                                            eff_name.clone(),
                                            tag.clone(),
                                        );
                                        let eff_ty = unifier.box_mono_ty(Ty::EffectHandle {
                                            tag,
                                            arg: Box::new(arg),
                                            ret: Box::new(ret),
                                        });
                                        root_effect_schemes.push((eff_name, Scheme::mono(eff_ty)));
                                    }
                                    let mut entry = unifier
                                        .scopes
                                        .modules
                                        .get(&sym)
                                        .cloned()
                                        .unwrap_or_else(|| Arc::new(ModuleExports::default()));
                                    let inner = Arc::make_mut(&mut entry).data_mut();
                                    for (eff_name, eff_scheme) in root_effect_schemes {
                                        inner.schemes.insert(eff_name, eff_scheme);
                                    }
                                    for (k, kind) in root_path_exports {
                                        inner.has_std_map_path_in_subtree = true;
                                        if matches!(kind, 1..=3) {
                                            inner.has_opaque_module_ty_in_subtree = true;
                                        }
                                        inner.std_map_path_exports.insert(k, kind);
                                    }
                                    for (tname, entry_val) in root_trait_types {
                                        inner.traits.types.insert(tname, entry_val);
                                    }
                                    for (mname, sub_exports) in imported_mods {
                                        inner.has_std_map_path_in_subtree |=
                                            sub_exports.has_std_map_path_in_subtree;
                                        inner.has_opaque_module_ty_in_subtree |=
                                            sub_exports.has_opaque_module_ty_in_subtree;
                                        if sub_exports.has_opaque_module_ty_in_subtree {
                                            inner.schemes.insert(
                                                mname.clone(),
                                                Scheme::mono(std_map_path_module_ty()),
                                            );
                                        }
                                        inner.nested.insert(mname, sub_exports);
                                    }
                                    unifier.scopes.modules.insert(sym, entry);
                                }
                                if let Some(bundle) = std_bundle {
                                    let mut std_ctx = Self::new_import_ctx(bundle);
                                    let std_exports = unifier.import_module_interface_exports(
                                        bundle,
                                        Some(sym),
                                        &["std".to_string()],
                                        &mut std_ctx,
                                        None,
                                        &sst.span,
                                    )?;
                                    let mut entry = unifier
                                        .scopes
                                        .modules
                                        .get(&sym)
                                        .cloned()
                                        .unwrap_or_else(|| Arc::new(ModuleExports::default()));
                                    let inner = Arc::make_mut(&mut entry).data_mut();
                                    inner.has_contracts_in_subtree |=
                                        std_exports.has_contracts_in_subtree;
                                    inner.has_std_map_path_in_subtree |=
                                        std_exports.has_std_map_path_in_subtree;
                                    inner.has_opaque_module_ty_in_subtree |=
                                        std_exports.has_opaque_module_ty_in_subtree;
                                    if std_exports.has_opaque_module_ty_in_subtree {
                                        inner.schemes.insert(
                                            "std".to_string(),
                                            Scheme::mono(std_map_path_module_ty()),
                                        );
                                    }
                                    inner.nested.insert("std".to_string(), std_exports);
                                    unifier.scopes.modules.insert(sym, entry);
                                }
                            }
                        }
                    }
                }
                outer.body.as_ref()
            } else {
                sst
            }
        } else {
            sst
        };

        if extract_names.is_none()
            && env_schemes.is_some_and(|(name, _, _, _)| name == "__repl_env")
        {
            use crate::construct::tree::Base;
            if let SST::Base(Base::Block(stmts)) = &target.item {
                if let Some(last) = stmts.last() {
                    if let SST::Base(Base::Tuple(elems)) = &last.item {
                        if elems.len() == 2
                            && matches!(
                                &elems[0].item,
                                SST::Base(Base::Symbol(rs))
                                    if meta.symbol_names.get(rs).map(String::as_str)
                                        == Some("__repl_result")
                            )
                            && matches!(&elems[1].item, SST::Base(Base::Record(_)))
                        {
                            unifier.scopes.session_export_record_ptr =
                                Some(&elems[1] as *const Spanned<SST> as usize);
                        }
                    }
                }
            }
        }

        if unifier.scopes.session_dep_capture_enabled || extract_names.is_some() {
            let (syms, overflowed) = Self::collect_session_root_syms(target);
            if overflowed {
                return Err(Syntax::error(
                    "Session root scope traversal exceeded complexity limit",
                    &target.span,
                ));
            }
            if unifier.scopes.session_dep_capture_enabled {
                unifier.scopes.session_root_syms = syms;
            }
        }

        unifier.arena.level += 1;
        let ty = unifier.infer(target, &root_eff)?;
        unifier.arena.level -= 1;

        let (mut top_wanted, top_smartmatches, top_tuple_indices) = unifier.pop_wanted_frame();
        unifier.finalize_top_level_deferred(
            top_smartmatches,
            top_tuple_indices,
            &mut top_wanted,
        )?;
        unifier.verify_residual_host_effects(&root_eff, host_effect_sigs)?;
        unifier.improve_wanted_slice(&top_wanted)?;
        let scheme = unifier.generalize_checked(&ty, &target.span)?;
        let _ = unifier.resolve_wanted_for_scope(top_wanted, None, None, None, true)?;
        unifier.verify_residual_host_effects(&root_eff, host_effect_sigs)?;

        for (&sym, sch) in &unifier.scopes.env {
            if !sch.trait_bounds.is_empty() {
                unifier.traits.trait_plan.constrained_syms.insert(sym);
            }
        }
        let fn_dict_keys: Vec<UniqueSymbol> = unifier
            .traits
            .trait_plan
            .fn_dict_params
            .keys()
            .copied()
            .collect();
        for sym in fn_dict_keys {
            unifier.traits.trait_plan.constrained_syms.insert(sym);
        }
        let extracted = if let Some(names) = extract_names {
            let (extracted, non_constrained_export_names) =
                unifier.extract_session_schemes(target, meta, names, hist_stmt_count);
            if !non_constrained_export_names.is_empty() {
                unifier.traits.trait_plan.constrained_syms.retain(|sym| {
                    meta.symbol_names
                        .get(sym)
                        .is_none_or(|n| !non_constrained_export_names.contains(n))
                });
                unifier.traits.trait_plan.fn_dict_params.retain(|sym, _| {
                    meta.symbol_names
                        .get(sym)
                        .is_none_or(|n| !non_constrained_export_names.contains(n))
                });
            }
            extracted
        } else {
            SessionExtractedSchemes::default()
        };
        let float_spans = unifier.collect_decimal_float_spans();
        unifier.traits.trait_plan.field_slots = unifier.collect_field_slots();
        let resolved_eff = unifier.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        Ok((
            InferredType { scheme, effects },
            float_spans,
            unifier.traits.trait_plan,
            unifier.traits.next_synthetic_sym,
            extracted,
        ))
    }

    fn portable_type_def_cost_capped(
        ptdef: &crate::compiler::interface::PortableTypeDef,
        extra_ctors_len: usize,
        cap: usize,
    ) -> usize {
        use crate::compiler::interface::PortableTypeDef;
        if cap == 0 {
            return 0;
        }
        let mut total = 1usize.saturating_add(extra_ctors_len.saturating_mul(2));
        if total >= cap {
            return cap;
        }
        match ptdef {
            PortableTypeDef::Adt(adt) => {
                total = total
                    .saturating_add(cost::str_cost(&adt.name))
                    .saturating_add(cost::str_cost(&adt.qualified_name));
                if total >= cap {
                    return cap;
                }
                for cname in &adt.ctor_order {
                    total = total.saturating_add(cost::str_cost(cname));
                    if total >= cap {
                        return cap;
                    }
                }
                for (cname, payload) in &adt.constructors {
                    total = total.saturating_add(cost::str_cost(cname));
                    if total >= cap {
                        return cap;
                    }
                    if let Some(p) = payload {
                        total = total.saturating_add(cost::portable_type_expr_cost_capped(
                            p,
                            cap.saturating_sub(total),
                        ));
                        if total >= cap {
                            return cap;
                        }
                    }
                }
            }
            PortableTypeDef::Record(rec) => {
                total = total
                    .saturating_add(cost::str_cost(&rec.name))
                    .saturating_add(cost::str_cost(&rec.qualified_name));
                if let Some(ref cf) = rec.contract_field_name {
                    total = total.saturating_add(cost::str_cost(cf));
                }
                if total >= cap {
                    return cap;
                }
                for (fname, fte) in &rec.fields {
                    total = total.saturating_add(cost::str_cost(fname));
                    if total >= cap {
                        return cap;
                    }
                    total = total.saturating_add(cost::portable_type_expr_cost_capped(
                        fte,
                        cap.saturating_sub(total),
                    ));
                    if total >= cap {
                        return cap;
                    }
                }
                for (dname, dval) in &rec.defaults {
                    total = total.saturating_add(cost::str_cost(dname));
                    if total >= cap {
                        return cap;
                    }
                    total = total.saturating_add(dval.cost_capped(cap.saturating_sub(total)));
                    if total >= cap {
                        return cap;
                    }
                }
            }
            PortableTypeDef::Alias {
                name,
                qualified_name,
                target,
                ..
            } => {
                total = total
                    .saturating_add(cost::str_cost(name))
                    .saturating_add(cost::str_cost(qualified_name));
                if total >= cap {
                    return cap;
                }
                total = total.saturating_add(cost::portable_type_expr_cost_capped(
                    target,
                    cap.saturating_sub(total),
                ));
            }
            PortableTypeDef::Contract {
                name,
                qualified_name,
                base,
                check_field_name,
                ..
            } => {
                total = total
                    .saturating_add(cost::str_cost(name))
                    .saturating_add(cost::str_cost(qualified_name))
                    .saturating_add(cost::str_cost(check_field_name));
                if total >= cap {
                    return cap;
                }
                total = total.saturating_add(cost::portable_type_expr_cost_capped(
                    base,
                    cap.saturating_sub(total),
                ));
            }
        }
        total.min(cap)
    }

    fn import_session_type_defs(
        &mut self,
        imported_type_defs: &BTreeMap<String, crate::compiler::interface::PortableTypeDef>,
        imported_canonical_type_defs: &BTreeMap<
            String,
            crate::compiler::interface::PortableTypeDef,
        >,
        imported_ctor_owners: Option<&BTreeMap<String, String>>,
    ) -> Vec<ImportedSessionTypeEntry> {
        use crate::compiler::interface::{PortableRecordDef, PortableTypeDef};

        let mut import_budget = (self.limits.resolve_type_budget / 2).min(MAX_SESSION_IMPORT_COST);
        let mut canonical_imported = 0usize;
        let mut any_inserted = false;
        // Seed canonical built-in definitions first, exempt from user
        // cardinality and import-budget caps so early-lexicographical user
        // definitions can never starve built-in nominal identity checks.
        for (qname, ptdef) in imported_canonical_type_defs {
            if qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
                || is_sentinel_or_reserved_qname(qname)
                || matches!(
                    ptdef,
                    PortableTypeDef::Contract { .. }
                        | PortableTypeDef::Record(PortableRecordDef {
                            contract_field_name: Some(_),
                            ..
                        })
                )
                || portable_type_def_has_generative_effects(ptdef)
            {
                continue;
            }
            let tdef = TypeDef::from_portable(ptdef, None, &[]);
            self.scopes
                .canonical_type_defs
                .entry(qname.clone())
                .or_insert(tdef);
            any_inserted = true;
        }
        for (qname, ptdef) in imported_canonical_type_defs {
            if !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                continue;
            }
            if canonical_imported >= MAX_SESSION_CANONICAL_TYPE_DEFS {
                break;
            }
            if is_sentinel_or_reserved_qname(qname)
                || matches!(
                    ptdef,
                    PortableTypeDef::Contract { .. }
                        | PortableTypeDef::Record(PortableRecordDef {
                            contract_field_name: Some(_),
                            ..
                        })
                )
                || portable_type_def_has_generative_effects(ptdef)
            {
                continue;
            }
            let def_cost = Self::portable_type_def_cost_capped(
                ptdef,
                0,
                import_budget.saturating_add(1),
            )
            .saturating_add(cost::str_cost(qname));
            if def_cost > import_budget {
                import_budget = 0;
                break;
            }
            import_budget -= def_cost;
            canonical_imported += 1;
            let tdef = TypeDef::from_portable(ptdef, None, &[]);
            self.scopes
                .canonical_type_defs
                .entry(qname.clone())
                .or_insert(tdef);
            any_inserted = true;
        }

        let mut env_types: Vec<ImportedSessionTypeEntry> = Vec::new();
        for (local_name, ptdef) in imported_type_defs {
            if crate::common::is_reserved_builtin_type_name(local_name)
                || matches!(
                    ptdef,
                    PortableTypeDef::Contract { .. }
                        | PortableTypeDef::Record(PortableRecordDef {
                            contract_field_name: Some(_),
                            ..
                        })
                )
                || portable_type_def_has_generative_effects(ptdef)
            {
                continue;
            }
            let extra_ctors = match ptdef {
                PortableTypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => adt.ctor_order.len(),
                _ => 0,
            };
            let def_cost = Self::portable_type_def_cost_capped(
                ptdef,
                extra_ctors,
                import_budget.saturating_add(1),
            )
            .saturating_add(cost::str_cost(local_name));
            if def_cost > import_budget {
                break;
            }
            import_budget -= def_cost;
            let tdef = TypeDef::from_portable(ptdef, None, &[]);
            let ctors: Vec<(String, String)> = match &tdef {
                TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => adt
                    .ctor_order
                    .iter()
                    .filter(|c| {
                        imported_ctor_owners.is_none_or(|owners| {
                            owners.get(c.as_str()).map(String::as_str)
                                == Some(adt.qualified_name.as_str())
                        })
                    })
                    .map(|c| (c.clone(), local_name.clone()))
                    .collect(),
                _ => Vec::new(),
            };
            let qname = tdef.qualified_name();
            let is_builtin_canonical = !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP);
            if !is_sentinel_or_reserved_qname(qname)
                && (is_builtin_canonical
                    || self.scopes.canonical_type_defs.contains_key(qname)
                    || canonical_imported < MAX_SESSION_CANONICAL_TYPE_DEFS)
            {
                if !is_builtin_canonical && !self.scopes.canonical_type_defs.contains_key(qname) {
                    canonical_imported += 1;
                }
                self.scopes
                    .canonical_type_defs
                    .entry(qname.to_string())
                    .or_insert_with(|| tdef.clone());
            }
            self.scopes.type_defs.insert(local_name.clone(), tdef.clone());
            for (ctor, adt) in &ctors {
                self.scopes.ctor_to_adt.insert(ctor.clone(), adt.clone());
            }
            env_types.push((local_name.clone(), (tdef, ctors)));
            any_inserted = true;
        }

        if any_inserted {
            self.bump_variance_epoch();
        }
        env_types
    }

    fn import_session_module_schemes(
        &mut self,
        smods: &SessionModuleSchemes,
        ctx: &mut ModuleImportCtx,
        span: &crate::common::Span,
    ) -> Result<Arc<ModuleExports>, Syntax> {
        let mut schemes = HashMap::new();
        for (fname, ext_sch) in &smods.schemes {
            schemes.insert(fname.clone(), self.import_scheme_with_ctx(ext_sch, ctx, span)?);
        }
        let mut nested = HashMap::new();
        for (sub_name, sub_mods) in &smods.nested {
            nested.insert(
                sub_name.clone(),
                self.import_session_module_schemes(sub_mods, ctx, span)?,
            );
        }
        let has_std_map_path_in_subtree = smods.truncated_opaque
            || !smods.std_map_path_exports.is_empty()
            || nested.values().any(|sub| sub.has_std_map_path_in_subtree);
        let has_opaque_module_ty_in_subtree = smods.truncated_opaque
            || has_std_map_path_exports(&smods.std_map_path_exports)
            || schemes.values().any(|sch| {
                !sch.trait_bounds.is_empty()
                    || matches!(
                        self.prune_ty(&sch.ty),
                        Ty::Named(ref qn, _) if qn == STD_MAP_PATH_MODULE_TY_NAME
                    )
            })
            || nested
                .values()
                .any(|sub| sub.has_opaque_module_ty_in_subtree);
        Ok(Arc::new(ModuleExports::new(
            ModuleExportsData {
                schemes,
                nested,
                std_map_path_exports: smods.std_map_path_exports.clone(),
                has_std_map_path_in_subtree,
                has_opaque_module_ty_in_subtree,
                ..ModuleExportsData::default()
            },
            ModuleOrigin::PersistedUser,
        )))
    }

    /// Semantically checks whether a value of type `ty` may hold or alias
    /// `__StdMapPathModule` (or an opaque supertype such as `not Int`,
    /// `Int | not Int`, a type variable, a missing/opaque nominal type, or any
    /// compound/nominal container transitively containing one).
    /// Uses cycle tracking and a bounded step budget that fails closed to `true`.
    pub(crate) fn ty_may_contain_std_map_path_module(&self, ty: &Ty) -> bool {
        self.ty_may_contain_std_map_path_module_inner(ty, true)
    }

    fn ty_may_contain_std_map_path_module_inner(&self, ty: &Ty, count_ty_vars: bool) -> bool {
        const MAX_STEPS: usize = 4096;
        let mut ty_stack: Vec<&Ty> = vec![ty];
        let mut pte_stack: Vec<(&PortableTypeExpr, usize)> = Vec::new();
        let mut visited_named: HashSet<String> = HashSet::new();
        let mut visited_vars: HashSet<TyVarId> = HashSet::new();
        let mut visited_rows: HashSet<RowVarId> = HashSet::new();
        let mut visited_effects: HashSet<EffectTag> = HashSet::new();
        let mut steps = 0usize;

        fn push_type_def<'a>(
            def: &'a TypeDef,
            pte_stack: &mut Vec<(&'a PortableTypeExpr, usize)>,
        ) -> bool {
            match def {
                TypeDef::Adt(adt) => {
                    if adt.is_opaque && adt.sealed {
                        return true;
                    }
                    for payload in adt.constructors.values().flatten() {
                        pte_stack.push((payload, adt.param_count));
                    }
                    false
                }
                TypeDef::Record(rec) => {
                    if rec.is_opaque && rec.sealed {
                        return true;
                    }
                    for (_, fte) in &rec.fields {
                        pte_stack.push((fte, rec.param_count));
                    }
                    false
                }
                TypeDef::Alias {
                    param_count,
                    target,
                    ..
                } => {
                    pte_stack.push((target, *param_count));
                    false
                }
                TypeDef::Contract {
                    param_count, base, ..
                } => {
                    pte_stack.push((base, *param_count));
                    false
                }
            }
        }

        while !ty_stack.is_empty() || !pte_stack.is_empty() {
            if let Some(cur) = ty_stack.pop() {
                steps += 1;
                if steps > MAX_STEPS {
                    return true;
                }
                match cur {
                    Ty::Named(qname, args) => {
                        if qname == STD_MAP_PATH_MODULE_TY_NAME
                            || qname == OPAQUE_SESSION_VALUE_TY_NAME
                        {
                            return true;
                        }
                        for a in args {
                            ty_stack.push(a);
                        }
                        if crate::common::builtin_type_arity(qname).is_none()
                            && visited_named.insert(qname.clone())
                        {
                            let def_opt = self
                                .lookup_canonical_type_def(qname)
                                .or_else(|| self.scopes.type_defs.get(qname));
                            let Some(def) = def_opt else {
                                return true;
                            };
                            if push_type_def(def, &mut pte_stack) {
                                return true;
                            }
                        }
                    }
                    Ty::Neg(_) | Ty::Skolem(_, _) => return true,
                    Ty::Var(id) => {
                        if visited_vars.insert(*id) {
                            match self.arena.ty_vars.get(id.0) {
                                Some(TyVarState::Link(next)) => ty_stack.push(next),
                                _ => {
                                    if count_ty_vars {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    Ty::List(e) | Ty::Set(e) => ty_stack.push(e),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Function { arg, ret, effect } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        let mut er = effect;
                        loop {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return true;
                            }
                            match er {
                                EffectRow::Empty => break,
                                EffectRow::Extend { tag, tail } => {
                                    if tag.id >= 100 && visited_effects.insert(tag.clone()) {
                                        if let Some((eff_arg, eff_ret, _)) =
                                            self.effects.effect_tag_handles.get(tag)
                                        {
                                            ty_stack.push(eff_arg);
                                            ty_stack.push(eff_ret);
                                        } else {
                                            return true;
                                        }
                                    }
                                    er = tail;
                                }
                                EffectRow::Var(rv) => {
                                    if !visited_rows.insert(*rv) {
                                        break;
                                    }
                                    match self.arena.row_vars.get(rv.0) {
                                        Some(RowVarState::LinkEffect(next)) => er = next,
                                        _ => {
                                            if count_ty_vars {
                                                return true;
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Ty::EffectHandle { tag, arg, ret } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        if tag.id >= 100 && visited_effects.insert(tag.clone()) {
                            if let Some((eff_arg, eff_ret, _)) =
                                self.effects.effect_tag_handles.get(tag)
                            {
                                ty_stack.push(eff_arg);
                                ty_stack.push(eff_ret);
                            } else {
                                return true;
                            }
                        }
                    }
                    Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        let mut fr = row;
                        loop {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return true;
                            }
                            match fr {
                                FieldRow::Empty => break,
                                FieldRow::Extend { ty, tail, .. } => {
                                    ty_stack.push(ty);
                                    fr = tail;
                                }
                                FieldRow::Var(rv) => {
                                    if !visited_rows.insert(*rv) {
                                        break;
                                    }
                                    match self.arena.row_vars.get(rv.0) {
                                        Some(RowVarState::LinkField(next)) => fr = next,
                                        _ => {
                                            if count_ty_vars {
                                                return true;
                                            }
                                            break;
                                        }
                                    }
                                }
                            }
                        }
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
                    | Ty::Singleton(_) => {}
                    _ => return true,
                }
            } else if let Some((pte, param_count)) = pte_stack.pop() {
                steps += 1;
                if steps > MAX_STEPS {
                    return true;
                }
                match pte {
                    PortableTypeExpr::Neg(_) | PortableTypeExpr::Wildcard => return true,
                    PortableTypeExpr::Var(idx) => {
                        if (*idx as usize) >= param_count && count_ty_vars {
                            return true;
                        }
                    }
                    PortableTypeExpr::Named(name, args) => {
                        if name == STD_MAP_PATH_MODULE_TY_NAME
                            || name == OPAQUE_SESSION_VALUE_TY_NAME
                        {
                            return true;
                        }
                        for a in args {
                            pte_stack.push((a, param_count));
                        }
                        if crate::common::builtin_type_arity(name).is_none()
                            && visited_named.insert(name.clone())
                        {
                            let def_opt = self
                                .lookup_canonical_type_def(name)
                                .or_else(|| self.scopes.type_defs.get(name));
                            let Some(def) = def_opt else {
                                return true;
                            };
                            if push_type_def(def, &mut pte_stack) {
                                return true;
                            }
                        }
                    }
                    PortableTypeExpr::Record { fields, open } => {
                        if *open {
                            return true;
                        }
                        for (_, fte) in fields {
                            pte_stack.push((fte, param_count));
                        }
                    }
                    PortableTypeExpr::List(inner) => pte_stack.push((inner, param_count)),
                    PortableTypeExpr::Tuple(xs)
                    | PortableTypeExpr::Union(xs)
                    | PortableTypeExpr::Intersection(xs) => {
                        for x in xs {
                            pte_stack.push((x, param_count));
                        }
                    }
                    PortableTypeExpr::Function { arg, ret, effects } => {
                        pte_stack.push((arg, param_count));
                        pte_stack.push((ret, param_count));
                        if let Some(eff) = effects {
                            if let Some(resolved_tags) = &eff.resolved_tags {
                                for tag in resolved_tags {
                                    steps += 1;
                                    if steps > MAX_STEPS {
                                        return true;
                                    }
                                    if tag.id >= 100 && visited_effects.insert(tag.clone()) {
                                        if let Some((eff_arg, eff_ret, _)) =
                                            self.effects.effect_tag_handles.get(tag)
                                        {
                                            ty_stack.push(eff_arg);
                                            ty_stack.push(eff_ret);
                                        } else {
                                            return true;
                                        }
                                    }
                                }
                            } else {
                                for tag_name in &eff.tags {
                                    steps += 1;
                                    if steps > MAX_STEPS {
                                        return true;
                                    }
                                    if !is_builtin_effect_tag_name(tag_name) {
                                        return true;
                                    }
                                }
                            }
                            if matches!(
                                eff.tail,
                                crate::compiler::interface::PortableEffectTail::OpenVar(_)
                            ) && count_ty_vars
                            {
                                return true;
                            }
                        }
                    }
                    PortableTypeExpr::Constrained {
                        constraints,
                        has_fields,
                        ty,
                    } => {
                        for c in constraints {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return true;
                            }
                            if let Some(eff) = &c.effect {
                                if let Some(resolved_tags) = &eff.resolved_tags {
                                    for tag in resolved_tags {
                                        steps += 1;
                                        if steps > MAX_STEPS {
                                            return true;
                                        }
                                        if tag.id >= 100 && visited_effects.insert(tag.clone()) {
                                            if let Some((eff_arg, eff_ret, _)) =
                                                self.effects.effect_tag_handles.get(tag)
                                            {
                                                ty_stack.push(eff_arg);
                                                ty_stack.push(eff_ret);
                                            } else {
                                                return true;
                                            }
                                        }
                                    }
                                } else {
                                    for tag_name in &eff.tags {
                                        steps += 1;
                                        if steps > MAX_STEPS {
                                            return true;
                                        }
                                        if !is_builtin_effect_tag_name(tag_name) {
                                            return true;
                                        }
                                    }
                                }
                                if matches!(
                                    eff.tail,
                                    crate::compiler::interface::PortableEffectTail::OpenVar(_)
                                ) && count_ty_vars
                                {
                                    return true;
                                }
                            }
                        }
                        for hf in has_fields {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return true;
                            }
                            for (_, fte) in &hf.fields {
                                pte_stack.push((fte, param_count));
                            }
                        }
                        pte_stack.push((ty, param_count));
                    }
                    PortableTypeExpr::Unit
                    | PortableTypeExpr::Int
                    | PortableTypeExpr::Float
                    | PortableTypeExpr::Bool
                    | PortableTypeExpr::String
                    | PortableTypeExpr::Never
                    | PortableTypeExpr::LitBool(_)
                    | PortableTypeExpr::LitInt(_)
                    | PortableTypeExpr::LitString(_)
                    | PortableTypeExpr::LitKeyword(_) => {}
                }
            }
        }
        false
    }

    /// Returns `true` when `root_def` or any transitively referenced `TypeDef`
    /// (resolved through `lookup_canonical_type_def` / `type_defs`) contains a
    /// generative effect tag (`tag.id >= 100`), an unresolved non-builtin effect
    /// tag name, or a missing provenance-qualified definition, failing closed to
    /// `true` if traversal exceeds its 4096-step budget.
    fn type_def_has_generative_effects(&self, root_def: &TypeDef) -> bool {
        const MAX_STEPS: usize = 4096;
        let mut steps = 0usize;
        let mut pte_stack: Vec<&PortableTypeExpr> = Vec::new();
        let mut visited_named: HashSet<String> = HashSet::new();
        visited_named.insert(root_def.qualified_name().to_string());

        fn push_def_ptes<'a>(def: &'a TypeDef, pte_stack: &mut Vec<&'a PortableTypeExpr>) {
            match def {
                TypeDef::Adt(adt) => {
                    for payload in adt.constructors.values().flatten() {
                        pte_stack.push(payload);
                    }
                }
                TypeDef::Record(rec) => {
                    for (_, fte) in &rec.fields {
                        pte_stack.push(fte);
                    }
                }
                TypeDef::Alias { target, .. } => pte_stack.push(target),
                TypeDef::Contract { base, .. } => pte_stack.push(base),
            }
        }

        push_def_ptes(root_def, &mut pte_stack);
        while let Some(cur) = pte_stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_STEPS {
                return true;
            }
            match cur {
                PortableTypeExpr::Function { arg, ret, effects } => {
                    if let Some(eff) = effects {
                        if portable_effect_row_has_generative_effects(eff, &mut steps, MAX_STEPS) {
                            return true;
                        }
                    }
                    pte_stack.push(arg);
                    pte_stack.push(ret);
                }
                PortableTypeExpr::Constrained {
                    constraints,
                    has_fields,
                    ty,
                } => {
                    for c in constraints {
                        steps = steps.saturating_add(1);
                        if steps > MAX_STEPS {
                            return true;
                        }
                        if let Some(eff) = &c.effect {
                            if portable_effect_row_has_generative_effects(
                                eff,
                                &mut steps,
                                MAX_STEPS,
                            ) {
                                return true;
                            }
                        }
                    }
                    for hf in has_fields {
                        steps = steps.saturating_add(1);
                        if steps > MAX_STEPS {
                            return true;
                        }
                        for (_, fte) in &hf.fields {
                            pte_stack.push(fte);
                        }
                    }
                    pte_stack.push(ty);
                }
                PortableTypeExpr::Named(name, args) => {
                    for a in args {
                        pte_stack.push(a);
                    }
                    if name != STD_MAP_PATH_MODULE_TY_NAME
                        && name != OPAQUE_SESSION_VALUE_TY_NAME
                        && crate::common::builtin_type_arity(name).is_none()
                        && visited_named.insert(name.clone())
                    {
                        if let Some(sub_def) = self
                            .lookup_canonical_type_def(name)
                            .or_else(|| self.scopes.type_defs.get(name))
                        {
                            push_def_ptes(sub_def, &mut pte_stack);
                        } else if name.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                            return true;
                        }
                    }
                }
                PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => pte_stack.push(e),
                PortableTypeExpr::Tuple(xs)
                | PortableTypeExpr::Union(xs)
                | PortableTypeExpr::Intersection(xs) => {
                    for x in xs {
                        pte_stack.push(x);
                    }
                }
                PortableTypeExpr::Record { fields, .. } => {
                    for (_, fte) in fields {
                        pte_stack.push(fte);
                    }
                }
                PortableTypeExpr::Unit
                | PortableTypeExpr::Int
                | PortableTypeExpr::Float
                | PortableTypeExpr::Bool
                | PortableTypeExpr::String
                | PortableTypeExpr::Wildcard
                | PortableTypeExpr::Var(_)
                | PortableTypeExpr::Never
                | PortableTypeExpr::LitBool(_)
                | PortableTypeExpr::LitInt(_)
                | PortableTypeExpr::LitString(_)
                | PortableTypeExpr::LitKeyword(_) => {}
            }
        }
        false
    }

    fn collect_portable_type_expr_named_refs(
        pte: &PortableTypeExpr,
        out: &mut Vec<String>,
        budget: &mut usize,
    ) -> bool {
        let mut stack: Vec<&PortableTypeExpr> = vec![pte];
        let mut steps = 0usize;
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > 4096 || *budget == 0 {
                *budget = 0;
                return false;
            }
            *budget -= 1;
            match cur {
                PortableTypeExpr::Named(name, args) => {
                    let cost = Self::ty_str_cost(name);
                    if cost > *budget {
                        *budget = 0;
                        return false;
                    }
                    *budget -= cost;
                    out.push(name.clone());
                    for a in args {
                        stack.push(a);
                    }
                }
                PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => stack.push(e),
                PortableTypeExpr::Tuple(xs)
                | PortableTypeExpr::Union(xs)
                | PortableTypeExpr::Intersection(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                PortableTypeExpr::Record { fields, .. } => {
                    for (_, fte) in fields {
                        stack.push(fte);
                    }
                }
                PortableTypeExpr::Function { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                    for hf in has_fields {
                        steps += 1;
                        if steps > 4096 || *budget == 0 {
                            *budget = 0;
                            return false;
                        }
                        *budget -= 1;
                        for (_, fte) in &hf.fields {
                            stack.push(fte);
                        }
                    }
                    stack.push(ty);
                }
                _ => {}
            }
        }
        true
    }

    /// Collects the transitive closure of canonical `PortableTypeDef`s reachable
    /// from `root_def`, returning `None` (fail closed) if `root_def` or any
    /// transitively referenced definition carries generative effects, carries a
    /// non-top-level boundary contract, or exceeds the export budget or cap.
    fn collect_type_def_closure(
        &self,
        root_def: &TypeDef,
        active_top_contract_qnames: &HashSet<String>,
        budget: &mut usize,
    ) -> Option<BTreeMap<String, crate::compiler::interface::PortableTypeDef>> {
        let root_qname = root_def.qualified_name();
        let mut worklist: Vec<&TypeDef> = vec![root_def];
        let mut visited: HashSet<String> = HashSet::new();
        visited.insert(root_qname.to_string());
        let mut collected: BTreeMap<String, crate::compiler::interface::PortableTypeDef> =
            BTreeMap::new();

        while let Some(def) = worklist.pop() {
            if self.type_def_has_generative_effects(def) {
                return None;
            }
            let qname = def.qualified_name();
            let is_contracted = matches!(
                def,
                TypeDef::Contract { .. }
                    | TypeDef::Record(RecordDef {
                        contract: Some(_),
                        ..
                    })
            );
            if is_contracted
                && (qname == root_qname || !active_top_contract_qnames.contains(qname))
            {
                return None;
            }
            let def_cost = cost::type_def_cost_capped(def, &[], (*budget).saturating_add(1));
            if def_cost > *budget {
                *budget = 0;
                return None;
            }
            *budget -= def_cost;

            if !is_contracted && !is_sentinel_or_reserved_qname(qname) {
                if collected.len() >= MAX_SESSION_CANONICAL_TYPE_DEFS {
                    return None;
                }
                collected.insert(qname.to_string(), def.to_portable());
            }

            let mut refs: Vec<String> = Vec::new();
            match def {
                TypeDef::Adt(adt) => {
                    for payload in adt.constructors.values().flatten() {
                        if !Self::collect_portable_type_expr_named_refs(payload, &mut refs, budget) {
                            return None;
                        }
                    }
                }
                TypeDef::Record(rec) => {
                    for (_, fte) in &rec.fields {
                        if !Self::collect_portable_type_expr_named_refs(fte, &mut refs, budget) {
                            return None;
                        }
                    }
                }
                TypeDef::Alias { target, .. } => {
                    if !Self::collect_portable_type_expr_named_refs(target, &mut refs, budget) {
                        return None;
                    }
                }
                TypeDef::Contract { base, .. } => {
                    if !Self::collect_portable_type_expr_named_refs(base, &mut refs, budget) {
                        return None;
                    }
                }
            }

            for rname in refs {
                if crate::common::builtin_type_arity(&rname).is_some()
                    || rname == STD_MAP_PATH_MODULE_TY_NAME
                    || rname == OPAQUE_SESSION_VALUE_TY_NAME
                {
                    continue;
                }
                if !visited.insert(rname.clone()) {
                    continue;
                }
                if let Some(sub_def) = self.scopes.canonical_type_defs.get(&rname) {
                    worklist.push(sub_def);
                } else if rname.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                    return None;
                } else if let Some(sub_def) = self.lookup_canonical_type_def(&rname) {
                    worklist.push(sub_def);
                }
            }
        }
        Some(collected)
    }

    /// Builds a sealed opaque `PortableTypeDef` stub for a nominal `Record` or
    /// `Adt` that carries or transitively references a boundary contract,
    /// preserving nominal type identity across prompts while blocking unguarded
    /// construction or destructuring.
    fn seal_contracted_type_def(
        def: &TypeDef,
        budget: &mut usize,
    ) -> Option<crate::compiler::interface::PortableTypeDef> {
        use crate::compiler::interface::{PortableAdtDef, PortableRecordDef, PortableTypeDef};
        match def {
            TypeDef::Record(rec) => {
                let cost = Self::ty_str_cost(&rec.name)
                    .saturating_add(Self::ty_str_cost(&rec.qualified_name));
                if cost > *budget {
                    *budget = 0;
                    return None;
                }
                *budget -= cost;
                Some(PortableTypeDef::Record(PortableRecordDef {
                    name: rec.name.clone(),
                    qualified_name: rec.qualified_name.clone(),
                    param_count: rec.param_count,
                    fields: Vec::new(),
                    defaults: BTreeMap::new(),
                    is_opaque: true,
                    sealed: true,
                    contract_field_name: None,
                }))
            }
            TypeDef::Adt(adt) => {
                let cost = Self::ty_str_cost(&adt.name)
                    .saturating_add(Self::ty_str_cost(&adt.qualified_name));
                if cost > *budget {
                    *budget = 0;
                    return None;
                }
                *budget -= cost;
                Some(PortableTypeDef::Adt(PortableAdtDef {
                    name: adt.name.clone(),
                    qualified_name: adt.qualified_name.clone(),
                    param_count: adt.param_count,
                    constructors: BTreeMap::new(),
                    ctor_order: Vec::new(),
                    is_opaque: true,
                    sealed: true,
                }))
            }
            TypeDef::Alias { .. } | TypeDef::Contract { .. } => None,
        }
    }

    /// Returns `true` when `expr` is a synthetic REPL session unpack
    /// (`__repl_env.<field>`), preventing persisted closed `mut` function
    /// types from being widened to open effect rows across prompts.
    pub(super) fn is_repl_env_field_expr(&self, expr: &Spanned<SST>) -> bool {
        use crate::construct::tree::Base;
        matches!(
            &expr.item,
            SST::Base(Base::Field(outer, _))
                if matches!(
                    &outer.item,
                    SST::Base(Base::Symbol(osym))
                        if self.scopes.symbol_names.get(osym).map(String::as_str)
                            == Some("__repl_env")
                )
        )
    }

    fn is_bare_unconstrained_effect_handle(&self, resolved: &Scheme) -> bool {
        if !resolved.record_constraints.is_empty()
            || !resolved.homogeneous_rows.is_empty()
            || !resolved.lacks_rows.is_empty()
            || !resolved.trait_bounds.is_empty()
        {
            return false;
        }
        let Ty::EffectHandle { tag, arg, ret } = &resolved.ty else {
            return false;
        };
        if tag.id < 100 {
            return false;
        }
        let (Ty::Var(res_arg), Ty::Var(res_ret)) = (arg.as_ref(), ret.as_ref()) else {
            return false;
        };
        if res_arg == res_ret {
            return false;
        }
        let Some((eff_arg, eff_ret, _)) = self.effects.effect_tag_handles.get(tag) else {
            return false;
        };
        let Some(arg_id) = self.follow_ty_var_link_chain(eff_arg) else {
            return false;
        };
        let Some(ret_id) = self.follow_ty_var_link_chain(eff_ret) else {
            return false;
        };
        if arg_id == ret_id {
            return false;
        }
        let is_fresh_any = |id: TyVarId| {
            matches!(
                self.arena.ty_vars.get(id.0),
                Some(TyVarState::Unbound {
                    kind: VarKind::Any,
                    record: None,
                    ..
                })
            )
        };
        is_fresh_any(arg_id) && is_fresh_any(ret_id)
    }

    fn try_insert_session_imported_type(
        &self,
        local_name: String,
        def: &TypeDef,
        active_top_contract_qnames: &HashSet<String>,
        out: &mut SessionExtractedSchemes,
        budget: &mut usize,
    ) {
        if let Some(closure) = self.collect_type_def_closure(def, active_top_contract_qnames, budget)
        {
            let new_keys = closure
                .keys()
                .filter(|k| !out.imported_canonical_type_defs.contains_key(*k))
                .count();
            if out
                .imported_canonical_type_defs
                .len()
                .saturating_add(new_keys)
                > MAX_SESSION_CANONICAL_TYPE_DEFS
            {
                out.unpersisted_imported_type_names.insert(local_name);
                return;
            }
            let def_cost = cost::type_def_cost_capped(def, &[], (*budget).saturating_add(1))
                .saturating_add(Self::ty_str_cost(&local_name));
            if def_cost > *budget {
                *budget = 0;
                out.unpersisted_imported_type_names.insert(local_name);
                return;
            }
            *budget -= def_cost;
            let portable = def.to_portable();
            out.imported_type_defs.insert(local_name, portable);
            for (qname, cdef) in closure {
                out.imported_canonical_type_defs.insert(qname, cdef);
            }
        } else {
            let qname = def.qualified_name().to_string();
            let needs_canonical = !is_sentinel_or_reserved_qname(&qname)
                && !out.imported_canonical_type_defs.contains_key(&qname);
            if (!needs_canonical
                || out.imported_canonical_type_defs.len() < MAX_SESSION_CANONICAL_TYPE_DEFS)
                && *budget > 0
            {
                if let Some(sealed_stub) = Self::seal_contracted_type_def(def, budget) {
                    if needs_canonical {
                        out.imported_canonical_type_defs
                            .insert(qname, sealed_stub.clone());
                    }
                    out.imported_type_defs.insert(local_name, sealed_stub);
                    return;
                }
            }
            out.unpersisted_imported_type_names.insert(local_name);
        }
    }

    fn collect_scheme_named_refs(
        scheme: &Scheme,
        out: &mut Vec<String>,
        seen: &mut HashSet<String>,
        budget: &mut usize,
    ) -> bool {
        let mut ty_stack: Vec<&Ty> = vec![&scheme.ty];
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                ty_stack.push(fty);
            }
            if let Some(ref hom) = rc.homogeneous {
                ty_stack.push(hom);
            }
        }
        for (_, hty) in &scheme.homogeneous_rows {
            ty_stack.push(hty);
        }
        let mut steps = 0usize;
        while let Some(cur) = ty_stack.pop() {
            steps += 1;
            if steps > 4096 || *budget == 0 {
                *budget = 0;
                return false;
            }
            *budget -= 1;
            match cur {
                Ty::Named(qname, args) => {
                    for a in args {
                        ty_stack.push(a);
                    }
                    if !is_sentinel_or_reserved_qname(qname) && seen.insert(qname.clone()) {
                        let cost = Self::ty_str_cost(qname);
                        if cost > *budget {
                            *budget = 0;
                            return false;
                        }
                        *budget -= cost;
                        out.push(qname.clone());
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => ty_stack.push(e),
                Ty::Map(k, v) => {
                    ty_stack.push(k);
                    ty_stack.push(v);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    for x in xs {
                        ty_stack.push(x);
                    }
                }
                Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                    ty_stack.push(arg);
                    ty_stack.push(ret);
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut fr = row;
                    while let FieldRow::Extend { ty, tail, .. } = fr {
                        steps += 1;
                        if steps > 4096 || *budget == 0 {
                            *budget = 0;
                            return false;
                        }
                        *budget -= 1;
                        ty_stack.push(ty);
                        fr = tail;
                    }
                }
                _ => {}
            }
        }
        true
    }

    fn walk_pattern_syms(
        pat: &Pattern<UniqueSymbol>,
        mut on_sym: impl FnMut(UniqueSymbol),
    ) {
        let mut stack = vec![pat];
        while let Some(cur) = stack.pop() {
            match cur {
                Pattern::Symbol(sym) => on_sym(*sym),
                Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
                    stack.push(&inner.item);
                }
                Pattern::As(alias, inner) => {
                    on_sym(alias.item);
                    stack.push(&inner.item);
                }
                Pattern::Tuple(xs) => {
                    for x in xs.iter().rev() {
                        stack.push(&x.item);
                    }
                }
                Pattern::List { head, rest } => {
                    if let Some(r) = rest {
                        stack.push(&r.item);
                    }
                    for x in head.iter().rev() {
                        stack.push(&x.item);
                    }
                }
                Pattern::Record { fields, .. } => {
                    for (_, f) in fields.iter().rev() {
                        stack.push(&f.item);
                    }
                }
                Pattern::Or(alts) => {
                    for a in alts.iter().rev() {
                        stack.push(&a.item);
                    }
                }
                Pattern::Wildcard | Pattern::Lit(_) => {}
            }
        }
    }

    /// Walks all non-scope-closing subexpressions of `target` in exact
    /// `hoist.rs` root-scope evaluation order (RHS before LHS on assignments,
    /// descending into `Base::Block`, `If` conditions, `Match` scrutinees,
    /// literals/collections/calls/fields/ascriptions/ops/uses, and stopping at
    /// every scope-closing or arm-scoped boundary).
    ///
    /// Returns `true` if traversal completed within its step budget, or `false`
    /// if the budget was exceeded so callers fail closed.
    fn walk_session_root_events<'a>(
        target: &'a Spanned<SST>,
        max_steps: usize,
        mut on_event: impl FnMut(SessionRootEvent<'a>),
    ) -> bool {
        use crate::construct::tree::Base;
        enum WorkItem<'a> {
            Expr {
                expr: &'a Spanned<SST>,
                stmt_idx: usize,
                is_direct_root_stmt: bool,
            },
            Emit(SessionRootEvent<'a>),
        }

        let mut stack: Vec<WorkItem<'a>> = Vec::new();
        if let SST::Base(Base::Block(stmts)) = &target.item {
            stack.reserve(stmts.len());
            for (stmt_idx, stmt) in stmts.iter().enumerate().rev() {
                stack.push(WorkItem::Expr {
                    expr: stmt,
                    stmt_idx,
                    is_direct_root_stmt: true,
                });
            }
        } else {
            stack.push(WorkItem::Expr {
                expr: target,
                stmt_idx: 0,
                is_direct_root_stmt: true,
            });
        }

        let mut steps = 0usize;
        while let Some(item) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > max_steps {
                return false;
            }
            match item {
                WorkItem::Emit(ev) => on_event(ev),
                WorkItem::Expr {
                    expr,
                    stmt_idx,
                    is_direct_root_stmt,
                } => match &expr.item {
                    SST::ScopedLambda(_)
                    | SST::ScopedModule(_)
                    | SST::ScopedHandle(_)
                    | SST::ScopedRestart(_)
                    | SST::ScopedDefer(_) => {}
                    SST::Base(base) => match base {
                        Base::Wildcard
                        | Base::Symbol(_)
                        | Base::Label(_, _)
                        | Base::Lit(_)
                        | Base::Builtin(_)
                        | Base::EffectAlias(_, _)
                        | Base::Pub(_)
                        | Base::Use(_)
                        | Base::Module(_, _)
                        | Base::Defer(_)
                        | Base::Handle { .. }
                        | Base::Restart { .. } => {}
                        Base::Block(inner) => {
                            let child_direct =
                                is_direct_root_stmt && Self::is_lowered_use_block(inner);
                            for s in inner.iter().rev() {
                                stack.push(WorkItem::Expr {
                                    expr: s,
                                    stmt_idx,
                                    is_direct_root_stmt: child_direct,
                                });
                            }
                        }
                        Base::Tuple(xs) | Base::List(xs) => {
                            for x in xs.iter().rev() {
                                stack.push(WorkItem::Expr {
                                    expr: x,
                                    stmt_idx,
                                    is_direct_root_stmt: false,
                                });
                            }
                        }
                        Base::Record(fs)
                        | Base::NominalRecord(_, fs)
                        | Base::NominalRecordDefaults(_, fs) => {
                            for (_, v) in fs.iter().rev() {
                                stack.push(WorkItem::Expr {
                                    expr: v,
                                    stmt_idx,
                                    is_direct_root_stmt: false,
                                });
                            }
                        }
                        Base::RecordUpdate(base_expr, fs)
                        | Base::NominalRecordUpdate(_, base_expr, fs) => {
                            for (_, v) in fs.iter().rev() {
                                stack.push(WorkItem::Expr {
                                    expr: v,
                                    stmt_idx,
                                    is_direct_root_stmt: false,
                                });
                            }
                            stack.push(WorkItem::Expr {
                                expr: base_expr,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::Field(rec, _)
                        | Base::UnaryOp(_, rec)
                        | Base::TypeAscribe(rec, _)
                        | Base::Raise(rec)
                        | Base::Warn(rec) => {
                            stack.push(WorkItem::Expr {
                                expr: rec,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::Call(fun, arg) => {
                            stack.push(WorkItem::Expr {
                                expr: arg,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                            stack.push(WorkItem::Expr {
                                expr: fun,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::BinOp(_, left, right) => {
                            stack.push(WorkItem::Expr {
                                expr: right,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                            stack.push(WorkItem::Expr {
                                expr: left,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::If(cond, _then_b, _else_b) => {
                            stack.push(WorkItem::Expr {
                                expr: cond,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::Match(scrutinee, _arms) => {
                            stack.push(WorkItem::Expr {
                                expr: scrutinee,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::Assign(pat, rhs)
                        | Base::DeclareMut(pat, rhs)
                        | Base::MutAssign(pat, rhs) => {
                            stack.push(WorkItem::Emit(SessionRootEvent::Assign {
                                pat: &pat.item,
                                rhs: &rhs.item,
                                stmt_idx,
                                is_direct_root_stmt,
                            }));
                            stack.push(WorkItem::Expr {
                                expr: rhs,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                        Base::Effect(sym, name) => {
                            on_event(SessionRootEvent::Effect {
                                sym: *sym,
                                name: name.as_str(),
                                stmt_idx,
                                is_direct_root_stmt,
                            });
                        }
                        Base::Trait(decl) => {
                            on_event(SessionRootEvent::Trait {
                                decl: decl.as_ref(),
                                stmt_idx,
                                is_direct_root_stmt,
                            });
                        }
                        Base::Impl(decl) => {
                            on_event(SessionRootEvent::Impl {
                                decl: decl.as_ref(),
                                is_direct_root_stmt,
                            });
                        }
                        Base::TypeDecl(decl) => {
                            on_event(SessionRootEvent::TypeDecl {
                                decl: decl.as_ref(),
                                is_direct_root_stmt,
                            });
                        }
                        Base::TypeUse(tu) => {
                            stack.push(WorkItem::Emit(SessionRootEvent::TypeUse {
                                mod_expr: &tu.0.item,
                                imports: &tu.1,
                                is_direct_root_stmt,
                            }));
                            stack.push(WorkItem::Expr {
                                expr: &tu.0,
                                stmt_idx,
                                is_direct_root_stmt: false,
                            });
                        }
                    },
                },
            }
        }
        true
    }

    fn collect_session_root_syms(target: &Spanned<SST>) -> (HashSet<UniqueSymbol>, bool) {
        Self::collect_session_root_syms_with_limit(target, MAX_UNIFY_STEPS)
    }

    fn collect_session_root_syms_with_limit(
        target: &Spanned<SST>,
        max_steps: usize,
    ) -> (HashSet<UniqueSymbol>, bool) {
        let mut syms = HashSet::new();
        let ok = Self::walk_session_root_events(target, max_steps, |ev| match ev {
            SessionRootEvent::Assign { pat, .. } => {
                Self::walk_pattern_syms(pat, |sym| {
                    syms.insert(sym);
                });
            }
            SessionRootEvent::Effect { sym, .. } => {
                syms.insert(sym);
            }
            SessionRootEvent::Trait { decl, .. } => {
                syms.insert(decl.sym.item);
                for m in &decl.methods {
                    syms.insert(m.sym.item);
                }
            }
            SessionRootEvent::Impl { decl, .. } => {
                syms.insert(decl.dict_sym);
            }
            SessionRootEvent::TypeDecl { .. } | SessionRootEvent::TypeUse { .. } => {}
        });
        (syms, !ok)
    }

    fn extract_session_schemes(
        &self,
        target: &Spanned<SST>,
        meta: &HoistMeta,
        export_names: &[String],
        hist_stmt_count: usize,
    ) -> (SessionExtractedSchemes, HashSet<String>) {
        self.extract_session_schemes_with_limit(
            target,
            meta,
            export_names,
            hist_stmt_count,
            MAX_UNIFY_STEPS,
        )
    }

    fn extract_session_schemes_with_limit(
        &self,
        target: &Spanned<SST>,
        meta: &HoistMeta,
        export_names: &[String],
        hist_stmt_count: usize,
        max_walk_steps: usize,
    ) -> (SessionExtractedSchemes, HashSet<String>) {
        use crate::construct::tree::{Base, ImplDecl, TypeDecl, TypeDeclBody};
        let wanted_set: HashSet<&str> = export_names.iter().map(String::as_str).collect();
        let is_env_sym = |expr: &SST| {
            matches!(
                expr,
                SST::Base(Base::Symbol(sym))
                    if meta.symbol_names.get(sym).map(String::as_str) == Some("__repl_env")
            )
        };
        let is_env_unpack_rhs = |rhs: &SST| {
            matches!(rhs, SST::Base(Base::Field(outer, _)) if is_env_sym(&outer.item))
        };
        let synthetic_repl_result_sym: Option<UniqueSymbol> = match &target.item {
            SST::Base(Base::Block(stmts)) => stmts.last().and_then(|last| match &last.item {
                SST::Base(Base::Symbol(rs))
                    if meta.symbol_names.get(rs).map(String::as_str) == Some("__repl_result") =>
                {
                    Some(*rs)
                }
                SST::Base(Base::Tuple(elems)) if elems.len() == 2 => {
                    match (&elems[0].item, &elems[1].item) {
                        (SST::Base(Base::Symbol(rs)), SST::Base(Base::Record(_)))
                            if meta.symbol_names.get(rs).map(String::as_str)
                                == Some("__repl_result") =>
                        {
                            Some(*rs)
                        }
                        _ => None,
                    }
                }
                _ => None,
            }),
            _ => None,
        };
        let is_synthetic_session_sym = |sym: UniqueSymbol, name: &str| -> bool {
            crate::compiler::interface::is_reserved_compiler_ident(name)
                || synthetic_repl_result_sym == Some(sym)
        };

        let mut all_top_syms: HashMap<String, UniqueSymbol> = HashMap::new();
        let mut env_unpack_syms: HashMap<String, UniqueSymbol> = HashMap::new();
        let mut top_syms: HashMap<String, UniqueSymbol> = HashMap::new();
        let mut shadowed_top_syms: HashSet<UniqueSymbol> = HashSet::new();
        let mut unexported_top_syms: HashSet<UniqueSymbol> = HashSet::new();
        let mut directly_replayable_assign_ordinals: HashMap<UniqueSymbol, usize> = HashMap::new();
        let mut direct_effect_decl_syms: HashMap<String, UniqueSymbol> = HashMap::new();
        let mut rebound_names: HashSet<String> = HashSet::new();
        let mut shadowed_value_names: HashSet<String> = HashSet::new();
        let mut imported_type_names: Vec<String> = Vec::new();
        let mut imported_type_set: HashSet<String> = HashSet::new();
        let mut overflowed_imported_types: HashSet<String> = HashSet::new();
        let mut user_contracted_decls: BTreeMap<
            String,
            (usize, &TypeDecl<Spanned<SST>, UniqueSymbol>),
        > = BTreeMap::new();
        let mut user_impl_decls: Vec<(usize, &ImplDecl<Spanned<SST>, UniqueSymbol>)> = Vec::new();
        let mut user_contract_ordinal = 0usize;
        let mut user_impl_ordinal = 0usize;

        let record_imported_type = |local_name: &str,
                                    names: &mut Vec<String>,
                                    set: &mut HashSet<String>,
                                    overflowed: &mut HashSet<String>,
                                    contracted: &mut BTreeMap<
            String,
            (usize, &TypeDecl<Spanned<SST>, UniqueSymbol>),
        >| {
            if crate::common::is_reserved_builtin_type_name(local_name) {
                return;
            }
            contracted.remove(local_name);
            if set.contains(local_name) {
                overflowed.remove(local_name);
                return;
            }
            if names.len() >= MAX_SESSION_IMPORTED_TYPES {
                overflowed.insert(local_name.to_string());
                return;
            }
            overflowed.remove(local_name);
            set.insert(local_name.to_string());
            names.push(local_name.to_string());
        };

        let record_leaked_type = |local_name: &str,
                                  names: &mut Vec<String>,
                                  set: &mut HashSet<String>,
                                  overflowed: &mut HashSet<String>,
                                  contracted: &mut BTreeMap<
            String,
            (usize, &TypeDecl<Spanned<SST>, UniqueSymbol>),
        >| {
            if crate::common::is_reserved_builtin_type_name(local_name) {
                return;
            }
            contracted.remove(local_name);
            if set.remove(local_name) {
                names.retain(|n| n != local_name);
            }
            overflowed.insert(local_name.to_string());
        };

        let extract_walk_ok =
            Self::walk_session_root_events(target, max_walk_steps, |ev| match ev {
                SessionRootEvent::Assign {
                    pat,
                    rhs,
                    stmt_idx,
                    is_direct_root_stmt,
                } => {
                    let is_env_unpack = is_direct_root_stmt
                        && stmt_idx < hist_stmt_count
                        && is_env_unpack_rhs(rhs);
                    let direct_sym = if is_direct_root_stmt && !is_env_unpack {
                        let mut unwrapped = pat;
                        while let Pattern::Typed(inner, _) = unwrapped {
                            unwrapped = &inner.item;
                        }
                        match unwrapped {
                            Pattern::Symbol(sym)
                                if !meta.use_import_syms.contains(sym)
                                    && !self.scopes.mutable_symbols.contains(sym)
                                    && synthetic_repl_result_sym != Some(*sym) =>
                            {
                                if stmt_idx >= hist_stmt_count {
                                    directly_replayable_assign_ordinals
                                        .insert(*sym, stmt_idx - hist_stmt_count);
                                }
                                Some(*sym)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    Self::walk_pattern_syms(pat, |sym| {
                        if synthetic_repl_result_sym == Some(sym) {
                            return;
                        }
                        if let Some(name) = meta.symbol_names.get(&sym) {
                            if is_env_unpack {
                                env_unpack_syms.insert(name.clone(), sym);
                            } else if stmt_idx >= hist_stmt_count
                                && !is_synthetic_session_sym(sym, name)
                                && env_unpack_syms.get(name) != Some(&sym)
                            {
                                shadowed_value_names.insert(name.clone());
                            }
                            if let Some(prev) = all_top_syms.insert(name.clone(), sym) {
                                if prev != sym {
                                    shadowed_top_syms.insert(prev);
                                }
                            }
                            if wanted_set.contains(name.as_str()) {
                                top_syms.insert(name.clone(), sym);
                                if !is_env_unpack {
                                    rebound_names.insert(name.clone());
                                }
                            } else if !is_env_unpack {
                                let is_hist_replayable_constrained = stmt_idx < hist_stmt_count
                                    && is_direct_root_stmt
                                    && direct_sym == Some(sym)
                                    && !meta.use_import_syms.contains(&sym)
                                    && self.traits.trait_plan.fn_dict_params.contains_key(&sym)
                                    && !self.traits.session_tainted_constrained_syms.contains(&sym)
                                    && !self
                                        .scopes
                                        .session_constrained_fn_deps
                                        .get(&sym)
                                        .is_some_and(|c| c.overflowed);
                                if !is_hist_replayable_constrained {
                                    unexported_top_syms.insert(sym);
                                }
                            }
                        } else if !is_env_unpack {
                            unexported_top_syms.insert(sym);
                        }
                    });
                }
                SessionRootEvent::Effect {
                    sym,
                    name,
                    stmt_idx,
                    is_direct_root_stmt,
                } => {
                    if stmt_idx >= hist_stmt_count && !is_synthetic_session_sym(sym, name) {
                        shadowed_value_names.insert(name.to_string());
                    }
                    if let Some(prev) = all_top_syms.insert(name.to_string(), sym) {
                        if prev != sym {
                            shadowed_top_syms.insert(prev);
                        }
                    }
                    if wanted_set.contains(name) {
                        top_syms.insert(name.to_string(), sym);
                        rebound_names.insert(name.to_string());
                        if is_direct_root_stmt {
                            direct_effect_decl_syms.insert(name.to_string(), sym);
                        }
                    } else {
                        unexported_top_syms.insert(sym);
                    }
                }
                SessionRootEvent::Trait {
                    decl,
                    stmt_idx,
                    is_direct_root_stmt,
                } => {
                    if stmt_idx >= hist_stmt_count
                        && !is_synthetic_session_sym(decl.sym.item, &decl.name)
                    {
                        shadowed_value_names.insert(decl.name.clone());
                    }
                    if let Some(prev) = all_top_syms.insert(decl.name.clone(), decl.sym.item) {
                        if prev != decl.sym.item {
                            shadowed_top_syms.insert(prev);
                        }
                    }
                    top_syms.remove(&decl.name);
                    if !is_direct_root_stmt {
                        unexported_top_syms.insert(decl.sym.item);
                    }
                    for m in &decl.methods {
                        if stmt_idx >= hist_stmt_count
                            && !is_synthetic_session_sym(m.sym.item, &m.name)
                        {
                            shadowed_value_names.insert(m.name.clone());
                        }
                        if let Some(prev) = all_top_syms.insert(m.name.clone(), m.sym.item) {
                            if prev != m.sym.item {
                                shadowed_top_syms.insert(prev);
                            }
                        }
                        top_syms.remove(&m.name);
                        if !is_direct_root_stmt {
                            unexported_top_syms.insert(m.sym.item);
                        }
                    }
                }
                SessionRootEvent::TypeDecl {
                    decl,
                    is_direct_root_stmt,
                } => {
                    if !is_direct_root_stmt {
                        record_leaked_type(
                            &decl.name,
                            &mut imported_type_names,
                            &mut imported_type_set,
                            &mut overflowed_imported_types,
                            &mut user_contracted_decls,
                        );
                        return;
                    }
                    let hist_contract_field = match &decl.body {
                        TypeDeclBody::Contract {
                            check_field_name, ..
                        } => Some(check_field_name.as_str()),
                        TypeDeclBody::Record {
                            contract: Some(c), ..
                        } => Some(c.check_field_name.as_str()),
                        _ => None,
                    };
                    if let Some(cf) = hist_contract_field {
                        if !cf.starts_with("__contract_hist_") {
                            let ord = user_contract_ordinal;
                            user_contract_ordinal += 1;
                            if imported_type_set.remove(&decl.name) {
                                imported_type_names.retain(|n| n != &decl.name);
                            }
                            overflowed_imported_types.remove(&decl.name);
                            user_contracted_decls.insert(decl.name.clone(), (ord, decl));
                        }
                    } else {
                        record_imported_type(
                            &decl.name,
                            &mut imported_type_names,
                            &mut imported_type_set,
                            &mut overflowed_imported_types,
                            &mut user_contracted_decls,
                        );
                    }
                }
                SessionRootEvent::Impl {
                    decl,
                    is_direct_root_stmt,
                } => {
                    if is_direct_root_stmt && !decl.dict_field_name.starts_with("__impl_hist_") {
                        let ord = user_impl_ordinal;
                        user_impl_ordinal += 1;
                        user_impl_decls.push((ord, decl));
                    }
                }
                SessionRootEvent::TypeUse {
                    mod_expr,
                    imports,
                    is_direct_root_stmt,
                } => {
                    if !is_env_sym(mod_expr) {
                        if is_direct_root_stmt {
                            for (_, local_name) in imports {
                                record_imported_type(
                                    local_name,
                                    &mut imported_type_names,
                                    &mut imported_type_set,
                                    &mut overflowed_imported_types,
                                    &mut user_contracted_decls,
                                );
                            }
                        } else {
                            for (_, local_name) in imports {
                                record_leaked_type(
                                    local_name,
                                    &mut imported_type_names,
                                    &mut imported_type_set,
                                    &mut overflowed_imported_types,
                                    &mut user_contracted_decls,
                                );
                            }
                        }
                    }
                }
            });
        let walk_overflowed = !extract_walk_ok;
        if walk_overflowed {
            let mut out = SessionExtractedSchemes {
                next_local_mod_id: self.scopes.next_local_mod_id,
                next_decl_scope_id: self.scopes.next_decl_scope_id,
                next_top_type_id: self.scopes.next_top_type_id,
                next_effect_id: self.effects.next_effect_id,
                ..SessionExtractedSchemes::default()
            };
            let mut non_constrained_export_names: HashSet<String> = HashSet::new();
            for name in export_names {
                out.top_level_rebound_names.insert(name.clone());
                out.top_level_shadowed_names.insert(name.clone());
                out.value_schemes
                    .insert(name.clone(), Scheme::mono(std_map_path_module_ty()));
                non_constrained_export_names.insert(name.clone());
            }
            for name in rebound_names {
                out.top_level_rebound_names.insert(name);
            }
            for name in shadowed_value_names {
                out.top_level_shadowed_names.insert(name);
            }
            for tname in overflowed_imported_types
                .into_iter()
                .chain(imported_type_names)
                .chain(user_contracted_decls.into_keys())
            {
                out.unpersisted_imported_type_names.insert(tname);
            }
            for tname in self.scopes.type_defs.keys() {
                if !crate::common::is_reserved_builtin_type_name(tname) {
                    out.unpersisted_imported_type_names.insert(tname.clone());
                }
            }
            return (out, non_constrained_export_names);
        }

        let mut out = SessionExtractedSchemes {
            top_level_rebound_names: rebound_names,
            top_level_shadowed_names: shadowed_value_names,
            next_local_mod_id: self.scopes.next_local_mod_id,
            next_decl_scope_id: self.scopes.next_decl_scope_id,
            next_top_type_id: self.scopes.next_top_type_id,
            next_effect_id: self.effects.next_effect_id,
            ..SessionExtractedSchemes::default()
        };
        for (ctor, adt_local) in &self.scopes.ctor_to_adt {
            if let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(adt_local) {
                if !(adt.is_opaque && adt.sealed) && adt.constructors.contains_key(ctor) {
                    out.ctor_owners
                        .insert(ctor.clone(), adt.qualified_name.clone());
                }
            }
        }
        let mut budget = MAX_UNIFY_STEPS;
        let mut degraded_top_syms: HashSet<UniqueSymbol> = shadowed_top_syms;
        degraded_top_syms.extend(unexported_top_syms);
        let mut candidate_constrained_fns: Vec<(String, UniqueSymbol, usize, bool)> = Vec::new();
        let mut non_constrained_export_names: HashSet<String> = HashSet::new();

        let mut top_sym_entries: Vec<(String, UniqueSymbol)> =
            top_syms.iter().map(|(k, &v)| (k.clone(), v)).collect();
        top_sym_entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, sym) in top_sym_entries {
            let is_constrained = self.traits.trait_plan.constrained_syms.contains(&sym)
                || self
                    .scopes
                    .env
                    .get(&sym)
                    .is_some_and(|sch| !sch.trait_bounds.is_empty());
            if is_constrained {
                let replay_ordinal = directly_replayable_assign_ordinals.get(&sym).copied();
                let basic_replayable = replay_ordinal.is_some()
                    && self.traits.trait_plan.fn_dict_params.contains_key(&sym)
                    && !self.traits.session_tainted_constrained_syms.contains(&sym)
                    && self
                        .scopes
                        .session_constrained_fn_deps
                        .get(&sym)
                        .is_some_and(|c| !c.overflowed);
                if let (true, Some(ordinal)) = (basic_replayable, replay_ordinal) {
                    candidate_constrained_fns.push((name, sym, ordinal, true));
                } else {
                    degraded_top_syms.insert(sym);
                }
                continue;
            }
            non_constrained_export_names.insert(name.clone());
            let is_mut = self.scopes.mutable_symbols.contains(&sym);
            if is_mut {
                out.top_level_mut_names.insert(name.clone());
                if self.scopes.modules.contains_key(&sym)
                    || self.scopes.dead_mod_syms.contains_key(&sym)
                {
                    degraded_top_syms.insert(sym);
                }
            } else {
                if let Some(&kind) = self.scopes.std_map_path_fns.get(&sym) {
                    out.std_map_path_exports.insert(name.clone(), kind);
                }
                if let Some(mod_exports) = self.scopes.modules.get(&sym) {
                    let mut mod_degraded = false;
                    if let Some(extracted_mod) = self.extract_session_module_exports(
                        mod_exports,
                        &mut budget,
                        &target.span,
                        0,
                        &mut mod_degraded,
                    ) {
                        if mod_degraded || extracted_mod.truncated_opaque {
                            degraded_top_syms.insert(sym);
                        }
                        if extracted_mod.truncated_opaque {
                            out.module_schemes.insert(name.clone(), extracted_mod);
                            out.value_schemes
                                .insert(name, Scheme::mono(std_map_path_module_ty()));
                            continue;
                        }
                        out.module_schemes.insert(name.clone(), extracted_mod);
                    } else if mod_degraded {
                        degraded_top_syms.insert(sym);
                    }
                }
            }
            if let Some(sch) = self.scopes.env.get(&sym) {
                match self.resolve_scheme_for_export(sch, &mut budget, &target.span) {
                    Ok(resolved) => {
                        let may_hold_opaque = self.ty_may_contain_std_map_path_module(&resolved.ty);
                        let closed_safe = self.scheme_is_session_closed_safe(&resolved);
                        let persistable = Self::scheme_is_persistable_shape(&resolved);
                        let bare_unbound_or_empty =
                            self.scheme_is_bare_unbound_var_or_empty_collection(&resolved);
                        let var_only_opaque = may_hold_opaque
                            && !self
                                .ty_may_contain_std_map_path_module_inner(&resolved.ty, false);
                        if is_mut {
                            if may_hold_opaque || persistable {
                                if closed_safe
                                    && resolved.ty_vars.is_empty()
                                    && resolved.row_vars.is_empty()
                                {
                                    out.value_schemes.insert(name, resolved);
                                } else if may_hold_opaque {
                                    degraded_top_syms.insert(sym);
                                    if var_only_opaque && bare_unbound_or_empty {
                                        out.unbound_var_only_fallbacks.insert(name.clone());
                                    }
                                    out.value_schemes
                                        .insert(name, Scheme::mono(std_map_path_module_ty()));
                                } else {
                                    degraded_top_syms.insert(sym);
                                    out.value_schemes
                                        .insert(name, Scheme::mono(opaque_session_value_ty()));
                                }
                            }
                        } else if direct_effect_decl_syms.get(&name) == Some(&sym)
                            && self.is_bare_unconstrained_effect_handle(&resolved)
                        {
                            out.unconstrained_effect_names.insert(name);
                        } else if closed_safe && (may_hold_opaque || persistable) {
                            out.value_schemes.insert(name, resolved);
                        } else if may_hold_opaque {
                            degraded_top_syms.insert(sym);
                            if var_only_opaque && bare_unbound_or_empty {
                                out.unbound_var_only_fallbacks.insert(name.clone());
                            }
                            out.value_schemes
                                .insert(name, Scheme::mono(std_map_path_module_ty()));
                        } else if !closed_safe && persistable {
                            degraded_top_syms.insert(sym);
                            out.value_schemes
                                .insert(name, Scheme::mono(opaque_session_value_ty()));
                        }
                    }
                    Err(_) => {
                        budget = 0;
                        degraded_top_syms.insert(sym);
                        out.value_schemes
                            .insert(name, Scheme::mono(std_map_path_module_ty()));
                    }
                }
            }
        }

        let mut active_top_contract_qnames: HashSet<String> = HashSet::new();
        let mut active_user_contract_candidates: Vec<String> = Vec::new();
        let mut gen_eff_cache: HashMap<String, bool> = HashMap::new();
        let mut has_gen_eff = |def: &TypeDef| -> bool {
            if type_def_is_sealed(def) {
                return false;
            }
            let qname = def.qualified_name();
            if let Some(&cached) = gen_eff_cache.get(qname) {
                return cached;
            }
            let val = self.type_def_has_generative_effects(def);
            gen_eff_cache.insert(qname.to_string(), val);
            val
        };
        for (local_name, def) in &self.scopes.type_defs {
            let local_contract_info = match def {
                TypeDef::Contract {
                    check_access: DictAccess::Local(sym),
                    check_field_name,
                    ..
                } => Some((sym, check_field_name.as_str())),
                TypeDef::Record(RecordDef {
                    contract: Some((DictAccess::Local(sym), check_field_name)),
                    ..
                }) => Some((sym, check_field_name.as_str())),
                _ => None,
            };
            let Some((sym, check_field_name)) = local_contract_info else {
                continue;
            };
            if self.scopes.dead_mod_syms.contains_key(sym) {
                continue;
            }
            let is_hist = check_field_name.starts_with("__contract_hist_");
            let is_persisting_user = !is_hist
                && user_contracted_decls.contains_key(local_name)
                && self
                    .scopes
                    .session_contract_deps
                    .get(def.qualified_name())
                    .is_some_and(|c| {
                        !c.overflowed
                            && (degraded_top_syms.is_empty()
                                || !c
                                    .referenced_syms
                                    .iter()
                                    .any(|s| degraded_top_syms.contains(s)))
                    });
            if (is_hist || is_persisting_user) && !has_gen_eff(def) {
                let qname = def.qualified_name().to_string();
                active_top_contract_qnames.insert(qname.clone());
                if is_persisting_user {
                    active_user_contract_candidates.push(qname);
                }
            }
        }

        // Filter `active_top_contract_qnames` and `candidate_constrained_fns`
        // jointly to fixpoint before exporting non-contracted types so any
        // same-prompt contracted `TypeDecl` or constrained polymorphic function
        // that will retire on commit (due to degraded symbols, shadowed local
        // types, shadowed constructors, record-shadowed struct variants,
        // generative-effect degradation, or transitive contract/constrained-fn
        // retirement) is excluded first.
        const MAX_FIXPOINT_STEPS: usize = 8_192;
        let mut fixpoint_steps = 0usize;
        let mut fixpoint_overflowed = false;
        let captured_has_same_prompt_shadow =
            |captured: &CapturedSessionDeps, self_sym: Option<UniqueSymbol>| -> bool {
                captured.referenced_syms.iter().any(|&sym| {
                    if Some(sym) == self_sym {
                        return false;
                    }
                    let Some(name) = meta.symbol_names.get(&sym) else {
                        return false;
                    };
                    if is_synthetic_session_sym(sym, name) {
                        return false;
                    }
                    all_top_syms
                        .get(name)
                        .is_some_and(|&final_sym| final_sym != sym)
                        || top_syms
                            .get(name)
                            .is_some_and(|&final_sym| final_sym != sym)
                }) || captured
                    .referenced_builtins
                    .iter()
                    .any(|&bname| all_top_syms.contains_key(bname) || top_syms.contains_key(bname))
            };
        let extract_dep_value_names =
            |captured: &CapturedSessionDeps, self_sym: Option<UniqueSymbol>| -> BTreeSet<String> {
                let mut dep_names = BTreeSet::new();
                for &sym in &captured.referenced_syms {
                    if Some(sym) == self_sym {
                        continue;
                    }
                    let Some(name) = meta.symbol_names.get(&sym) else {
                        continue;
                    };
                    if is_synthetic_session_sym(sym, name) {
                        continue;
                    }
                    dep_names.insert(name.clone());
                }
                for &bname in &captured.referenced_builtins {
                    dep_names.insert(bname.to_string());
                }
                dep_names
            };
        let check_captured_deps_intact =
            |captured: &CapturedSessionDeps,
             self_sym: Option<UniqueSymbol>,
             degraded: &HashSet<UniqueSymbol>,
             active_contracts: &HashSet<String>,
             has_gen_eff: &mut dyn FnMut(&TypeDef) -> bool,
             fixpoint_steps: &mut usize,
             fixpoint_overflowed: &mut bool|
             -> bool {
                if captured.overflowed
                    || (!degraded.is_empty()
                        && captured
                            .referenced_syms
                            .iter()
                            .any(|s| Some(*s) != self_sym && degraded.contains(s)))
                    || captured_has_same_prompt_shadow(captured, self_sym)
                {
                    return false;
                }
                for (dep_local, (expected_qname, expected_sealed)) in &captured.deps {
                    *fixpoint_steps = fixpoint_steps.saturating_add(1);
                    if *fixpoint_steps > MAX_FIXPOINT_STEPS {
                        *fixpoint_overflowed = true;
                        return false;
                    }
                    if overflowed_imported_types.contains(dep_local) {
                        return false;
                    }
                    let Some(cur_def) = self.scopes.type_defs.get(dep_local) else {
                        return false;
                    };
                    if cur_def.qualified_name() != expected_qname.as_str()
                        || type_def_is_sealed(cur_def) != *expected_sealed
                    {
                        return false;
                    }
                    let is_contracted = matches!(
                        cur_def,
                        TypeDef::Contract { .. }
                            | TypeDef::Record(RecordDef {
                                contract: Some(_),
                                ..
                            })
                    );
                    if is_contracted {
                        if !active_contracts.contains(expected_qname) {
                            return false;
                        }
                    } else if !*expected_sealed && has_gen_eff(cur_def) {
                        return false;
                    }
                }
                for (ctor, expected_adt_qname) in &captured.ctor_deps {
                    *fixpoint_steps = fixpoint_steps.saturating_add(1);
                    if *fixpoint_steps > MAX_FIXPOINT_STEPS {
                        *fixpoint_overflowed = true;
                        return false;
                    }
                    if matches!(self.scopes.type_defs.get(ctor), Some(TypeDef::Record(_))) {
                        return false;
                    }
                    let Some(adt_local) = self.scopes.ctor_to_adt.get(ctor) else {
                        return false;
                    };
                    if overflowed_imported_types.contains(adt_local) {
                        return false;
                    }
                    let ok = match self.scopes.type_defs.get(adt_local) {
                        Some(tdef @ TypeDef::Adt(adt)) => {
                            !(adt.is_opaque && adt.sealed)
                                && adt.qualified_name == *expected_adt_qname
                                && adt.constructors.contains_key(ctor)
                                && !has_gen_eff(tdef)
                        }
                        _ => false,
                    };
                    if !ok {
                        return false;
                    }
                }
                for (cqname, expected_sealed) in &captured.canonical_deps {
                    *fixpoint_steps = fixpoint_steps.saturating_add(1);
                    if *fixpoint_steps > MAX_FIXPOINT_STEPS {
                        *fixpoint_overflowed = true;
                        return false;
                    }
                    let Some(cur_def) = self.scopes.canonical_type_defs.get(cqname) else {
                        return false;
                    };
                    if type_def_is_sealed(cur_def) != *expected_sealed {
                        return false;
                    }
                    let is_contracted = matches!(
                        cur_def,
                        TypeDef::Contract { .. }
                            | TypeDef::Record(RecordDef {
                                contract: Some(_),
                                ..
                            })
                    );
                    if is_contracted {
                        if !active_contracts.contains(cqname) {
                            return false;
                        }
                    } else if !*expected_sealed && has_gen_eff(cur_def) {
                        return false;
                    }
                }
                true
            };
        loop {
            let mut removed = false;
            for (_, sym, _, active) in &mut candidate_constrained_fns {
                if !*active {
                    continue;
                }
                fixpoint_steps = fixpoint_steps.saturating_add(1);
                if fixpoint_steps > MAX_FIXPOINT_STEPS {
                    fixpoint_overflowed = true;
                    break;
                }
                let ok = self
                    .scopes
                    .session_constrained_fn_deps
                    .get(sym)
                    .is_some_and(|captured| {
                        check_captured_deps_intact(
                            captured,
                            Some(*sym),
                            &degraded_top_syms,
                            &active_top_contract_qnames,
                            &mut has_gen_eff,
                            &mut fixpoint_steps,
                            &mut fixpoint_overflowed,
                        )
                    });
                if fixpoint_overflowed {
                    break;
                }
                if !ok {
                    *active = false;
                    degraded_top_syms.insert(*sym);
                    removed = true;
                }
            }
            if !fixpoint_overflowed {
                for qname in &active_user_contract_candidates {
                    fixpoint_steps = fixpoint_steps.saturating_add(1);
                    if fixpoint_steps > MAX_FIXPOINT_STEPS {
                        fixpoint_overflowed = true;
                        break;
                    }
                    if !active_top_contract_qnames.contains(qname) {
                        continue;
                    }
                    let ok = self
                        .scopes
                        .session_contract_deps
                        .get(qname)
                        .is_some_and(|captured| {
                            check_captured_deps_intact(
                                captured,
                                None,
                                &degraded_top_syms,
                                &active_top_contract_qnames,
                                &mut has_gen_eff,
                                &mut fixpoint_steps,
                                &mut fixpoint_overflowed,
                            )
                        });
                    if fixpoint_overflowed {
                        break;
                    }
                    if !ok {
                        active_top_contract_qnames.remove(qname);
                        removed = true;
                    }
                }
            }
            if fixpoint_overflowed {
                for qname in &active_user_contract_candidates {
                    active_top_contract_qnames.remove(qname);
                }
                for (_, sym, _, active) in &mut candidate_constrained_fns {
                    if *active {
                        *active = false;
                        degraded_top_syms.insert(*sym);
                    }
                }
                break;
            }
            if !removed {
                break;
            }
        }

        for (name, sym, ordinal, active) in candidate_constrained_fns {
            if !active {
                continue;
            }
            if let Some(captured) = self.scopes.session_constrained_fn_deps.get(&sym) {
                let dep_value_names = extract_dep_value_names(captured, Some(sym));
                out.replayable_constrained_fn_names.insert(name.clone());
                out.constrained_fn_decls.push(ExtractedConstrainedFnDecl {
                    name,
                    ordinal,
                    dep_local_qnames: captured.deps.clone(),
                    ctor_deps: captured.ctor_deps.clone(),
                    canonical_deps: captured.canonical_deps.clone(),
                    dep_value_names,
                });
            }
        }

        let captured_hits_degraded = |captured: &CapturedSessionDeps| -> bool {
            !degraded_top_syms.is_empty()
                && captured
                    .referenced_syms
                    .iter()
                    .any(|s| degraded_top_syms.contains(s))
        };

        out.unpersisted_imported_type_names = overflowed_imported_types;

        for (name, (ordinal, _td)) in user_contracted_decls {
            let Some(def) = self.scopes.type_defs.get(&name) else {
                continue;
            };
            let is_contracted = matches!(
                def,
                TypeDef::Contract { .. }
                    | TypeDef::Record(RecordDef {
                        contract: Some(_),
                        ..
                    })
            );
            if !is_contracted {
                continue;
            }
            let pinned_qname = def.qualified_name().to_string();
            let captured = self
                .scopes
                .session_contract_deps
                .get(&pinned_qname)
                .cloned()
                .unwrap_or_else(|| CapturedSessionDeps {
                    overflowed: true,
                    ..CapturedSessionDeps::default()
                });
            let dep_value_names = extract_dep_value_names(&captured, None);
            let dep_overflowed = fixpoint_overflowed
                || captured.overflowed
                || captured_hits_degraded(&captured)
                || captured_has_same_prompt_shadow(&captured, None)
                || !active_top_contract_qnames.contains(&pinned_qname);
            let has_generative_effects = has_gen_eff(def);
            let sealed_stub = Self::seal_contracted_type_def(def, &mut budget);
            out.shadowed_by_contract_names.insert(name.clone());
            out.contracted_type_decls.push(ExtractedContractedDecl {
                name,
                ordinal,
                pinned_qname,
                dep_local_qnames: captured.deps,
                ctor_deps: captured.ctor_deps,
                canonical_deps: captured.canonical_deps,
                dep_value_names,
                sealed_stub,
                has_generative_effects,
                dep_overflowed,
            });
        }

        if !fixpoint_overflowed {
            for (ordinal, imp) in user_impl_decls {
                let Some(captured) = self.scopes.session_impl_deps.get(&imp.dict_field_name) else {
                    continue;
                };
                if captured.overflowed
                    || captured_hits_degraded(captured)
                    || captured_has_same_prompt_shadow(captured, None)
                {
                    continue;
                }
                let dep_value_names = extract_dep_value_names(captured, None);
                out.impl_decls.push(ExtractedImplDecl {
                    ordinal,
                    dep_local_qnames: captured.deps.clone(),
                    ctor_deps: captured.ctor_deps.clone(),
                    canonical_deps: captured.canonical_deps.clone(),
                    dep_value_names,
                });
            }
        }

        for local_name in imported_type_names {
            let Some(def) = self.scopes.type_defs.get(&local_name) else {
                continue;
            };
            self.try_insert_session_imported_type(
                local_name,
                def,
                &active_top_contract_qnames,
                &mut out,
                &mut budget,
            );
        }

        // Collect canonical `PortableTypeDef` closures for every non-sentinel,
        // non-reserved-builtin `Ty::Named` referenced by any persisted value or
        // module scheme so subsequent prompts preserve benign field access and
        // exact semantic opacity checks.
        let mut scheme_named_refs: Vec<String> = Vec::new();
        let mut seen_scheme_refs: HashSet<String> = HashSet::new();
        let mut val_keys: Vec<&String> = out.value_schemes.keys().collect();
        val_keys.sort();
        for key in val_keys {
            if let Some(sch) = out.value_schemes.get(key) {
                if !Self::collect_scheme_named_refs(
                    sch,
                    &mut scheme_named_refs,
                    &mut seen_scheme_refs,
                    &mut budget,
                ) {
                    break;
                }
            }
        }
        let mut mod_stack: Vec<(&SessionModuleSchemes, usize)> = Vec::new();
        let mut mod_keys: Vec<&String> = out.module_schemes.keys().collect();
        mod_keys.sort();
        for key in mod_keys.into_iter().rev() {
            if let Some(smods) = out.module_schemes.get(key) {
                mod_stack.push((smods, 0));
            }
        }
        while let Some((smods, depth)) = mod_stack.pop() {
            if budget == 0 {
                break;
            }
            if depth > 32 {
                continue;
            }
            let mut s_keys: Vec<&String> = smods.schemes.keys().collect();
            s_keys.sort();
            for sk in s_keys {
                if let Some(sch) = smods.schemes.get(sk) {
                    if !Self::collect_scheme_named_refs(
                        sch,
                        &mut scheme_named_refs,
                        &mut seen_scheme_refs,
                        &mut budget,
                    ) {
                        break;
                    }
                }
            }
            if budget == 0 {
                break;
            }
            let mut sub_keys: Vec<&String> = smods.nested.keys().collect();
            sub_keys.sort();
            for subk in sub_keys.into_iter().rev() {
                if let Some(sub) = smods.nested.get(subk) {
                    mod_stack.push((sub, depth + 1));
                }
            }
        }
        for qname in scheme_named_refs {
            if out.imported_canonical_type_defs.contains_key(&qname)
                || active_top_contract_qnames.contains(&qname)
            {
                continue;
            }
            if budget == 0 {
                break;
            }
            let Some(def) = self.scopes.canonical_type_defs.get(&qname) else {
                continue;
            };
            if let Some(closure) =
                self.collect_type_def_closure(def, &active_top_contract_qnames, &mut budget)
            {
                let new_keys = closure
                    .keys()
                    .filter(|k| !out.imported_canonical_type_defs.contains_key(*k))
                    .count();
                if out
                    .imported_canonical_type_defs
                    .len()
                    .saturating_add(new_keys)
                    <= MAX_SESSION_CANONICAL_TYPE_DEFS
                {
                    for (cqname, cdef) in closure {
                        out.imported_canonical_type_defs.insert(cqname, cdef);
                    }
                }
            } else if out.imported_canonical_type_defs.len() < MAX_SESSION_CANONICAL_TYPE_DEFS
                && budget > 0
            {
                if let Some(sealed_stub) = Self::seal_contracted_type_def(def, &mut budget) {
                    out.imported_canonical_type_defs.insert(qname, sealed_stub);
                }
            }
        }

        (out, non_constrained_export_names)
    }

    fn extract_session_module_exports(
        &self,
        exports: &ModuleExports,
        budget: &mut usize,
        span: &Span,
        depth: usize,
        degraded: &mut bool,
    ) -> Option<SessionModuleSchemes> {
        if depth > 32 || *budget == 0 {
            *degraded = true;
            return Some(SessionModuleSchemes {
                truncated_opaque: true,
                ..SessionModuleSchemes::default()
            });
        }
        if !exports.traits.traits.is_empty()
            || !exports.traits.backing_traits.is_empty()
            || !exports.traits.method_to_trait.is_empty()
            || !exports.traits.impls.is_empty()
            || !exports.traits.types.is_empty()
            || !exports.traits.contracts.is_empty()
            || !exports.traits.effect_aliases.is_empty()
        {
            *degraded = true;
        }
        let mut schemes = HashMap::new();
        for (fname, sch) in &exports.schemes {
            if !sch.trait_bounds.is_empty() {
                *degraded = true;
                continue;
            }
            match self.resolve_scheme_for_export(sch, budget, span) {
                Ok(resolved) => {
                    let may_hold_opaque = self.ty_may_contain_std_map_path_module(&resolved.ty);
                    let closed_safe = self.scheme_is_session_closed_safe(&resolved);
                    let persistable = Self::scheme_is_persistable_shape(&resolved);
                    if closed_safe {
                        schemes.insert(fname.clone(), resolved);
                    } else if may_hold_opaque {
                        *degraded = true;
                        schemes.insert(fname.clone(), Scheme::mono(std_map_path_module_ty()));
                    } else if persistable {
                        *degraded = true;
                        schemes.insert(fname.clone(), Scheme::mono(opaque_session_value_ty()));
                    } else {
                        *degraded = true;
                    }
                }
                Err(_) => {
                    *budget = 0;
                    *degraded = true;
                    return Some(SessionModuleSchemes {
                        truncated_opaque: true,
                        ..SessionModuleSchemes::default()
                    });
                }
            }
        }
        let mut nested = HashMap::new();
        for (sub_name, sub_exports) in &exports.nested {
            if let Some(sub) = self.extract_session_module_exports(
                sub_exports,
                budget,
                span,
                depth + 1,
                degraded,
            ) {
                if sub.truncated_opaque {
                    *degraded = true;
                    schemes.insert(sub_name.clone(), Scheme::mono(std_map_path_module_ty()));
                }
                nested.insert(sub_name.clone(), sub);
            }
        }
        let mut std_map_path_exports = HashMap::new();
        for (fname, &kind) in &exports.std_map_path_exports {
            let cost = Self::ty_str_cost(fname);
            if cost > *budget {
                *budget = 0;
                *degraded = true;
                return Some(SessionModuleSchemes {
                    truncated_opaque: true,
                    ..SessionModuleSchemes::default()
                });
            }
            *budget -= cost;
            std_map_path_exports.insert(fname.clone(), kind);
        }
        if schemes.is_empty() && nested.is_empty() && std_map_path_exports.is_empty() {
            None
        } else {
            Some(SessionModuleSchemes {
                schemes,
                nested,
                std_map_path_exports,
                truncated_opaque: false,
                imported_type_defs: BTreeMap::new(),
                imported_canonical_type_defs: BTreeMap::new(),
                imported_ctor_owners: None,
                unconstrained_effect_names: HashSet::new(),
            })
        }
    }

    /// Returns `true` when `scheme` is a closed scheme safe to persist across
    /// REPL `Session` turns without leaking free arena variables, Skolems,
    /// unloaded built-in sentinels, or non-builtin generative effect IDs
    /// (including transitively inside nominal `TypeDef` bodies, even when
    /// sealed opaque).
    fn scheme_is_session_closed_safe(&self, scheme: &Scheme) -> bool {
        const MAX_STEPS: usize = 4096;
        if !scheme.trait_bounds.is_empty() {
            return false;
        }
        let bound_ty: HashSet<TyVarId> = scheme.ty_vars.iter().map(|&(id, _)| id).collect();
        let bound_row: HashSet<RowVarId> = scheme.row_vars.iter().copied().collect();
        let dyn_rec_rows: HashSet<RowVarId> =
            scheme.dynamic_record_rows.iter().copied().collect();
        for rv in &dyn_rec_rows {
            if bound_row.contains(rv) {
                return false;
            }
        }
        let mut ty_stack: Vec<&Ty> = vec![&scheme.ty];
        let mut pte_stack: Vec<&PortableTypeExpr> = Vec::new();
        let mut visited_named: HashSet<String> = HashSet::new();

        fn push_type_def_all<'a>(def: &'a TypeDef, pte_stack: &mut Vec<&'a PortableTypeExpr>) {
            match def {
                TypeDef::Adt(adt) => {
                    for payload in adt.constructors.values().flatten() {
                        pte_stack.push(payload);
                    }
                }
                TypeDef::Record(rec) => {
                    for (_, fte) in &rec.fields {
                        pte_stack.push(fte);
                    }
                }
                TypeDef::Alias { target, .. } => {
                    pte_stack.push(target);
                }
                TypeDef::Contract { base, .. } => {
                    pte_stack.push(base);
                }
            }
        }

        for (tv, rc) in &scheme.record_constraints {
            if !bound_ty.contains(tv) {
                return false;
            }
            for fty in rc.fields.values() {
                ty_stack.push(fty);
            }
            if let Some(ref hom) = rc.homogeneous {
                ty_stack.push(hom);
            }
        }
        for (rv, hty) in &scheme.homogeneous_rows {
            if !bound_row.contains(rv) {
                return false;
            }
            ty_stack.push(hty);
        }
        for (rv, _) in &scheme.lacks_rows {
            if !bound_row.contains(rv) {
                return false;
            }
        }
        let mut steps = 0usize;
        while !ty_stack.is_empty() || !pte_stack.is_empty() {
            if let Some(cur) = ty_stack.pop() {
                steps += 1;
                if steps > MAX_STEPS {
                    return false;
                }
                match cur {
                    Ty::Var(id) => {
                        if !bound_ty.contains(id) {
                            return false;
                        }
                    }
                    Ty::Skolem(_, _) => return false,
                    Ty::EffectHandle { tag, arg, ret } => {
                        if tag.id >= 100 {
                            return false;
                        }
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                    }
                    Ty::Function { arg, ret, effect } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        let mut er = effect;
                        loop {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return false;
                            }
                            match er {
                                EffectRow::Empty => break,
                                EffectRow::Extend { tag, tail } => {
                                    if tag.id >= 100 {
                                        return false;
                                    }
                                    er = tail;
                                }
                                EffectRow::Var(rv) => {
                                    if !bound_row.contains(rv) {
                                        return false;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        let allow_dyn_rec = matches!(cur, Ty::Record(_));
                        let mut fr = row;
                        loop {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return false;
                            }
                            match fr {
                                FieldRow::Empty => break,
                                FieldRow::Extend { ty, tail, .. } => {
                                    ty_stack.push(ty);
                                    fr = tail;
                                }
                                FieldRow::Var(rv) => {
                                    if !bound_row.contains(rv)
                                        && !(allow_dyn_rec && dyn_rec_rows.contains(rv))
                                    {
                                        return false;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => ty_stack.push(e),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::Named(qname, xs) => {
                        if qname.starts_with("__kikko_unloaded::") {
                            return false;
                        }
                        for x in xs {
                            ty_stack.push(x);
                        }
                        if qname != STD_MAP_PATH_MODULE_TY_NAME
                            && qname != OPAQUE_SESSION_VALUE_TY_NAME
                            && crate::common::builtin_type_arity(qname).is_none()
                            && visited_named.insert(qname.clone())
                        {
                            if let Some(def) = self
                                .lookup_canonical_type_def(qname)
                                .or_else(|| self.scopes.type_defs.get(qname))
                            {
                                push_type_def_all(def, &mut pte_stack);
                            } else if qname.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                                return false;
                            }
                        }
                    }
                    _ => {}
                }
            } else if let Some(pte) = pte_stack.pop() {
                steps += 1;
                if steps > MAX_STEPS {
                    return false;
                }
                match pte {
                    PortableTypeExpr::Function { arg, ret, effects } => {
                        if let Some(eff) = effects {
                            if portable_effect_row_has_generative_effects(
                                eff,
                                &mut steps,
                                MAX_STEPS,
                            ) {
                                return false;
                            }
                        }
                        pte_stack.push(arg);
                        pte_stack.push(ret);
                    }
                    PortableTypeExpr::Constrained {
                        constraints,
                        has_fields,
                        ty,
                    } => {
                        for c in constraints {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return false;
                            }
                            if let Some(eff) = &c.effect {
                                if portable_effect_row_has_generative_effects(
                                    eff,
                                    &mut steps,
                                    MAX_STEPS,
                                ) {
                                    return false;
                                }
                            }
                        }
                        for hf in has_fields {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return false;
                            }
                            for (_, fte) in &hf.fields {
                                pte_stack.push(fte);
                            }
                        }
                        pte_stack.push(ty);
                    }
                    PortableTypeExpr::Named(dep_qname, dep_args) => {
                        if dep_qname.starts_with("__kikko_unloaded::") {
                            return false;
                        }
                        for a in dep_args {
                            pte_stack.push(a);
                        }
                        if dep_qname != STD_MAP_PATH_MODULE_TY_NAME
                            && dep_qname != OPAQUE_SESSION_VALUE_TY_NAME
                            && crate::common::builtin_type_arity(dep_qname).is_none()
                            && visited_named.insert(dep_qname.clone())
                        {
                            if let Some(def) = self
                                .lookup_canonical_type_def(dep_qname)
                                .or_else(|| self.scopes.type_defs.get(dep_qname))
                            {
                                push_type_def_all(def, &mut pte_stack);
                            } else if dep_qname.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                                return false;
                            }
                        }
                    }
                    PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => pte_stack.push(e),
                    PortableTypeExpr::Tuple(xs)
                    | PortableTypeExpr::Union(xs)
                    | PortableTypeExpr::Intersection(xs) => {
                        for x in xs {
                            pte_stack.push(x);
                        }
                    }
                    PortableTypeExpr::Record { fields, .. } => {
                        for (_, fte) in fields {
                            pte_stack.push(fte);
                        }
                    }
                    PortableTypeExpr::Unit
                    | PortableTypeExpr::Int
                    | PortableTypeExpr::Float
                    | PortableTypeExpr::Bool
                    | PortableTypeExpr::String
                    | PortableTypeExpr::Wildcard
                    | PortableTypeExpr::Var(_)
                    | PortableTypeExpr::Never
                    | PortableTypeExpr::LitBool(_)
                    | PortableTypeExpr::LitInt(_)
                    | PortableTypeExpr::LitString(_)
                    | PortableTypeExpr::LitKeyword(_) => {}
                }
            }
        }
        true
    }

    /// Returns `true` when `scheme`'s shape warrants persisting across REPL
    /// turns (functions, effect handles, escape-sink annotations, nominal
    /// types, records, negations, unions, intersections, singletons, variants,
    /// or collections).
    fn scheme_is_persistable_shape(scheme: &Scheme) -> bool {
        if !scheme.escape_sink_ty_vars.is_empty()
            || !scheme.escape_sink_row_vars.is_empty()
            || !scheme.dynamic_record_rows.is_empty()
        {
            return true;
        }
        let mut stack: Vec<&Ty> = vec![&scheme.ty];
        let mut steps = 0usize;
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > 4096 {
                return true;
            }
            match cur {
                Ty::Function { .. }
                | Ty::EffectHandle { .. }
                | Ty::Named(_, _)
                | Ty::Record(_)
                | Ty::Neg(_)
                | Ty::Union(_)
                | Ty::Intersection(_)
                | Ty::Singleton(_)
                | Ty::Variant(_)
                | Ty::List(_)
                | Ty::Set(_)
                | Ty::Map(_, _) => return true,
                Ty::Tuple(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Returns `true` strictly when `resolved`'s pruned type is a bare
    /// unconstrained type variable (`?a`) or bare empty collection
    /// (`List[?a]`, `Set[?a]`, or `Map[?k, ?v]` with distinct unconstrained
    /// variables) carrying no record, row, trait, or escape-sink annotations.
    ///
    /// Rejects partially concrete collections such as `Map[Int, _]` or
    /// `List[List[_]]` so REPL `Session` retains their static constraints
    /// across prompts instead of lifting the fail-closed sentinel.
    fn scheme_is_bare_unbound_var_or_empty_collection(&self, resolved: &Scheme) -> bool {
        if !resolved.escape_sink_ty_vars.is_empty()
            || !resolved.escape_sink_row_vars.is_empty()
            || !resolved.dynamic_record_rows.is_empty()
            || !resolved.record_constraints.is_empty()
            || !resolved.homogeneous_rows.is_empty()
            || !resolved.lacks_rows.is_empty()
            || !resolved.trait_bounds.is_empty()
        {
            return false;
        }
        let is_unconstrained_var = |id: TyVarId| {
            matches!(
                self.arena.ty_vars.get(id.0),
                Some(TyVarState::Unbound {
                    kind: VarKind::Any,
                    record: None,
                    ..
                })
            )
        };
        match &resolved.ty {
            Ty::Var(id) => is_unconstrained_var(*id),
            Ty::List(e) | Ty::Set(e) => {
                matches!(e.as_ref(), Ty::Var(id) if is_unconstrained_var(*id))
            }
            Ty::Map(k, v) => matches!(
                (k.as_ref(), v.as_ref()),
                (Ty::Var(kid), Ty::Var(vid))
                    if kid != vid
                        && is_unconstrained_var(*kid)
                        && is_unconstrained_var(*vid)
            ),
            _ => false,
        }
    }

    pub(super) fn verify_residual_host_effects(
        &mut self,
        root_eff: &EffectRow,
        host_effect_sigs: &BTreeMap<String, (Ty, Ty)>,
    ) -> Result<(), Syntax> {
        if host_effect_sigs.is_empty() {
            return Ok(());
        }
        let residual_eff = self.resolve_effect_row(root_eff);
        let (residual_tags, _) = residual_eff.flatten();
        for tag in residual_tags {
            if let Some((exp_arg, exp_ret)) = host_effect_sigs.get(&tag.name) {
                if let Some((act_arg, act_ret, decl_span)) =
                    self.effects.effect_tag_handles.get(&tag).cloned()
                {
                    self.verify_host_effect_signature(
                        &act_arg, &act_ret, exp_arg, exp_ret, &decl_span,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Best-effort decimal literal float-resolution pass used by unchecked
    /// compilation paths (`compile_ast`) when an SST contains `Lit::Decimal`.
    pub(crate) fn resolve_decimal_float_spans(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
    ) -> HashSet<crate::common::SpanKey> {
        let mut unifier = Unifier::new(meta);
        let root_eff = unifier.fresh_effect_row();
        unifier.arena.level += 1;
        let _ = unifier.infer(sst, &root_eff);
        unifier.arena.level -= 1;
        unifier.default_fractional_vars_above(0);
        unifier.collect_decimal_float_spans()
    }

    /// Builds a bounded, display-only structural record type summarizing a
    /// statically known module's exports for editor hover and completions when
    /// the module's static value type is the opaque sentinel `__StdMapPathModule`.
    fn display_module_record_ty(
        &self,
        exports: &ModuleExports,
        depth: usize,
        budget: &mut usize,
    ) -> Ty {
        if depth > 4 || *budget == 0 {
            return std_map_path_module_ty();
        }
        let mut entries: Vec<(&String, &Scheme)> = exports.schemes.iter().collect();
        entries.sort_by_key(|(a, _)| *a);
        let mut fields = BTreeMap::new();
        for (name, sch) in entries {
            if *budget == 0 {
                break;
            }
            let fty = if let Some(sub) = exports.nested.get(name) {
                let raw = self.resolve_ty_bounded(&sch.ty, budget);
                if matches!(&raw, Ty::Named(qn, _) if qn == STD_MAP_PATH_MODULE_TY_NAME) {
                    self.display_module_record_ty(sub, depth + 1, budget)
                } else {
                    raw
                }
            } else {
                self.resolve_ty_bounded(&sch.ty, budget)
            };
            fields.insert(name.clone(), fty);
        }
        Ty::Record(FieldRow::from_fields(fields, None))
    }

    /// Resolves every binding currently in `self.scopes.env` to a clean, display-ready
    /// [`Scheme`] for editor hover and symbol inspection.
    pub(crate) fn resolved_env(&self) -> HashMap<UniqueSymbol, Scheme> {
        self.scopes
            .env
            .iter()
            .map(|(&sym, sch)| {
                let resolved = self.resolve_scheme(sch);
                if matches!(&resolved.ty, Ty::Named(qn, _) if qn == STD_MAP_PATH_MODULE_TY_NAME) {
                    if let Some(exports) = self.scopes.modules.get(&sym) {
                        let mut budget = MAX_RESOLVE_NODES;
                        return (
                            sym,
                            Scheme::mono(self.display_module_record_ty(exports, 0, &mut budget)),
                        );
                    }
                }
                (sym, resolved)
            })
            .collect()
    }

    /// Type-checks `sst` from a fresh [`Unifier`] and returns the final result
    /// (or error), every resolved symbol scheme inferred up to that point, and
    /// the finalized [`TypedSideTable`] for editor hover and inspection.
    pub(crate) fn check_for_inspect(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
    ) -> (
        Result<InferredType, Syntax>,
        HashMap<UniqueSymbol, Scheme>,
        TypedSideTable,
    ) {
        let mut unifier = Unifier::new(meta);
        unifier.enable_side_table();
        let root_eff = unifier.fresh_effect_row();
        unifier.arena.level += 1;
        let res = unifier.infer(sst, &root_eff);
        unifier.arena.level -= 1;
        let inferred = res.and_then(|ty| {
            let (mut top_wanted, top_smartmatches, top_tuple_indices) = unifier.pop_wanted_frame();
            unifier.finalize_top_level_deferred(
                top_smartmatches,
                top_tuple_indices,
                &mut top_wanted,
            )?;
            unifier.improve_wanted_slice(&top_wanted)?;
            let scheme = unifier.generalize_checked(&ty, &sst.span)?;
            let _ = unifier.resolve_wanted_for_scope(top_wanted, None, None, None, true)?;
            let resolved_eff = unifier.resolve_effect_row(&root_eff);
            let (effects, _) = resolved_eff.flatten();
            Ok(InferredType { scheme, effects })
        });
        let env = unifier.resolved_env();
        let side_table = unifier.finish_side_table();
        (inferred, env, side_table)
    }

    /// Imports a standalone [`Scheme`] created by another [`Unifier`] instance
    /// using a shared per-module [`ModuleImportCtx`] so quantified variables in
    /// `ext.ty_vars`/`ext.row_vars` stay polymorphic (with `trait_bounds`,
    /// `VarKind`, `homogeneous_rows`, and `lacks_rows` preserved), while any
    /// unquantified module-shared free variables stay monomorphic and linked
    /// across every export of the same module instance.
    fn import_scheme_with_ctx(
        &mut self,
        ext: &Scheme,
        ctx: &mut ModuleImportCtx,
        span: &crate::common::Span,
    ) -> Result<Scheme, Syntax> {
        self.arena.level += 1;
        let mut ty_map: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &ext.ty_vars {
            ty_map.insert(id, self.fresh_ty_var(kind));
        }
        let mut field_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let mut eff_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let ext_dyn_set: HashSet<RowVarId> = ext.dynamic_record_rows.iter().copied().collect();
        for &rv in &ext.dynamic_record_rows {
            if !ctx.free_dynamic_record_rows.contains(&rv) {
                let fresh_rv = *field_row_map
                    .entry(rv)
                    .or_insert_with(|| self.fresh_dynamic_record_row_id());
                if ext.escape_sink_row_vars.contains(&rv) {
                    self.effects.escape_sink_row_vars.insert(fresh_rv, ());
                }
            }
        }
        let mut bound_eff_vars: HashSet<RowVarId> = HashSet::new();
        for b in &ext.trait_bounds {
            if let Some(ev) = b.eff_var {
                bound_eff_vars.insert(ev);
            }
        }
        let mut ext_field_rvs: HashSet<RowVarId> = HashSet::new();
        let mut ext_eff_rvs: HashSet<RowVarId> = HashSet::new();
        collect_scheme_row_var_kinds(&ext.ty, &mut ext_field_rvs, &mut ext_eff_rvs);
        for (_, rc) in &ext.record_constraints {
            for fty in rc.fields.values() {
                collect_scheme_row_var_kinds(fty, &mut ext_field_rvs, &mut ext_eff_rvs);
            }
            if let Some(ref hom) = rc.homogeneous {
                collect_scheme_row_var_kinds(hom, &mut ext_field_rvs, &mut ext_eff_rvs);
            }
        }
        for (rv, _) in &ext.homogeneous_rows {
            ext_field_rvs.insert(*rv);
        }
        for (rv, _) in &ext.lacks_rows {
            ext_field_rvs.insert(*rv);
        }
        for &rv in &ext.row_vars {
            if ext_dyn_set.contains(&rv) || ctx.free_dynamic_record_rows.contains(&rv) {
                continue;
            }
            if ext_field_rvs.contains(&rv) {
                field_row_map.entry(rv).or_insert_with(|| self.fresh_field_row_var());
            } else if ext_eff_rvs.contains(&rv) || bound_eff_vars.contains(&rv) {
                eff_row_map.entry(rv).or_insert_with(|| self.fresh_effect_row_var());
            }
        }
        for (rv, elem_ty) in &ext.homogeneous_rows {
            let refreshed_elem = self.refresh_scheme_ty(
                elem_ty,
                &mut ty_map,
                &mut field_row_map,
                &mut eff_row_map,
                ctx,
            );
            let fresh_rv = *field_row_map
                .entry(*rv)
                .or_insert_with(|| self.fresh_field_row_var());
            if let RowVarState::UnboundField { level, lacks, .. } = self.arena.row_vars[fresh_rv.0].clone()
            {
                self.set_row_var(
                    fresh_rv,
                    RowVarState::UnboundField {
                        level,
                        homogeneous: Some(refreshed_elem),
                        lacks,
                    },
                );
            }
        }
        for (rv, lacks) in &ext.lacks_rows {
            let fresh_rv = *field_row_map
                .entry(*rv)
                .or_insert_with(|| self.fresh_field_row_var());
            if let RowVarState::UnboundField {
                level,
                homogeneous,
                lacks: existing,
            } = self.arena.row_vars[fresh_rv.0].clone()
            {
                let mut merged = existing;
                merged.extend(lacks.iter().cloned());
                self.set_row_var(
                    fresh_rv,
                    RowVarState::UnboundField {
                        level,
                        homogeneous,
                        lacks: merged,
                    },
                );
            }
        }
        for (v_id, rc) in &ext.record_constraints {
            if let Some(&Ty::Var(fresh_v)) = ty_map.get(v_id) {
                let mut refreshed_fields = BTreeMap::new();
                for (k, fty) in &rc.fields {
                    refreshed_fields.insert(
                        k.clone(),
                        self.refresh_scheme_ty(
                            fty,
                            &mut ty_map,
                            &mut field_row_map,
                            &mut eff_row_map,
                            ctx,
                        ),
                    );
                }
                let refreshed_hom = rc.homogeneous.as_ref().map(|h| {
                    self.refresh_scheme_ty(
                        h,
                        &mut ty_map,
                        &mut field_row_map,
                        &mut eff_row_map,
                        ctx,
                    )
                });
                if let TyVarState::Unbound { level, kind, .. } = self.arena.ty_vars[fresh_v.0] {
                    self.set_ty_var(
                        fresh_v,
                        TyVarState::Unbound {
                            level,
                            kind,
                            record: Some(Box::new(RecordConstraint {
                                fields: refreshed_fields,
                                homogeneous: refreshed_hom,
                            })),
                        },
                    );
                }
            }
        }
        let instantiated = self.refresh_scheme_ty(
            &ext.ty,
            &mut ty_map,
            &mut field_row_map,
            &mut eff_row_map,
            ctx,
        );
        let mut imported_bounds = Vec::with_capacity(ext.trait_bounds.len());
        for bound in &ext.trait_bounds {
            let mut remapped_vars = Vec::with_capacity(bound.ty_vars.len());
            for &v in &bound.ty_vars {
                let Some(Ty::Var(fresh_v)) = ty_map.get(&v).cloned() else {
                    self.arena.level -= 1;
                    return Err(Syntax::error(
                        "Internal type error: imported scheme has unquantified trait bound variable",
                        span,
                    ));
                };
                remapped_vars.push(fresh_v);
            }
            let remapped_eff = match bound.eff_var {
                Some(ev) => {
                    let Some(&fresh_ev) = eff_row_map.get(&ev) else {
                        self.arena.level -= 1;
                        return Err(Syntax::error(
                            "Internal type error: imported scheme has unquantified trait bound effect variable",
                            span,
                        ));
                    };
                    Some(fresh_ev)
                }
                None => None,
            };
            imported_bounds.push(crate::common::TraitBound {
                trait_name: bound.trait_name.clone(),
                ty_vars: remapped_vars,
                eff_var: remapped_eff,
                eq_sig_filter: bound.eq_sig_filter,
            });
        }
        self.arena.level -= 1;
        let mut scheme = self.generalize_unbounded(&instantiated);
        if !imported_bounds.is_empty() {
            let scheme_ty_set: HashSet<TyVarId> =
                scheme.ty_vars.iter().map(|&(id, _)| id).collect();
            for bound in &imported_bounds {
                for &tv in &bound.ty_vars {
                    if !scheme_ty_set.contains(&tv) {
                        return Err(Syntax::error(
                            "Internal type error: imported scheme trait bound variable was not generalized",
                            span,
                        ));
                    }
                }
                if let Some(ev) = bound.eff_var {
                    if !scheme.row_vars.contains(&ev) {
                        scheme.row_vars.push(ev);
                    }
                }
            }
        }
        scheme.trait_bounds = imported_bounds;
        // Remap persisted escape-sink type and row variables in O(N).
        if !ext.escape_sink_ty_vars.is_empty() {
            let scheme_ty_set: HashSet<TyVarId> =
                scheme.ty_vars.iter().map(|&(id, _)| id).collect();
            let mut seen_sink_ty: HashSet<TyVarId> = HashSet::new();
            for &sink_tv in &ext.escape_sink_ty_vars {
                if let Some(&Ty::Var(fresh_v)) = ty_map.get(&sink_tv) {
                    if scheme_ty_set.contains(&fresh_v) && seen_sink_ty.insert(fresh_v) {
                        scheme.escape_sink_ty_vars.push(fresh_v);
                    }
                }
            }
        }
        if !ext.escape_sink_row_vars.is_empty() {
            let scheme_row_set: HashSet<RowVarId> = scheme.row_vars.iter().copied().collect();
            let mut seen_sink_row: HashSet<RowVarId> = HashSet::new();
            for &sink_rv in &ext.escape_sink_row_vars {
                if let Some(&fresh_rv) = field_row_map
                    .get(&sink_rv)
                    .or_else(|| eff_row_map.get(&sink_rv))
                {
                    if scheme_row_set.contains(&fresh_rv) && seen_sink_row.insert(fresh_rv) {
                        scheme.escape_sink_row_vars.push(fresh_rv);
                    }
                }
            }
        }
        Ok(scheme)
    }

    fn alloc_free_ty_var(
        &mut self,
        id: TyVarId,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> Ty {
        if let Some(existing) = ctx.free_ty.get(&id) {
            return existing.clone();
        }
        let kind = ctx.free_var_kinds.get(&id).copied().unwrap_or(VarKind::Any);
        let outer_level = self.arena.level.saturating_sub(1);
        let fresh_id = TyVarId(self.arena.ty_vars.len());
        self.arena.ty_vars.push(TyVarState::Unbound {
            level: outer_level,
            kind,
            record: None,
        });
        if ctx.free_escape_sink_ty_vars.contains(&id) {
            self.effects.escape_sink_ty_vars.insert(fresh_id, ());
        }
        let ty = Ty::Var(fresh_id);
        ctx.free_ty.insert(id, ty.clone());
        if let Some(rc) = ctx.free_record_constraints.get(&id).cloned() {
            let mut refreshed_fields = BTreeMap::new();
            for (k, fty) in &rc.fields {
                refreshed_fields.insert(
                    k.clone(),
                    self.refresh_scheme_ty(fty, ty_map, field_row_map, eff_row_map, ctx),
                );
            }
            let refreshed_hom = rc
                .homogeneous
                .as_ref()
                .map(|h| self.refresh_scheme_ty(h, ty_map, field_row_map, eff_row_map, ctx));
            self.set_ty_var(
                fresh_id,
                TyVarState::Unbound {
                    level: outer_level,
                    kind,
                    record: Some(Box::new(RecordConstraint {
                        fields: refreshed_fields,
                        homogeneous: refreshed_hom,
                    })),
                },
            );
        }
        ty
    }

    fn alloc_free_field_row_var(
        &mut self,
        id: RowVarId,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> RowVarId {
        if let Some(&existing) = ctx.free_field_row.get(&id) {
            return existing;
        }
        if ctx.free_dynamic_record_rows.contains(&id) {
            let fresh_id = self.fresh_dynamic_record_row_id();
            if ctx.free_escape_sink_row_vars.contains(&id) {
                self.effects.escape_sink_row_vars.insert(fresh_id, ());
            }
            ctx.free_field_row.insert(id, fresh_id);
            return fresh_id;
        }
        let outer_level = self.arena.level.saturating_sub(1);
        let lacks = ctx.free_lacks_rows.get(&id).cloned().unwrap_or_default();
        let fresh_id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::UnboundField {
            level: outer_level,
            homogeneous: None,
            lacks: lacks.clone(),
        });
        if ctx.free_escape_sink_row_vars.contains(&id) {
            self.effects.escape_sink_row_vars.insert(fresh_id, ());
        }
        ctx.free_field_row.insert(id, fresh_id);
        if let Some(elem_ty) = ctx.free_homogeneous_rows.get(&id).cloned() {
            let refreshed =
                self.refresh_scheme_ty(&elem_ty, ty_map, field_row_map, eff_row_map, ctx);
            self.set_row_var(
                fresh_id,
                RowVarState::UnboundField {
                    level: outer_level,
                    homogeneous: Some(refreshed),
                    lacks,
                },
            );
        }
        fresh_id
    }

    fn alloc_free_eff_row_var(&mut self, id: RowVarId, ctx: &mut ModuleImportCtx) -> RowVarId {
        if let Some(&existing) = ctx.free_eff_row.get(&id) {
            return existing;
        }
        let outer_level = self.arena.level.saturating_sub(1);
        let fresh_id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::UnboundEffect { level: outer_level });
        if ctx.free_escape_sink_row_vars.contains(&id) {
            self.effects.escape_sink_row_vars.insert(fresh_id, ());
        }
        ctx.free_eff_row.insert(id, fresh_id);
        fresh_id
    }

    fn refresh_scheme_ty(
        &mut self,
        ty: &Ty,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> Ty {
        match ty {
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
            | Ty::Skolem(_, _)
            | Ty::Never
            | Ty::Singleton(_) => ty.clone(),
            Ty::Var(id) => {
                if let Some(mapped) = ty_map.get(id) {
                    mapped.clone()
                } else {
                    self.alloc_free_ty_var(*id, ty_map, field_row_map, eff_row_map, ctx)
                }
            }
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|e| self.refresh_scheme_ty(e, ty_map, field_row_map, eff_row_map, ctx))
                    .collect(),
            ),
            Ty::List(elem) => Ty::List(Box::new(self.refresh_scheme_ty(
                elem,
                ty_map,
                field_row_map,
                eff_row_map,
                ctx,
            ))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.refresh_scheme_ty(k, ty_map, field_row_map, eff_row_map, ctx)),
                Box::new(self.refresh_scheme_ty(v, ty_map, field_row_map, eff_row_map, ctx)),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(self.refresh_scheme_ty(
                elem,
                ty_map,
                field_row_map,
                eff_row_map,
                ctx,
            ))),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.refresh_scheme_ty(arg, ty_map, field_row_map, eff_row_map, ctx)),
                ret: Box::new(self.refresh_scheme_ty(ret, ty_map, field_row_map, eff_row_map, ctx)),
                effect: self.refresh_scheme_effect_row(effect, eff_row_map, ctx),
            },
            Ty::Record(row) => Ty::Record(self.refresh_scheme_field_row(
                row,
                ty_map,
                field_row_map,
                eff_row_map,
                ctx,
            )),
            Ty::Variant(row) => Ty::Variant(self.refresh_scheme_field_row(
                row,
                ty_map,
                field_row_map,
                eff_row_map,
                ctx,
            )),
            Ty::Named(name, args) => Ty::Named(
                name.clone(),
                args.iter()
                    .map(|a| self.refresh_scheme_ty(a, ty_map, field_row_map, eff_row_map, ctx))
                    .collect(),
            ),
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag: tag.clone(),
                arg: Box::new(self.refresh_scheme_ty(arg, ty_map, field_row_map, eff_row_map, ctx)),
                ret: Box::new(self.refresh_scheme_ty(ret, ty_map, field_row_map, eff_row_map, ctx)),
            },
            Ty::Union(members) => Ty::union(
                members
                    .iter()
                    .map(|m| self.refresh_scheme_ty(m, ty_map, field_row_map, eff_row_map, ctx))
                    .collect(),
            ),
            Ty::Intersection(members) => Ty::intersection(
                members
                    .iter()
                    .map(|m| self.refresh_scheme_ty(m, ty_map, field_row_map, eff_row_map, ctx))
                    .collect(),
            ),
            Ty::Neg(inner) => Ty::neg(self.refresh_scheme_ty(
                inner,
                ty_map,
                field_row_map,
                eff_row_map,
                ctx,
            )),
            other => other.clone(),
        }
    }

    fn refresh_scheme_field_row(
        &mut self,
        row: &FieldRow,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> FieldRow {
        let mut fields: Vec<(String, Ty)> = Vec::new();
        let mut cur = row;
        let tail = loop {
            match cur {
                FieldRow::Empty => break FieldRow::Empty,
                FieldRow::Var(id) => {
                    let mapped = if let Some(&mapped) = field_row_map.get(id) {
                        mapped
                    } else {
                        self.alloc_free_field_row_var(*id, ty_map, field_row_map, eff_row_map, ctx)
                    };
                    break FieldRow::Var(mapped);
                }
                FieldRow::Extend { label, ty, tail } => {
                    let refreshed =
                        self.refresh_scheme_ty(ty, ty_map, field_row_map, eff_row_map, ctx);
                    fields.push((label.clone(), refreshed));
                    cur = tail;
                }
            }
        };
        let mut acc = tail;
        for (label, ty) in fields.into_iter().rev() {
            acc = FieldRow::Extend {
                label,
                ty: Box::new(ty),
                tail: Box::new(acc),
            };
        }
        acc
    }

    fn refresh_scheme_effect_row(
        &mut self,
        row: &EffectRow,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> EffectRow {
        let mut tags: Vec<EffectTag> = Vec::new();
        let mut cur = row;
        let tail = loop {
            match cur {
                EffectRow::Empty => break EffectRow::Empty,
                EffectRow::Var(id) => {
                    let mapped = if let Some(&mapped) = eff_row_map.get(id) {
                        mapped
                    } else {
                        self.alloc_free_eff_row_var(*id, ctx)
                    };
                    break EffectRow::Var(mapped);
                }
                EffectRow::Extend { tag, tail } => {
                    tags.push(tag.clone());
                    cur = tail;
                }
            }
        };
        let mut acc = tail;
        for tag in tags.into_iter().rev() {
            acc = EffectRow::Extend {
                tag,
                tail: Box::new(acc),
            };
        }
        acc
    }

    /// Converts a template [`Ty`] produced by [`Inject::ty`](crate::common::Inject::ty)
    /// into a quantified [`Scheme`], refreshing every template type/row variable
    /// into fresh solver variables at `level + 1` and generalizing them.
    fn template_ty_to_scheme(&mut self, template: &Ty) -> Scheme {
        self.arena.level += 1;
        let mut ty_map: HashMap<TyVarId, Ty> = HashMap::new();
        let mut field_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let mut eff_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let instantiated = self.refresh_template_ty(
            template,
            &mut ty_map,
            &mut field_row_map,
            &mut eff_row_map,
        );
        self.arena.level -= 1;
        self.generalize_unbounded(&instantiated)
    }

    fn refresh_template_ty(
        &mut self,
        ty: &Ty,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
    ) -> Ty {
        match ty {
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
            | Ty::Skolem(_, _) => ty.clone(),
            Ty::Var(TyVarId(0)) => self.fresh_ty_var(VarKind::Any),
            Ty::Var(id) => ty_map
                .entry(*id)
                .or_insert_with(|| self.fresh_ty_var(VarKind::Any))
                .clone(),
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|e| self.refresh_template_ty(e, ty_map, field_row_map, eff_row_map))
                    .collect(),
            ),
            Ty::List(elem) => Ty::List(Box::new(
                self.refresh_template_ty(elem, ty_map, field_row_map, eff_row_map),
            )),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.refresh_template_ty(k, ty_map, field_row_map, eff_row_map)),
                Box::new(self.refresh_template_ty(v, ty_map, field_row_map, eff_row_map)),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(
                self.refresh_template_ty(elem, ty_map, field_row_map, eff_row_map),
            )),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.refresh_template_ty(arg, ty_map, field_row_map, eff_row_map)),
                ret: Box::new(self.refresh_template_ty(ret, ty_map, field_row_map, eff_row_map)),
                effect: self.refresh_template_effect_row(effect, eff_row_map),
            },
            Ty::Record(row) => Ty::Record(
                self.refresh_template_field_row(row, ty_map, field_row_map, eff_row_map),
            ),
            Ty::Variant(row) => Ty::Variant(
                self.refresh_template_field_row(row, ty_map, field_row_map, eff_row_map),
            ),
            Ty::Named(name, args) => Ty::Named(
                name.clone(),
                args.iter()
                    .map(|a| self.refresh_template_ty(a, ty_map, field_row_map, eff_row_map))
                    .collect(),
            ),
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag: tag.clone(),
                arg: Box::new(self.refresh_template_ty(arg, ty_map, field_row_map, eff_row_map)),
                ret: Box::new(self.refresh_template_ty(ret, ty_map, field_row_map, eff_row_map)),
            },
            Ty::Union(members) => Ty::union(
                members
                    .iter()
                    .map(|m| self.refresh_template_ty(m, ty_map, field_row_map, eff_row_map))
                    .collect(),
            ),
            Ty::Intersection(members) => Ty::intersection(
                members
                    .iter()
                    .map(|m| self.refresh_template_ty(m, ty_map, field_row_map, eff_row_map))
                    .collect(),
            ),
            Ty::Neg(inner) => Ty::neg(
                self.refresh_template_ty(inner, ty_map, field_row_map, eff_row_map),
            ),
            Ty::Never => Ty::Never,
            Ty::Singleton(s) => Ty::Singleton(s.clone()),
            other => other.clone(),
        }
    }

    fn refresh_template_field_row(
        &mut self,
        row: &FieldRow,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
    ) -> FieldRow {
        let mut fields: Vec<(String, Ty)> = Vec::new();
        let mut cur = row;
        let tail = loop {
            match cur {
                FieldRow::Empty => break FieldRow::Empty,
                FieldRow::Var(RowVarId(0)) => break FieldRow::Var(self.fresh_field_row_var()),
                FieldRow::Var(id) => {
                    let fresh = *field_row_map
                        .entry(*id)
                        .or_insert_with(|| self.fresh_field_row_var());
                    break FieldRow::Var(fresh);
                }
                FieldRow::Extend { label, ty, tail } => {
                    let refreshed =
                        self.refresh_template_ty(ty, ty_map, field_row_map, eff_row_map);
                    fields.push((label.clone(), refreshed));
                    cur = tail;
                }
            }
        };
        let mut acc = tail;
        for (label, ty) in fields.into_iter().rev() {
            acc = FieldRow::Extend {
                label,
                ty: Box::new(ty),
                tail: Box::new(acc),
            };
        }
        acc
    }

    fn refresh_template_effect_row(
        &mut self,
        row: &EffectRow,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
    ) -> EffectRow {
        let mut tags: Vec<EffectTag> = Vec::new();
        let mut cur = row;
        let tail = loop {
            match cur {
                EffectRow::Empty => break EffectRow::Empty,
                EffectRow::Var(RowVarId(0)) => break self.fresh_effect_row(),
                EffectRow::Var(id) => {
                    let fresh = *eff_row_map
                        .entry(*id)
                        .or_insert_with(|| match self.fresh_effect_row() {
                            EffectRow::Var(v) => v,
                            _ => unreachable!(),
                        });
                    break EffectRow::Var(fresh);
                }
                EffectRow::Extend { tag, tail } => {
                    tags.push(tag.clone());
                    cur = tail;
                }
            }
        };
        let mut acc = tail;
        for tag in tags.into_iter().rev() {
            acc = EffectRow::Extend {
                tag,
                tail: Box::new(acc),
            };
        }
        acc
    }

    fn refresh_host_effect_ty(&mut self, ty: &Ty, open_records: bool) -> Ty {
        let mut ty_map = HashMap::new();
        let mut field_row_map = HashMap::new();
        let mut eff_row_map = HashMap::new();
        self.refresh_host_effect_ty_inner(
            ty,
            open_records,
            &mut ty_map,
            &mut field_row_map,
            &mut eff_row_map,
        )
    }

    fn refresh_host_effect_ty_inner(
        &mut self,
        ty: &Ty,
        open_records: bool,
        ty_map: &mut HashMap<TyVarId, Ty>,
        field_row_map: &mut HashMap<RowVarId, RowVarId>,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
    ) -> Ty {
        match ty {
            Ty::Named(name, args) if name == "Option" && args.len() == 1 => {
                let inner = self.refresh_host_effect_ty_inner(
                    &args[0],
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                );
                if let Some(tdef) = self.scopes.canonical_type_defs.get("Option") {
                    Self::record_session_canonical_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        tdef,
                    );
                    Ty::Named(name.clone(), vec![inner])
                } else {
                    self.option_ty(inner)
                }
            }
            Ty::Named(name, args) if name == "Result" && args.len() == 2 => {
                let ok = self.refresh_host_effect_ty_inner(
                    &args[0],
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                );
                let err = self.refresh_host_effect_ty_inner(
                    &args[1],
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                );
                if let Some(tdef) = self.scopes.canonical_type_defs.get("Result") {
                    Self::record_session_canonical_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        tdef,
                    );
                    Ty::Named(name.clone(), vec![ok, err])
                } else {
                    self.result_ty(ok, err)
                }
            }
            Ty::Named(name, args) if name == "Tcp-Read" && args.is_empty() => {
                if let Some(tdef) = self.scopes.canonical_type_defs.get("Tcp-Read") {
                    Self::record_session_canonical_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        tdef,
                    );
                    Ty::Named(name.clone(), Vec::new())
                } else {
                    if !self.scopes.session_dep_capture_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                    }
                    let mut variants = BTreeMap::new();
                    variants.insert(String::from("Tcp-Data"), Ty::String);
                    variants.insert(String::from("Tcp-Eof"), Ty::Unit);
                    variants.insert(String::from("Tcp-Would-Block"), Ty::Unit);
                    variants.insert(String::from("Tcp-Err"), Ty::String);
                    Ty::Variant(FieldRow::from_fields(
                        variants,
                        Some(self.fresh_field_row_var()),
                    ))
                }
            }
            Ty::Record(row) => {
                let (fields, tail) = row.flatten();
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(
                        k,
                        self.refresh_host_effect_ty_inner(
                            &v,
                            open_records,
                            ty_map,
                            field_row_map,
                            eff_row_map,
                        ),
                    );
                }
                let refreshed_tail = if open_records {
                    Some(self.fresh_field_row_var())
                } else {
                    tail.map(|id| {
                        if id == RowVarId(0) {
                            self.fresh_field_row_var()
                        } else {
                            *field_row_map
                                .entry(id)
                                .or_insert_with(|| self.fresh_field_row_var())
                        }
                    })
                };
                Ty::Record(FieldRow::from_fields(out, refreshed_tail))
            }
            Ty::Named(name, args) => Ty::Named(
                name.clone(),
                args.iter()
                    .map(|a| {
                        self.refresh_host_effect_ty_inner(
                            a,
                            open_records,
                            ty_map,
                            field_row_map,
                            eff_row_map,
                        )
                    })
                    .collect(),
            ),
            Ty::Tuple(xs) => Ty::Tuple(
                xs.iter()
                    .map(|x| {
                        self.refresh_host_effect_ty_inner(
                            x,
                            open_records,
                            ty_map,
                            field_row_map,
                            eff_row_map,
                        )
                    })
                    .collect(),
            ),
            Ty::List(x) => Ty::List(Box::new(self.refresh_host_effect_ty_inner(
                x,
                open_records,
                ty_map,
                field_row_map,
                eff_row_map,
            ))),
            Ty::Set(x) => Ty::Set(Box::new(self.refresh_host_effect_ty_inner(
                x,
                open_records,
                ty_map,
                field_row_map,
                eff_row_map,
            ))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.refresh_host_effect_ty_inner(
                    k,
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                )),
                Box::new(self.refresh_host_effect_ty_inner(
                    v,
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                )),
            ),
            Ty::Variant(row) => {
                let (fields, tail) = row.flatten();
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(
                        k,
                        self.refresh_host_effect_ty_inner(
                            &v,
                            open_records,
                            ty_map,
                            field_row_map,
                            eff_row_map,
                        ),
                    );
                }
                let refreshed_tail = tail.map(|id| {
                    if id == RowVarId(0) {
                        self.fresh_field_row_var()
                    } else {
                        *field_row_map
                            .entry(id)
                            .or_insert_with(|| self.fresh_field_row_var())
                    }
                });
                Ty::Variant(FieldRow::from_fields(out, refreshed_tail))
            }
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.refresh_host_effect_ty_inner(
                    arg,
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                )),
                ret: Box::new(self.refresh_host_effect_ty_inner(
                    ret,
                    open_records,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                )),
                effect: self.refresh_template_effect_row(effect, eff_row_map),
            },
            other => self.refresh_template_ty(other, ty_map, field_row_map, eff_row_map),
        }
    }

    fn verify_host_effect_signature(
        &mut self,
        act_arg: &Ty,
        act_ret: &Ty,
        exp_arg: &Ty,
        exp_ret: &Ty,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let refreshed_ret = self.refresh_host_effect_ty(exp_ret, false);
        self.unify_host_boundary_ty(act_ret, &refreshed_ret, false, span)?;

        let refreshed_arg = self.refresh_host_effect_ty(exp_arg, true);
        let resolved_act_arg = self.resolve_ty(act_arg);
        if let Ty::Record(exp_row) = &refreshed_arg {
            let (exp_fields, _) = self.flatten_field_row(exp_row);
            if let Ty::Tuple(elems) = resolved_act_arg {
                if elems.len() != exp_fields.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Host effect argument arity mismatch: expected {} field(s), found tuple of length {}",
                            exp_fields.len(),
                            elems.len()
                        ),
                        span,
                    ));
                }
                return Ok(());
            }
        }
        self.unify_host_boundary_ty(act_arg, &refreshed_arg, true, span)
    }

    // -------------------------------------------------------------------------
    // Variable allocation & resolution
    // -------------------------------------------------------------------------

    fn fresh_ty_var(&mut self, kind: VarKind) -> Ty {
        let id = TyVarId(self.arena.ty_vars.len());
        self.arena.ty_vars.push(TyVarState::Unbound {
            level: self.arena.level,
            kind,
            record: None,
        });
        Ty::Var(id)
    }

    pub(super) fn fresh_record_var(&mut self, rc: RecordConstraint) -> Ty {
        let id = TyVarId(self.arena.ty_vars.len());
        let level = self.arena.level;
        self.arena.ty_vars.push(TyVarState::Unbound {
            level,
            kind: VarKind::Any,
            record: Some(Box::new(rc)),
        });
        Ty::Var(id)
    }

    pub(super) fn fresh_record_var_checked(
        &mut self,
        rc: RecordConstraint,
        span: &crate::common::Span,
    ) -> Result<Ty, Syntax> {
        let id = TyVarId(self.arena.ty_vars.len());
        let level = self.arena.level;
        let has_payload = !rc.fields.is_empty() || rc.homogeneous.is_some();
        self.arena.ty_vars.push(TyVarState::Unbound {
            level,
            kind: VarKind::Any,
            record: Some(Box::new(rc)),
        });
        if has_payload {
            self.clamp_record_constraint_at(id, level, span)?;
        }
        Ok(Ty::Var(id))
    }

    pub(super) fn record_constraint_of(&self, id: TyVarId) -> Option<&RecordConstraint> {
        match &self.arena.ty_vars[id.0] {
            TyVarState::Unbound {
                record: Some(rc), ..
            } => Some(rc.as_ref()),
            _ => None,
        }
    }

    pub(super) fn clamp_record_constraint_at(
        &mut self,
        id: TyVarId,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let mut visited_ty = HashSet::new();
        visited_ty.insert(id);
        let mut visited_row = HashSet::new();
        let mut budget = MAX_RESOLVE_NODES;
        let mut vars_to_lower: Vec<TyVarId> = Vec::new();
        let mut rows_to_lower: Vec<RowVarId> = Vec::new();
        let mut steps = self.limits.unify_steps;

        let phase1_res: Result<(), Syntax> = {
            let arena = &self.arena;
            let Some(TyVarState::Unbound {
                record: Some(rc), ..
            }) = arena.ty_vars.get(id.0)
            else {
                return Ok(());
            };
            let add_len = rc
                .fields
                .len()
                .saturating_add(usize::from(rc.homogeneous.is_some()));
            if add_len == 0 {
                return Ok(());
            }
            if add_len > budget {
                return Err(Syntax::error(
                    "Type inference exceeded complexity limit (inferred type too large)",
                    span,
                ));
            }
            if steps.saturating_add(add_len) > MAX_UNIFY_STEPS {
                steps = MAX_UNIFY_STEPS.saturating_add(1);
                Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (record constraint too large)",
                    span,
                ))
            } else {
                let mut worklist: Vec<ClampItem<'_>> = Vec::with_capacity(add_len);
                for fty in rc.fields.values() {
                    worklist.push(ClampItem::Ty(fty));
                }
                if let Some(ref hom) = rc.homogeneous {
                    worklist.push(ClampItem::Ty(hom));
                }
                Self::clamp_phase1_collect(
                    arena,
                    &mut worklist,
                    max_level,
                    &mut visited_ty,
                    &mut visited_row,
                    &mut budget,
                    &mut steps,
                    &mut vars_to_lower,
                    &mut rows_to_lower,
                    span,
                )
            }
        };
        self.limits.unify_steps = steps;
        phase1_res?;
        self.apply_clamped_levels(vars_to_lower, rows_to_lower, max_level, span)
    }

    fn fresh_field_row(&mut self) -> FieldRow {
        let id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::UnboundField {
            level: self.arena.level,
            homogeneous: None,
            lacks: BTreeSet::new(),
        });
        FieldRow::Var(id)
    }

    fn fresh_field_row_var(&mut self) -> RowVarId {
        let id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::UnboundField {
            level: self.arena.level,
            homogeneous: None,
            lacks: BTreeSet::new(),
        });
        id
    }

    fn fresh_skolem(&mut self, name: &str) -> Ty {
        let id = self.arena.next_skolem_id;
        self.arena.next_skolem_id += 1;
        self.effects.skolem_levels.insert(id, self.arena.level);
        Ty::Skolem(id, name.to_string())
    }

    /// Wraps compound monomorphic types behind a fresh arena `TyVarState::Link`
    /// so repeated references to a monomorphic binding share a DAG node in O(1)
    /// instead of cloning full subtrees. Scalar, variable, short zero-arg
    /// nominal, and short skolem types stay unboxed.
    pub(super) fn box_mono_ty(&mut self, ty: Ty) -> Ty {
        if let Ty::Skolem(_, ref name) | Ty::Named(ref name, _) = ty {
            let extra = cost::str_cost(name).saturating_sub(1);
            if extra > 0 {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(extra);
            }
        }
        if !is_compound_unboxed_ty(&ty) {
            return ty;
        }
        let id = TyVarId(self.arena.ty_vars.len());
        self.arena.ty_vars.push(TyVarState::Link(ty));
        Ty::Var(id)
    }

    /// Returns the name of the first Skolem in `forbidden` reachable from `ty`, if any.
    pub(super) fn find_escaped_skolem(&self, ty: &Ty, forbidden: &HashSet<u64>) -> Option<String> {
        if forbidden.is_empty() {
            return None;
        }
        let opts = walk::TyDagWalkOpts::default_depth().with_max_depth(None);
        self.visit_ty_dag(
            ty,
            opts,
            || core::ops::ControlFlow::Continue(()),
            |ev| match ev {
                walk::TyDagEvent::Ty(Ty::Skolem(id, name)) if forbidden.contains(id) => {
                    core::ops::ControlFlow::Break(name.clone())
                }
                _ => core::ops::ControlFlow::Continue(()),
            },
        )
    }

    fn fresh_skolem_field_row(&mut self, name: &str) -> FieldRow {
        let rv = RowVarId(self.arena.row_vars.len());
        let level = self.arena.level;
        self.arena.row_vars.push(RowVarState::SkolemField {
            name: name.to_string(),
            level,
        });
        self.effects.skolem_row_levels.insert(rv, level);
        FieldRow::Var(rv)
    }

    pub(super) fn fresh_dynamic_record_row_id(&mut self) -> RowVarId {
        let rv = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::SkolemField {
            name: "..record".to_string(),
            level: 0,
        });
        self.effects.dynamic_record_rows.insert(rv);
        rv
    }

    pub(super) fn fresh_dynamic_record_row(&mut self) -> FieldRow {
        FieldRow::Var(self.fresh_dynamic_record_row_id())
    }

    /// Inserts `sym -> scheme` into `scopes.env`, pushing `sym` onto the
    /// WAM-trailed `live_mut_syms` stack the first time a `mut` symbol enters
    /// the active lexical environment.
    #[inline]
    pub(super) fn env_insert(&mut self, sym: UniqueSymbol, scheme: Scheme) -> Option<Scheme> {
        self.note_non_module_binding(sym);
        let prev = self.scopes.env.insert(sym, scheme);
        if prev.is_none()
            && !self.scopes.mutable_symbols.is_empty()
            && self.scopes.mutable_symbols.contains(&sym)
        {
            self.scopes.live_mut_syms.push((sym, false));
        }
        prev
    }

    /// Returns `(has_open_var, steps_used)` conservatively reporting `true` if
    /// `root` currently reaches any unbound type, field-row, or effect-row
    /// unification variable or exceeds `step_budget`, metering every link-chain
    /// hop and bounding `stack.len()` before pushing slice children.
    fn ty_has_open_unification_var_budgeted(&self, root: &Ty, step_budget: usize) -> (bool, usize) {
        if step_budget == 0 {
            return (true, 0);
        }
        let opts = walk::TyDagWalkOpts::step_bounded(step_budget)
            .with_bound_stack_by_steps(true)
            .with_record_constraints(false)
            .with_homogeneous_rows(false);
        let mut visited = walk::TyDagVisited::default();
        let mut steps = 0usize;
        let hit = walk::visit_ty_dag_raw(
            &self.arena,
            vec![walk::TyDagWork::Ty(root)],
            opts,
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            || core::ops::ControlFlow::Break(true),
            |ev| match ev {
                walk::TyDagEvent::UnboundTyVar(_, _)
                | walk::TyDagEvent::EffectRowTail(_, Some(RowVarState::UnboundEffect { .. }))
                | walk::TyDagEvent::FieldRowTail(_, Some(RowVarState::UnboundField { .. })) => {
                    core::ops::ControlFlow::Break(true)
                }
                _ => core::ops::ControlFlow::Continue(()),
            },
        )
        .unwrap_or(false);
        (hit, steps.min(step_budget))
    }

    /// Prunes exited-scope `mut` bindings in `live_mut_syms[start_idx..]` whose
    /// types contain no open unification variables (so they can never receive a
    /// future local effect or `impl` skolem via a returned closure). Retained
    /// closed bindings are marked `deferred_closed = true` so outer closing
    /// scopes keep them in O(1) without re-scanning, bounded by a strict
    /// per-call step budget debited against `self.limits.unify_steps`.
    pub(in crate::compiler::unify) fn prune_closed_mut_syms_from(&mut self, start_idx: usize) {
        let len = self.scopes.live_mut_syms.len();
        if start_idx >= len {
            return;
        }
        const PRUNE_CALL_STEP_BUDGET: usize = 1024;
        let mut remaining_budget = PRUNE_CALL_STEP_BUDGET;
        let mut write = start_idx;
        let mut read = start_idx;
        while read < len {
            let (sym, deferred_closed) = self.scopes.live_mut_syms[read];
            if deferred_closed {
                if write != read {
                    self.scopes.live_mut_syms[write] = (sym, true);
                }
                write += 1;
                read += 1;
                continue;
            }
            if remaining_budget == 0 {
                while read < len {
                    let (rem_sym, _) = self.scopes.live_mut_syms[read];
                    self.scopes.live_mut_syms[write] = (rem_sym, true);
                    write += 1;
                    read += 1;
                }
                break;
            }
            let (keep, steps_used) = match self.scopes.env.get(&sym) {
                Some(sch) => self.ty_has_open_unification_var_budgeted(&sch.ty, remaining_budget),
                None => (false, 1),
            };
            remaining_budget = remaining_budget.saturating_sub(steps_used);
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(steps_used);
            if keep {
                self.scopes.live_mut_syms[write] = (sym, true);
                write += 1;
            }
            read += 1;
        }
        self.scopes.live_mut_syms.truncate(write);
    }

    fn fresh_effect_row(&mut self) -> EffectRow {
        let id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars
            .push(RowVarState::UnboundEffect { level: self.arena.level });
        EffectRow::Var(id)
    }

    fn fresh_effect_row_var(&mut self) -> RowVarId {
        let id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars
            .push(RowVarState::UnboundEffect { level: self.arena.level });
        id
    }

    fn fresh_effect_tag(&mut self, name: impl Into<String>) -> EffectTag {
        let name = name.into();
        let id = if let Some(mod_id) = self.effects.module_id {
            let local_idx = self.effects.local_effect_counter;
            self.effects.local_effect_counter += 1;
            mod_id.deterministic_effect_tag_id(local_idx, &name)
        } else {
            let id = self.effects.next_effect_id;
            self.effects.next_effect_id += 1;
            id
        };
        EffectTag::user(id, name)
    }

    /// Follows `TyVarState::Link(Ty::Var(_))` chains without cloning compound
    /// targets, returning the terminal `TyVarId` when `ty` starts at a variable.
    pub(super) fn follow_ty_var_link_chain(&self, ty: &Ty) -> Option<TyVarId> {
        let Ty::Var(mut cur_id) = *ty else {
            return None;
        };
        for _ in 0..1024 {
            match self.arena.ty_vars.get(cur_id.0) {
                Some(TyVarState::Link(Ty::Var(next))) => cur_id = *next,
                _ => break,
            }
        }
        Some(cur_id)
    }

    /// Follows `RowVarState::LinkField(FieldRow::Var(_))` chains without
    /// flattening compound rows, returning the terminal `RowVarId` when `row`
    /// starts at a row variable.
    pub(super) fn follow_row_var_link_chain(&self, row: &FieldRow) -> Option<RowVarId> {
        let FieldRow::Var(mut cur_id) = *row else {
            return None;
        };
        for _ in 0..1024 {
            match self.arena.row_vars.get(cur_id.0) {
                Some(RowVarState::LinkField(FieldRow::Var(next))) => cur_id = *next,
                _ => break,
            }
        }
        Some(cur_id)
    }

    fn prune_ty_ref<'a>(&'a self, mut ty: &'a Ty) -> &'a Ty {
        while let Ty::Var(id) = ty {
            match self.arena.ty_vars.get(id.0) {
                Some(TyVarState::Link(target)) => ty = target,
                _ => break,
            }
        }
        ty
    }

    fn prune_ty(&self, ty: &Ty) -> Ty {
        self.prune_ty_ref(ty).clone()
    }

    /// Follows `TyVarState::Link` chains without cloning compound targets,
    /// returning `Some(final_id)` only if the chain terminates at an unbound `Ty::Var`.
    fn prune_ty_var_id(&self, mut id: TyVarId) -> Option<TyVarId> {
        loop {
            match self.arena.ty_vars.get(id.0) {
                Some(TyVarState::Link(Ty::Var(next))) => id = *next,
                Some(TyVarState::Link(_)) => return None,
                _ => return Some(id),
            }
        }
    }

    /// Follows a `FieldRow` spine without cloning any labels or field types,
    /// returning the terminal open/skolem `RowVarId` if any.
    fn resolve_field_row_tail(&self, rv: RowVarId) -> Option<RowVarId> {
        let mut cur = match self.arena.row_vars.get(rv.0)? {
            RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. } => return Some(rv),
            RowVarState::LinkField(next) => next,
            _ => return None,
        };
        loop {
            match cur {
                FieldRow::Empty => return None,
                FieldRow::Extend { tail, .. } => cur = tail,
                FieldRow::Var(id) => match self.arena.row_vars.get(id.0) {
                    Some(RowVarState::LinkField(next)) => cur = next,
                    Some(RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. })
                    | None => return Some(*id),
                    _ => return None,
                },
            }
        }
    }

    /// Follows an `EffectRow` spine without cloning any effect tags, returning
    /// the terminal open `RowVarId` if any.
    fn resolve_effect_row_tail(&self, rv: RowVarId) -> Option<RowVarId> {
        let mut cur = match self.arena.row_vars.get(rv.0)? {
            RowVarState::UnboundEffect { .. } => return Some(rv),
            RowVarState::LinkEffect(next) => next,
            _ => return None,
        };
        loop {
            match cur {
                EffectRow::Empty => return None,
                EffectRow::Extend { tail, .. } => cur = tail,
                EffectRow::Var(id) => match self.arena.row_vars.get(id.0) {
                    Some(RowVarState::LinkEffect(next)) => cur = next,
                    Some(RowVarState::UnboundEffect { .. }) | None => return Some(*id),
                    _ => return None,
                },
            }
        }
    }

    fn resolve_ty(&self, ty: &Ty) -> Ty {
        let mut budget = MAX_RESOLVE_NODES;
        self.resolve_ty_bounded(ty, &mut budget)
    }

    fn resolve_ty_bounded(&self, ty: &Ty, budget: &mut usize) -> Ty {
        self.resolve_ty_inner(ty, budget, 0, ResolveMode::Bounded)
            .unwrap_or_else(|_| ResolveMode::truncated_ty())
    }

    fn resolve_ty_export(
        &self,
        ty: &Ty,
        budget: &mut usize,
        span: &crate::common::Span,
    ) -> Result<Ty, Syntax> {
        self.resolve_ty_inner(ty, budget, 0, ResolveMode::Export(span))
    }

    fn resolve_ty_inner(
        &self,
        ty: &Ty,
        budget: &mut usize,
        depth: usize,
        mode: ResolveMode<'_>,
    ) -> Result<Ty, Syntax> {
        if depth > MAX_TY_WALK_DEPTH {
            return mode.depth_exceeded(budget);
        }
        if !mode.debit(budget, 1)? {
            return Ok(ResolveMode::truncated_ty());
        }
        match self.prune_ty_ref(ty) {
            Ty::Unit => Ok(Ty::Unit),
            Ty::Int => Ok(Ty::Int),
            Ty::Float => Ok(Ty::Float),
            Ty::Rat => Ok(Ty::Rat),
            Ty::Bool => Ok(Ty::Bool),
            Ty::String => Ok(Ty::String),
            Ty::Keyword => Ok(Ty::Keyword),
            Ty::Bytes => Ok(Ty::Bytes),
            Ty::FloatArray => Ok(Ty::FloatArray),
            Ty::Regex => Ok(Ty::Regex),
            Ty::Var(id) => Ok(Ty::Var(*id)),
            Ty::Tuple(elems) => {
                let mut out = Vec::with_capacity(mode.vec_cap(elems.len(), *budget));
                for e in elems {
                    if mode.stop_bounded(*budget) {
                        break;
                    }
                    out.push(self.resolve_ty_inner(e, budget, depth + 1, mode)?);
                }
                Ok(Ty::Tuple(out))
            }
            Ty::List(elem) => Ok(Ty::List(Box::new(
                self.resolve_ty_inner(elem, budget, depth + 1, mode)?,
            ))),
            Ty::Map(k, v) => Ok(Ty::Map(
                Box::new(self.resolve_ty_inner(k, budget, depth + 1, mode)?),
                Box::new(self.resolve_ty_inner(v, budget, depth + 1, mode)?),
            )),
            Ty::Set(elem) => Ok(Ty::Set(Box::new(
                self.resolve_ty_inner(elem, budget, depth + 1, mode)?,
            ))),
            Ty::Function { arg, ret, effect } => Ok(Ty::Function {
                arg: Box::new(self.resolve_ty_inner(arg, budget, depth + 1, mode)?),
                ret: Box::new(self.resolve_ty_inner(ret, budget, depth + 1, mode)?),
                effect: self.resolve_effect_row_inner(effect, budget, mode)?,
            }),
            Ty::Record(row) => Ok(Ty::Record(
                self.resolve_field_row_inner(row, budget, depth + 1, mode)?,
            )),
            Ty::Variant(row) => Ok(Ty::Variant(
                self.resolve_field_row_inner(row, budget, depth + 1, mode)?,
            )),
            Ty::Named(name, args) => {
                if !mode.debit(budget, Self::ty_str_cost(name))? {
                    return Ok(ResolveMode::truncated_ty());
                }
                let mut out = Vec::with_capacity(mode.vec_cap(args.len(), *budget));
                for a in args {
                    if mode.stop_bounded(*budget) {
                        break;
                    }
                    out.push(self.resolve_ty_inner(a, budget, depth + 1, mode)?);
                }
                Ok(Ty::Named(name.clone(), out))
            }
            Ty::EffectHandle { tag, arg, ret } => {
                if !mode.debit(budget, Self::ty_str_cost(&tag.name))? {
                    return Ok(ResolveMode::truncated_ty());
                }
                Ok(Ty::EffectHandle {
                    tag: tag.clone(),
                    arg: Box::new(self.resolve_ty_inner(arg, budget, depth + 1, mode)?),
                    ret: Box::new(self.resolve_ty_inner(ret, budget, depth + 1, mode)?),
                })
            }
            Ty::Skolem(id, name) => {
                if !mode.debit(budget, Self::ty_str_cost(name))? {
                    return Ok(ResolveMode::truncated_ty());
                }
                Ok(Ty::Skolem(*id, name.clone()))
            }
            Ty::Union(members) => {
                let mut out = Vec::with_capacity(mode.vec_cap(members.len(), *budget));
                for m in members {
                    if mode.stop_bounded(*budget) {
                        break;
                    }
                    out.push(self.resolve_ty_inner(m, budget, depth + 1, mode)?);
                }
                let res = Ty::union(out);
                mode.charge_set_op(&res, budget)?;
                Ok(res)
            }
            Ty::Intersection(members) => {
                let mut out = Vec::with_capacity(mode.vec_cap(members.len(), *budget));
                for m in members {
                    if mode.stop_bounded(*budget) {
                        break;
                    }
                    out.push(self.resolve_ty_inner(m, budget, depth + 1, mode)?);
                }
                let res = Ty::intersection(out);
                mode.charge_set_op(&res, budget)?;
                Ok(res)
            }
            Ty::Neg(inner) => {
                let res = Ty::neg(self.resolve_ty_inner(inner, budget, depth + 1, mode)?);
                mode.charge_set_op(&res, budget)?;
                Ok(res)
            }
            Ty::Never => Ok(Ty::Never),
            Ty::Singleton(s) => {
                if let crate::common::SingletonTy::String(lit)
                | crate::common::SingletonTy::Keyword(lit) = s
                {
                    if !mode.debit(budget, Self::ty_str_cost(lit))? {
                        return Ok(ResolveMode::truncated_ty());
                    }
                }
                Ok(Ty::Singleton(s.clone()))
            }
            other => Ok(other.clone()),
        }
    }

    fn resolve_field_row_inner(
        &self,
        row: &FieldRow,
        budget: &mut usize,
        depth: usize,
        mode: ResolveMode<'_>,
    ) -> Result<FieldRow, Syntax> {
        let mut resolved_fields: BTreeMap<String, Ty> = BTreeMap::new();
        let mut tail: Option<RowVarId> = None;
        let mut cur = row;
        loop {
            if mode.stop_bounded(*budget) {
                break;
            }
            match cur {
                FieldRow::Empty => break,
                FieldRow::Var(id) => {
                    if !mode.debit(budget, 1)? {
                        break;
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(RowVarState::LinkField(next)) => cur = next,
                        Some(RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. })
                        | None => {
                            tail = Some(*id);
                            break;
                        }
                        _ => unreachable!("FieldRow variable linked to non-field row"),
                    }
                }
                FieldRow::Extend {
                    label,
                    ty: v,
                    tail: next,
                } => {
                    if resolved_fields.contains_key(label) {
                        if !mode.debit(budget, 1)? {
                            break;
                        }
                        cur = next;
                        continue;
                    }
                    if !mode.debit(budget, Self::ty_str_cost(label))? {
                        break;
                    }
                    let resolved_v = self.resolve_ty_inner(v, budget, depth, mode)?;
                    resolved_fields.insert(label.clone(), resolved_v);
                    cur = next;
                }
            }
        }
        Ok(FieldRow::from_fields(resolved_fields, tail))
    }

    fn resolve_effect_row_inner(
        &self,
        row: &EffectRow,
        budget: &mut usize,
        mode: ResolveMode<'_>,
    ) -> Result<EffectRow, Syntax> {
        let mut tags: BTreeSet<EffectTag> = BTreeSet::new();
        let mut tail: Option<RowVarId> = None;
        let mut cur = row;
        loop {
            if mode.stop_bounded(*budget) {
                break;
            }
            match cur {
                EffectRow::Empty => break,
                EffectRow::Var(id) => {
                    if !mode.debit(budget, 1)? {
                        break;
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(RowVarState::LinkEffect(next)) => cur = next,
                        Some(RowVarState::UnboundEffect { .. }) | None => {
                            tail = Some(*id);
                            break;
                        }
                        _ => unreachable!("EffectRow variable linked to non-effect row"),
                    }
                }
                EffectRow::Extend { tag, tail: next } => {
                    if !mode.debit(budget, Self::ty_str_cost(&tag.name))? {
                        break;
                    }
                    tags.insert(tag.clone());
                    cur = next;
                }
            }
        }
        EffectTag::normalize_set(&mut tags);
        Ok(EffectRow::from_tags(tags, tail))
    }

    fn resolve_effect_row_bounded(&self, row: &EffectRow, budget: &mut usize) -> EffectRow {
        self.resolve_effect_row_inner(row, budget, ResolveMode::Bounded)
            .unwrap_or(EffectRow::Empty)
    }

    fn resolve_effect_row(&self, row: &EffectRow) -> EffectRow {
        let mut budget = MAX_RESOLVE_NODES;
        self.resolve_effect_row_bounded(row, &mut budget)
    }

    fn resolve_record_constraint_inner(
        &self,
        rc: &RecordConstraint,
        budget: &mut usize,
        mode: ResolveMode<'_>,
    ) -> Result<RecordConstraint, Syntax> {
        if mode.is_export() {
            mode.debit(budget, 1)?;
        }
        let field_depth = usize::from(mode.is_export());
        let mut fields = BTreeMap::new();
        for (k, v) in &rc.fields {
            if !mode.debit(budget, Self::ty_str_cost(k))? {
                break;
            }
            fields.insert(k.clone(), self.resolve_ty_inner(v, budget, field_depth, mode)?);
        }
        let homogeneous = if !mode.stop_bounded(*budget) {
            match rc.homogeneous.as_ref() {
                Some(h) => Some(self.resolve_ty_inner(h, budget, field_depth, mode)?),
                None => None,
            }
        } else {
            None
        };
        Ok(RecordConstraint {
            fields,
            homogeneous,
        })
    }

    fn resolve_record_constraint_export(
        &self,
        rc: &RecordConstraint,
        budget: &mut usize,
        span: &crate::common::Span,
    ) -> Result<RecordConstraint, Syntax> {
        self.resolve_record_constraint_inner(rc, budget, ResolveMode::Export(span))
    }

    fn resolve_record_constraint_bounded(
        &self,
        rc: &RecordConstraint,
        budget: &mut usize,
    ) -> RecordConstraint {
        self.resolve_record_constraint_inner(rc, budget, ResolveMode::Bounded)
            .unwrap_or(RecordConstraint {
                fields: BTreeMap::new(),
                homogeneous: None,
            })
    }

    fn resolve_row_var_id(&self, rv: RowVarId) -> Option<RowVarId> {
        match self.arena.row_vars.get(rv.0)? {
            RowVarState::UnboundField { .. }
            | RowVarState::SkolemField { .. }
            | RowVarState::UnboundEffect { .. } => Some(rv),
            RowVarState::LinkField(_) => self.resolve_field_row_tail(rv),
            RowVarState::LinkEffect(_) => self.resolve_effect_row_tail(rv),
        }
    }

    fn resolve_scheme_ty_vars(&self, scheme: &Scheme) -> (Vec<(TyVarId, VarKind)>, HashSet<TyVarId>) {
        let mut ty_vars = Vec::new();
        let mut seen_ty = HashSet::new();
        for &(id, kind) in &scheme.ty_vars {
            if let Some(resolved_id) = self.prune_ty_var_id(id) {
                if seen_ty.insert(resolved_id) {
                    let final_kind = match self.arena.ty_vars[resolved_id.0] {
                        TyVarState::Unbound { kind: k, .. } => k,
                        _ => kind,
                    };
                    ty_vars.push((resolved_id, final_kind));
                }
            }
        }
        (ty_vars, seen_ty)
    }

    fn resolve_scheme_row_vars(&self, scheme: &Scheme) -> (Vec<RowVarId>, HashSet<RowVarId>) {
        let mut row_vars = Vec::new();
        let mut seen_rows = HashSet::new();
        for &rv in &scheme.row_vars {
            if let Some(resolved_rv) = self.resolve_row_var_id(rv) {
                if !self.effects.dynamic_record_rows.contains(&resolved_rv)
                    && seen_rows.insert(resolved_rv)
                {
                    row_vars.push(resolved_rv);
                }
            }
        }
        (row_vars, seen_rows)
    }

    /// Collects every dynamic record row (`..record` skolem) reachable from
    /// `ty`, `homogeneous_rows`, or `record_constraints`, resolving field-row
    /// links under `budget`. Returns `Err(())` when `budget` is exhausted.
    fn collect_dynamic_record_rows_bounded(
        &self,
        ty: &Ty,
        homogeneous_rows: &[(RowVarId, Ty)],
        record_constraints: &[(TyVarId, RecordConstraint)],
        prior: &[RowVarId],
        budget: &mut usize,
    ) -> Result<Vec<RowVarId>, ()> {
        if self.effects.dynamic_record_rows.is_empty() && prior.is_empty() {
            return Ok(Vec::new());
        }
        let prior_set: HashSet<RowVarId> = prior.iter().copied().collect();
        let mut out = Vec::new();
        let mut seen_dyn: HashSet<RowVarId> = HashSet::new();
        let mut visited_ty: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        let mut stack: Vec<&Ty> = Vec::new();
        let initial_push = 1usize.saturating_add(homogeneous_rows.len()).saturating_add(
            record_constraints
                .iter()
                .fold(0usize, |acc, (_, rc)| {
                    acc.saturating_add(rc.fields.len())
                        .saturating_add(usize::from(rc.homogeneous.is_some()))
                }),
        );
        if initial_push > *budget {
            *budget = 0;
            return Err(());
        }
        stack.push(ty);
        for (_, hty) in homogeneous_rows {
            stack.push(hty);
        }
        for (_, rc) in record_constraints {
            for fty in rc.fields.values() {
                stack.push(fty);
            }
            if let Some(ref hom) = rc.homogeneous {
                stack.push(hom);
            }
        }
        while let Some(cur) = stack.pop() {
            if *budget == 0 {
                return Err(());
            }
            *budget -= 1;
            match cur {
                Ty::Var(id) => {
                    if visited_ty.insert(*id) {
                        if let Some(TyVarState::Link(next)) = self.arena.ty_vars.get(id.0) {
                            if stack.len() >= *budget {
                                *budget = 0;
                                return Err(());
                            }
                            stack.push(next);
                        }
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => {
                    if stack.len() >= *budget {
                        *budget = 0;
                        return Err(());
                    }
                    stack.push(e);
                }
                Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => {
                    if stack.len().saturating_add(2) > *budget {
                        *budget = 0;
                        return Err(());
                    }
                    stack.push(k);
                    stack.push(v);
                }
                Ty::Function { arg, ret, .. } => {
                    if stack.len().saturating_add(2) > *budget {
                        *budget = 0;
                        return Err(());
                    }
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                    if xs.len() > *budget || stack.len().saturating_add(xs.len()) > *budget {
                        *budget = 0;
                        return Err(());
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut cur_row = row;
                    loop {
                        if *budget == 0 {
                            return Err(());
                        }
                        *budget -= 1;
                        match cur_row {
                            FieldRow::Empty => break,
                            FieldRow::Extend { ty: fty, tail, .. } => {
                                stack.push(fty);
                                cur_row = tail;
                            }
                            FieldRow::Var(rv) => {
                                if !visited_row.insert(*rv) {
                                    break;
                                }
                                if let Some(RowVarState::LinkField(next)) =
                                    self.arena.row_vars.get(rv.0)
                                {
                                    cur_row = next;
                                    continue;
                                }
                                if (self.effects.dynamic_record_rows.contains(rv)
                                    || prior_set.contains(rv))
                                    && seen_dyn.insert(*rv)
                                {
                                    out.push(*rv);
                                }
                                break;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(out)
    }

    fn resolve_trait_bound(&self, bound: &crate::common::TraitBound) -> Option<crate::common::TraitBound> {
        let mut resolved_vars = Vec::with_capacity(bound.ty_vars.len());
        for &tv in &bound.ty_vars {
            resolved_vars.push(self.prune_ty_var_id(tv)?);
        }
        let eff_var = bound
            .eff_var
            .and_then(|ev| self.resolve_effect_row_tail(ev));
        Some(crate::common::TraitBound {
            trait_name: bound.trait_name.clone(),
            ty_vars: resolved_vars,
            eff_var,
            eq_sig_filter: bound.eq_sig_filter,
        })
    }

    fn project_escape_sink_vars(
        &self,
        prior_ty: &[TyVarId],
        prior_row: &[RowVarId],
        ty_vars: &[(TyVarId, VarKind)],
        row_vars: &[RowVarId],
        allowed_ty: Option<&HashSet<TyVarId>>,
        allowed_row: Option<&HashSet<RowVarId>>,
    ) -> (Vec<TyVarId>, Vec<RowVarId>) {
        let mut escape_sink_ty_vars = Vec::new();
        if !prior_ty.is_empty() || !self.effects.escape_sink_ty_vars.is_empty() {
            let mut seen = HashSet::new();
            for &id in prior_ty {
                if let Some(resolved_id) = self.prune_ty_var_id(id) {
                    if allowed_ty.is_none_or(|s| s.contains(&resolved_id))
                        && seen.insert(resolved_id)
                    {
                        escape_sink_ty_vars.push(resolved_id);
                    }
                }
            }
            if !self.effects.escape_sink_ty_vars.is_empty() {
                for &(id, _) in ty_vars {
                    if self.effects.escape_sink_ty_vars.contains_key(&id) && seen.insert(id) {
                        escape_sink_ty_vars.push(id);
                    }
                }
            }
        }
        let mut escape_sink_row_vars = Vec::new();
        if !prior_row.is_empty() || !self.effects.escape_sink_row_vars.is_empty() {
            let mut seen = HashSet::new();
            for &rv in prior_row {
                if let Some(resolved_rv) = self.resolve_row_var_id(rv) {
                    if allowed_row.is_none_or(|s| s.contains(&resolved_rv))
                        && seen.insert(resolved_rv)
                    {
                        escape_sink_row_vars.push(resolved_rv);
                    }
                }
            }
            if !self.effects.escape_sink_row_vars.is_empty() {
                for &rv in row_vars {
                    if self.effects.escape_sink_row_vars.contains_key(&rv) && seen.insert(rv) {
                        escape_sink_row_vars.push(rv);
                    }
                }
            }
        }
        (escape_sink_ty_vars, escape_sink_row_vars)
    }

    fn resolve_scheme_inner(&self, scheme: &Scheme, quantify_free_for_display: bool) -> Scheme {
        let mut resolve_budget = MAX_RESOLVE_NODES;
        let ty = self.resolve_ty_bounded(&scheme.ty, &mut resolve_budget);
        let (mut ty_vars, mut seen_ty) = self.resolve_scheme_ty_vars(scheme);
        if quantify_free_for_display {
            // Also collect any remaining unbound constrained vars in `ty` so
            // human-facing display always prints `Numeric a => ...` and
            // `r has { ... } => ...` accurately.
            let mut free_ty = Vec::new();
            let mut free_row = Vec::new();
            let mut budget = MAX_RESOLVE_NODES;
            self.collect_unbound_vars(&ty, 0, &mut free_ty, &mut free_row, &mut budget);
            for (id, kind) in free_ty {
                if seen_ty.insert(id) {
                    ty_vars.push((id, kind));
                }
            }
        }
        let mut record_constraints = Vec::new();
        let mut seen_rc = HashSet::new();
        for (id, rc) in &scheme.record_constraints {
            if let Some(resolved_id) = self.prune_ty_var_id(*id) {
                if seen_rc.insert(resolved_id) {
                    let effective_rc = match &self.arena.ty_vars[resolved_id.0] {
                        TyVarState::Unbound {
                            record: Some(live_rc),
                            ..
                        } => self.resolve_record_constraint_bounded(live_rc, &mut resolve_budget),
                        _ => self.resolve_record_constraint_bounded(rc, &mut resolve_budget),
                    };
                    record_constraints.push((resolved_id, effective_rc));
                }
            }
        }
        for &(id, _) in &ty_vars {
            if !seen_rc.contains(&id) {
                if let TyVarState::Unbound {
                    record: Some(live_rc),
                    ..
                } = &self.arena.ty_vars[id.0]
                {
                    seen_rc.insert(id);
                    record_constraints.push((
                        id,
                        self.resolve_record_constraint_bounded(live_rc, &mut resolve_budget),
                    ));
                }
            }
        }
        let (row_vars, seen_rows) = self.resolve_scheme_row_vars(scheme);
        let mut homogeneous_rows = Vec::new();
        let mut seen_hom = HashSet::new();
        for (rv, ety) in &scheme.homogeneous_rows {
            if let Some(resolved_rv) = self.resolve_row_var_id(*rv) {
                if seen_hom.insert(resolved_rv) {
                    let effective_ty = match self.arena.row_vars.get(resolved_rv.0) {
                        Some(RowVarState::UnboundField {
                            homogeneous: Some(live_ty),
                            ..
                        }) => self.resolve_ty_bounded(live_ty, &mut resolve_budget),
                        _ => self.resolve_ty_bounded(ety, &mut resolve_budget),
                    };
                    homogeneous_rows.push((resolved_rv, effective_ty));
                }
            }
        }
        for &rv in &row_vars {
            if !seen_hom.contains(&rv) {
                if let Some(RowVarState::UnboundField {
                    homogeneous: Some(live_ty),
                    ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    seen_hom.insert(rv);
                    homogeneous_rows
                        .push((rv, self.resolve_ty_bounded(live_ty, &mut resolve_budget)));
                }
            }
        }
        let mut lacks_rows = Vec::new();
        let mut seen_lacks = HashSet::new();
        for (rv, lacks) in &scheme.lacks_rows {
            if resolve_budget == 0 {
                break;
            }
            if let Some(resolved_rv) = self.resolve_row_var_id(*rv) {
                if seen_lacks.insert(resolved_rv) {
                    let effective_lacks = match self.arena.row_vars.get(resolved_rv.0) {
                        Some(RowVarState::UnboundField {
                            lacks: live_lacks, ..
                        }) if !live_lacks.is_empty() => live_lacks,
                        _ => lacks,
                    };
                    let mut lacks_cost = 1usize;
                    for name in effective_lacks {
                        lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                        if lacks_cost > resolve_budget {
                            break;
                        }
                    }
                    if lacks_cost > resolve_budget {
                        break;
                    }
                    resolve_budget -= lacks_cost;
                    lacks_rows.push((resolved_rv, effective_lacks.clone()));
                }
            }
        }
        for &rv in &row_vars {
            if resolve_budget == 0 {
                break;
            }
            if !seen_lacks.contains(&rv) {
                if let Some(RowVarState::UnboundField {
                    lacks: live_lacks, ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    if !live_lacks.is_empty() {
                        let mut lacks_cost = 1usize;
                        for name in live_lacks {
                            lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                            if lacks_cost > resolve_budget {
                                break;
                            }
                        }
                        if lacks_cost > resolve_budget {
                            break;
                        }
                        resolve_budget -= lacks_cost;
                        seen_lacks.insert(rv);
                        lacks_rows.push((rv, live_lacks.clone()));
                    }
                }
            }
        }
        let trait_bounds = scheme
            .trait_bounds
            .iter()
            .filter_map(|bound| self.resolve_trait_bound(bound))
            .collect();
        let (escape_sink_ty_vars, escape_sink_row_vars) = self.project_escape_sink_vars(
            &scheme.escape_sink_ty_vars,
            &scheme.escape_sink_row_vars,
            &ty_vars,
            &row_vars,
            Some(&seen_ty),
            Some(&seen_rows),
        );
        let mut dyn_budget = MAX_RESOLVE_NODES;
        let dynamic_record_rows = self
            .collect_dynamic_record_rows_bounded(
                &ty,
                &homogeneous_rows,
                &record_constraints,
                &scheme.dynamic_record_rows,
                &mut dyn_budget,
            )
            .unwrap_or_else(|()| scheme.dynamic_record_rows.clone());
        Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds,
            escape_sink_ty_vars,
            escape_sink_row_vars,
            dynamic_record_rows,
            ty,
        }
    }

    /// Resolves a scheme for human/LSP display (including free constrained
    /// variables in `ty_vars` so constraints print clearly).
    fn resolve_scheme(&self, scheme: &Scheme) -> Scheme {
        self.resolve_scheme_inner(scheme, true)
    }

    /// Resolves a scheme for portable [`ModuleInterface`] export under a single
    /// shared export complexity budget without promoting unquantified
    /// module-shared free variables into `ty_vars`.
    fn resolve_scheme_for_export(
        &self,
        scheme: &Scheme,
        budget: &mut usize,
        span: &crate::common::Span,
    ) -> Result<Scheme, Syntax> {
        let ty = self.resolve_ty_export(&scheme.ty, budget, span)?;
        Self::debit_export_budget(
            budget,
            1usize
                .saturating_add(scheme.ty_vars.len())
                .saturating_add(scheme.row_vars.len()),
            span,
        )?;
        let (ty_vars, seen_ty) = self.resolve_scheme_ty_vars(scheme);
        let mut record_constraints = Vec::new();
        let mut seen_rc = HashSet::new();
        for (id, rc) in &scheme.record_constraints {
            if let Some(resolved_id) = self.prune_ty_var_id(*id) {
                if seen_rc.insert(resolved_id) {
                    let effective_rc = match &self.arena.ty_vars[resolved_id.0] {
                        TyVarState::Unbound {
                            record: Some(live_rc),
                            ..
                        } => self.resolve_record_constraint_export(live_rc, budget, span)?,
                        _ => self.resolve_record_constraint_export(rc, budget, span)?,
                    };
                    record_constraints.push((resolved_id, effective_rc));
                }
            }
        }
        for &(id, _) in &ty_vars {
            if !seen_rc.contains(&id) {
                if let TyVarState::Unbound {
                    record: Some(live_rc),
                    ..
                } = &self.arena.ty_vars[id.0]
                {
                    seen_rc.insert(id);
                    record_constraints.push((
                        id,
                        self.resolve_record_constraint_export(live_rc, budget, span)?,
                    ));
                }
            }
        }
        let (row_vars, seen_rows) = self.resolve_scheme_row_vars(scheme);
        let mut homogeneous_rows = Vec::new();
        let mut seen_hom = HashSet::new();
        for (rv, ety) in &scheme.homogeneous_rows {
            if let Some(resolved_rv) = self.resolve_row_var_id(*rv) {
                if seen_hom.insert(resolved_rv) {
                    let effective_ty = match self.arena.row_vars.get(resolved_rv.0) {
                        Some(RowVarState::UnboundField {
                            homogeneous: Some(live_ty),
                            ..
                        }) => self.resolve_ty_export(live_ty, budget, span)?,
                        _ => self.resolve_ty_export(ety, budget, span)?,
                    };
                    homogeneous_rows.push((resolved_rv, effective_ty));
                }
            }
        }
        for &rv in &row_vars {
            if !seen_hom.contains(&rv) {
                if let Some(RowVarState::UnboundField {
                    homogeneous: Some(live_ty),
                    ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    seen_hom.insert(rv);
                    homogeneous_rows.push((rv, self.resolve_ty_export(live_ty, budget, span)?));
                }
            }
        }
        let mut lacks_rows = Vec::new();
        let mut seen_lacks = HashSet::new();
        for (rv, lacks) in &scheme.lacks_rows {
            if let Some(resolved_rv) = self.resolve_row_var_id(*rv) {
                if seen_lacks.insert(resolved_rv) {
                    let effective_lacks = match self.arena.row_vars.get(resolved_rv.0) {
                        Some(RowVarState::UnboundField {
                            lacks: live_lacks, ..
                        }) if !live_lacks.is_empty() => live_lacks,
                        _ => lacks,
                    };
                    let mut lacks_cost = 1usize;
                    for name in effective_lacks {
                        lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                        if lacks_cost > *budget {
                            break;
                        }
                    }
                    Self::debit_export_budget(budget, lacks_cost, span)?;
                    lacks_rows.push((resolved_rv, effective_lacks.clone()));
                }
            }
        }
        for &rv in &row_vars {
            if !seen_lacks.contains(&rv) {
                if let Some(RowVarState::UnboundField {
                    lacks: live_lacks, ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    if !live_lacks.is_empty() {
                        let mut lacks_cost = 1usize;
                        for name in live_lacks {
                            lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                            if lacks_cost > *budget {
                                break;
                            }
                        }
                        Self::debit_export_budget(budget, lacks_cost, span)?;
                        seen_lacks.insert(rv);
                        lacks_rows.push((rv, live_lacks.clone()));
                    }
                }
            }
        }
        let mut trait_bounds = Vec::new();
        for bound in &scheme.trait_bounds {
            let bound_cost = 1usize
                .saturating_add(bound.ty_vars.len())
                .saturating_add(Self::ty_str_cost(&bound.trait_name));
            Self::debit_export_budget(budget, bound_cost, span)?;
            let Some(resolved_bound) = self.resolve_trait_bound(bound) else {
                return Err(Syntax::error(
                    "Internal type error: unresolved trait bound on exported scheme",
                    span,
                ));
            };
            if !resolved_bound
                .ty_vars
                .iter()
                .all(|tv| seen_ty.contains(tv))
            {
                return Err(Syntax::error(
                    "Internal type error: unquantified trait bound variable on exported scheme",
                    span,
                ));
            }
            if let Some(ev) = bound.eff_var {
                let (tags, tail) = self.flatten_effect_row(&EffectRow::Var(ev));
                if !tags.is_empty()
                    || tail.is_none_or(|r| !seen_rows.contains(&r))
                    || resolved_bound
                        .eff_var
                        .is_none_or(|r| !seen_rows.contains(&r))
                {
                    return Err(Syntax::error(
                        "Internal type error: unquantified trait bound effect variable on exported scheme",
                        span,
                    ));
                }
            }
            trait_bounds.push(resolved_bound);
        }
        let (escape_sink_ty_vars, escape_sink_row_vars) = self.project_escape_sink_vars(
            &scheme.escape_sink_ty_vars,
            &scheme.escape_sink_row_vars,
            &ty_vars,
            &row_vars,
            Some(&seen_ty),
            Some(&seen_rows),
        );
        let dynamic_record_rows = self
            .collect_dynamic_record_rows_bounded(
                &ty,
                &homogeneous_rows,
                &record_constraints,
                &scheme.dynamic_record_rows,
                budget,
            )
            .map_err(|()| {
                Syntax::error(
                    "Module interface export exceeded complexity limit (inferred type too large)",
                    span,
                )
            })?;
        Self::debit_export_budget(
            budget,
            escape_sink_ty_vars
                .len()
                .saturating_add(escape_sink_row_vars.len())
                .saturating_add(dynamic_record_rows.len()),
            span,
        )?;
        Ok(Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds,
            escape_sink_ty_vars,
            escape_sink_row_vars,
            dynamic_record_rows,
            ty,
        })
    }

    fn flatten_field_row(&self, row: &FieldRow) -> (BTreeMap<String, Ty>, Option<RowVarId>) {
        let mut fields = BTreeMap::new();
        let mut cur = row;
        loop {
            match cur {
                FieldRow::Empty => return (fields, None),
                FieldRow::Var(id) => match self.arena.row_vars.get(id.0) {
                    Some(RowVarState::LinkField(next)) => cur = next,
                    Some(RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. })
                    | None => return (fields, Some(*id)),
                    _ => unreachable!("FieldRow variable linked to non-field row"),
                },
                FieldRow::Extend { label, ty, tail } => {
                    fields
                        .entry(label.clone())
                        .or_insert_with(|| (**ty).clone());
                    cur = tail;
                }
            }
        }
    }

    fn flatten_effect_row(&self, row: &EffectRow) -> (BTreeSet<EffectTag>, Option<RowVarId>) {
        let mut tags = BTreeSet::new();
        let mut cur = row;
        loop {
            match cur {
                EffectRow::Empty => {
                    EffectTag::normalize_set(&mut tags);
                    return (tags, None);
                }
                EffectRow::Var(id) => match self.arena.row_vars.get(id.0) {
                    Some(RowVarState::LinkEffect(next)) => cur = next,
                    Some(RowVarState::UnboundEffect { .. }) | None => {
                        EffectTag::normalize_set(&mut tags);
                        return (tags, Some(*id));
                    }
                    _ => unreachable!("EffectRow variable linked to non-effect row"),
                },
                EffectRow::Extend { tag, tail } => {
                    tags.insert(tag.clone());
                    cur = tail;
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Generalization & Instantiation
    // -------------------------------------------------------------------------

    fn collect_unbound_vars(
        &self,
        ty: &Ty,
        min_level_exclusive: usize,
        ty_out: &mut Vec<(TyVarId, VarKind)>,
        row_out: &mut Vec<RowVarId>,
        budget: &mut usize,
    ) {
        let mut ty_seen: HashSet<TyVarId> = ty_out.iter().map(|(id, _)| *id).collect();
        let mut row_seen: HashSet<RowVarId> = row_out.iter().copied().collect();
        self.collect_unbound_vars_inner(
            ty,
            min_level_exclusive,
            ty_out,
            &mut ty_seen,
            row_out,
            &mut row_seen,
            budget,
            0,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_unbound_vars_inner<'a>(
        &'a self,
        ty: &'a Ty,
        min_level_exclusive: usize,
        ty_out: &mut Vec<(TyVarId, VarKind)>,
        ty_seen: &mut HashSet<TyVarId>,
        row_out: &mut Vec<RowVarId>,
        row_seen: &mut HashSet<RowVarId>,
        budget: &mut usize,
        depth: usize,
    ) {
        if *budget == 0 || depth > MAX_TY_WALK_DEPTH {
            *budget = 0;
            return;
        }
        *budget -= 1;
        match self.prune_ty_ref(ty) {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex => {}
            Ty::Var(id) => {
                if let TyVarState::Unbound {
                    level,
                    kind,
                    ref record,
                } = self.arena.ty_vars[id.0]
                {
                    if level > min_level_exclusive && ty_seen.insert(*id) {
                        ty_out.push((*id, kind));
                        if let Some(rc) = record {
                            for fty in rc.fields.values() {
                                self.collect_unbound_vars_inner(
                                    fty,
                                    min_level_exclusive,
                                    ty_out,
                                    ty_seen,
                                    row_out,
                                    row_seen,
                                    budget,
                                    depth + 1,
                                );
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                self.collect_unbound_vars_inner(
                                    hom,
                                    min_level_exclusive,
                                    ty_out,
                                    ty_seen,
                                    row_out,
                                    row_seen,
                                    budget,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    if *budget == 0 {
                        break;
                    }
                    self.collect_unbound_vars_inner(
                        e,
                        min_level_exclusive,
                        ty_out,
                        ty_seen,
                        row_out,
                        row_seen,
                        budget,
                        depth + 1,
                    );
                }
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.collect_unbound_vars_inner(
                    elem,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
            }
            Ty::Map(k, v) => {
                self.collect_unbound_vars_inner(
                    k,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
                self.collect_unbound_vars_inner(
                    v,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_unbound_vars_inner(
                    arg,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
                self.collect_unbound_vars_inner(
                    ret,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
                let mut cur_eff = effect;
                while *budget > 0 {
                    match cur_eff {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tail, .. } => {
                            *budget -= 1;
                            cur_eff = tail;
                        }
                        EffectRow::Var(id) => match self.arena.row_vars.get(id.0) {
                            Some(RowVarState::LinkEffect(next)) => {
                                *budget -= 1;
                                cur_eff = next;
                            }
                            Some(RowVarState::UnboundEffect { level }) => {
                                if *level > min_level_exclusive && row_seen.insert(*id) {
                                    row_out.push(*id);
                                }
                                break;
                            }
                            _ => break,
                        },
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                let mut seen_labels: HashSet<&'a str> = HashSet::new();
                while *budget > 0 {
                    match cur_row {
                        FieldRow::Empty => break,
                        FieldRow::Extend {
                            label,
                            ty: fty,
                            tail,
                        } => {
                            if seen_labels.insert(label.as_str()) {
                                self.collect_unbound_vars_inner(
                                    fty,
                                    min_level_exclusive,
                                    ty_out,
                                    ty_seen,
                                    row_out,
                                    row_seen,
                                    budget,
                                    depth + 1,
                                );
                            } else {
                                *budget -= 1;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                            Some(RowVarState::LinkField(next)) => {
                                *budget -= 1;
                                cur_row = next;
                            }
                            Some(RowVarState::UnboundField {
                                level,
                                homogeneous,
                                ..
                            }) => {
                                if *level > min_level_exclusive
                                    && !self.effects.dynamic_record_rows.contains(rv)
                                    && row_seen.insert(*rv)
                                {
                                    row_out.push(*rv);
                                }
                                if let Some(elem_ty) = homogeneous {
                                    self.collect_unbound_vars_inner(
                                        elem_ty,
                                        min_level_exclusive,
                                        ty_out,
                                        ty_seen,
                                        row_out,
                                        row_seen,
                                        budget,
                                        depth + 1,
                                    );
                                }
                                break;
                            }
                            _ => break,
                        },
                    }
                }
            }
            Ty::Named(_, args) => {
                for a in args {
                    if *budget == 0 {
                        break;
                    }
                    self.collect_unbound_vars_inner(
                        a,
                        min_level_exclusive,
                        ty_out,
                        ty_seen,
                        row_out,
                        row_seen,
                        budget,
                        depth + 1,
                    );
                }
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.collect_unbound_vars_inner(
                    arg,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
                self.collect_unbound_vars_inner(
                    ret,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
            }
            Ty::Skolem(_, _) | Ty::Never | Ty::Singleton(_) => {}
            Ty::Neg(inner) => {
                self.collect_unbound_vars_inner(
                    inner,
                    min_level_exclusive,
                    ty_out,
                    ty_seen,
                    row_out,
                    row_seen,
                    budget,
                    depth + 1,
                );
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in members {
                    if *budget == 0 {
                        break;
                    }
                    self.collect_unbound_vars_inner(
                        m,
                        min_level_exclusive,
                        ty_out,
                        ty_seen,
                        row_out,
                        row_seen,
                        budget,
                        depth + 1,
                    );
                }
            }
            _ => {}
        }
    }

    fn generalize_unbounded(&self, ty: &Ty) -> Scheme {
        let mut ty_vars = Vec::new();
        let mut row_vars = Vec::new();
        let mut budget = MAX_RESOLVE_NODES;
        self.collect_unbound_vars(ty, self.arena.level, &mut ty_vars, &mut row_vars, &mut budget);
        let mut resolve_budget = MAX_RESOLVE_NODES;
        let mut homogeneous_rows = Vec::new();
        let mut lacks_rows = Vec::new();
        for &rv in &row_vars {
            if let RowVarState::UnboundField {
                homogeneous,
                lacks,
                ..
            } = &self.arena.row_vars[rv.0]
            {
                if let Some(elem_ty) = homogeneous {
                    homogeneous_rows
                        .push((rv, self.resolve_ty_bounded(elem_ty, &mut resolve_budget)));
                }
                if !lacks.is_empty() && resolve_budget > 0 {
                    let mut lacks_cost = 1usize;
                    for name in lacks {
                        lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                        if lacks_cost > resolve_budget {
                            break;
                        }
                    }
                    if lacks_cost > resolve_budget {
                        resolve_budget = 0;
                    } else {
                        resolve_budget -= lacks_cost;
                        lacks_rows.push((rv, lacks.clone()));
                    }
                }
            }
        }
        let mut record_constraints = Vec::new();
        for &(id, _) in &ty_vars {
            if let TyVarState::Unbound {
                record: Some(rc), ..
            } = &self.arena.ty_vars[id.0]
            {
                record_constraints.push((
                    id,
                    self.resolve_record_constraint_bounded(rc, &mut resolve_budget),
                ));
            }
        }
        let (escape_sink_ty_vars, escape_sink_row_vars) =
            self.project_escape_sink_vars(&[], &[], &ty_vars, &row_vars, None, None);
        let resolved_ty = self.resolve_ty_bounded(ty, &mut resolve_budget);
        let mut dyn_budget = MAX_RESOLVE_NODES;
        let dynamic_record_rows = self
            .collect_dynamic_record_rows_bounded(
                &resolved_ty,
                &homogeneous_rows,
                &record_constraints,
                &[],
                &mut dyn_budget,
            )
            .unwrap_or_default();
        Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds: Vec::new(),
            escape_sink_ty_vars,
            escape_sink_row_vars,
            dynamic_record_rows,
            ty: resolved_ty,
        }
    }

    /// Records the previous state onto the WAM undo trail when backtracking is
    /// active (`trail_depth > 0`) and updates `ty_vars[id.0]` in `O(1)` without
    /// cloning the target type.
    #[inline]
    pub(super) fn set_ty_var(&mut self, id: TyVarId, new_state: TyVarState) {
        let _ = self.set_ty_var_raw(id, new_state);
    }

    /// Like [`Unifier::set_ty_var`], returning a fail-closed complexity error
    /// immediately if escape-sink propagation exceeds `MAX_UNIFY_STEPS`.
    #[inline]
    pub(super) fn set_ty_var_checked(
        &mut self,
        id: TyVarId,
        new_state: TyVarState,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.set_ty_var_raw(id, new_state) {
            Ok(())
        } else {
            Err(Self::escape_sink_limit_err(span))
        }
    }

    #[inline]
    fn set_ty_var_raw(&mut self, id: TyVarId, new_state: TyVarState) -> bool {
        self.note_effect_mutated_ty_var(id);
        let should_propagate = !self.effects.escape_sink_ty_vars.is_empty()
            && self.effects.escape_sink_ty_vars.contains_key(&id)
            && matches!(
                new_state,
                TyVarState::Link(_) | TyVarState::Unbound { record: Some(_), .. }
            );
        if self.arena.trail_depth > 0 {
            let old = core::mem::replace(&mut self.arena.ty_vars[id.0], new_state);
            self.arena.ty_trail.push((id.0, old));
        } else {
            self.arena.ty_vars[id.0] = new_state;
        }
        if should_propagate {
            self.propagate_escape_sink_ty_var_raw(id)
        } else {
            true
        }
    }

    /// Records the previous state onto the WAM undo trail when backtracking is
    /// active (`trail_depth > 0`) and updates `row_vars[id.0]` in `O(1)`,
    /// propagating row-variable escape-sink marks and logging payloads in O(1)
    /// without cloning.
    #[inline]
    pub(super) fn set_row_var(&mut self, id: RowVarId, new_state: RowVarState) {
        let _ = self.set_row_var_raw(id, new_state);
    }

    /// Like [`Unifier::set_row_var`], returning a fail-closed complexity error
    /// immediately if escape-sink propagation exceeds `MAX_UNIFY_STEPS`.
    #[inline]
    pub(super) fn set_row_var_checked(
        &mut self,
        id: RowVarId,
        new_state: RowVarState,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.set_row_var_raw(id, new_state) {
            Ok(())
        } else {
            Err(Self::escape_sink_limit_err(span))
        }
    }

    #[inline]
    fn set_row_var_raw(&mut self, id: RowVarId, new_state: RowVarState) -> bool {
        self.note_effect_mutated_row_var(id);
        let should_propagate = !self.effects.escape_sink_row_vars.is_empty()
            && self.effects.escape_sink_row_vars.contains_key(&id)
            && matches!(
                new_state,
                RowVarState::LinkEffect(_)
                    | RowVarState::LinkField(_)
                    | RowVarState::UnboundField {
                        homogeneous: Some(_),
                        ..
                    }
            );
        if self.arena.trail_depth > 0 {
            let old = core::mem::replace(&mut self.arena.row_vars[id.0], new_state);
            self.arena.row_trail.push((id.0, old));
        } else {
            self.arena.row_vars[id.0] = new_state;
        }
        if should_propagate {
            self.propagate_escape_sink_row_var_raw(id)
        } else {
            true
        }
    }

    /// Lowers an unbound type variable's level to at most `max_level` while
    /// recording the mutation onto the WAM undo trail if active, and recursively
    /// clamping any variables inside an attached [`RecordConstraint`].
    #[inline]
    pub(super) fn lower_ty_var_level(
        &mut self,
        id: TyVarId,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let (should_lower, has_record, rc_len) = match &self.arena.ty_vars[id.0] {
            TyVarState::Unbound { level, record, .. } => (
                *level > max_level,
                record.is_some(),
                record.as_ref().map_or(0, |rc| rc.fields.len()),
            ),
            TyVarState::Link(_) => (false, false, 0),
        };
        if !should_lower {
            return Ok(());
        }
        if self.arena.trail_depth == 0 {
            if let TyVarState::Unbound { level, .. } = &mut self.arena.ty_vars[id.0] {
                *level = max_level;
            }
        } else {
            if rc_len > 0 {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(rc_len);
                if self.limits.unify_steps > MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit (record constraint too large)",
                        span,
                    ));
                }
            }
            let (kind, record) = match self.arena.ty_vars[id.0].clone() {
                TyVarState::Unbound { kind, record, .. } => (kind, record),
                TyVarState::Link(_) => return Ok(()),
            };
            self.set_ty_var(
                id,
                TyVarState::Unbound {
                    level: max_level,
                    kind,
                    record,
                },
            );
        }
        if has_record {
            self.clamp_record_constraint_at(id, max_level, span)?;
        }
        Ok(())
    }

    /// Lowers an unbound row variable's level to at most `max_level` while
    /// recording the mutation onto the WAM undo trail if active.
    #[inline]
    pub(super) fn lower_row_var_level(&mut self, id: RowVarId, max_level: usize) {
        if self.arena.trail_depth == 0 {
            match &mut self.arena.row_vars[id.0] {
                RowVarState::UnboundEffect { level } | RowVarState::UnboundField { level, .. }
                    if *level > max_level =>
                {
                    *level = max_level;
                }
                _ => {}
            }
            return;
        }
        match &self.arena.row_vars[id.0] {
            RowVarState::UnboundEffect { level } if *level > max_level => {
                self.set_row_var(id, RowVarState::UnboundEffect { level: max_level });
            }
            RowVarState::UnboundField {
                level,
                homogeneous,
                lacks,
            } if *level > max_level => {
                let hom = homogeneous.clone();
                let lacks = lacks.clone();
                self.set_row_var(
                    id,
                    RowVarState::UnboundField {
                        level: max_level,
                        homogeneous: hom,
                        lacks,
                    },
                );
            }
            _ => {}
        }
    }

    pub(super) fn push_ann_scope(&mut self, scope: HashMap<SharedSymbol, Ty>) {
        self.scopes.ann_var_scopes.push(scope);
        self.scopes.ann_eff_scopes.push(HashMap::new());
        if self.arena.trail_depth > 0 {
            self.scopes
                .ann_scope_trail
                .push(AnnScopeUndoEntry::PushFrame);
        }
    }

    pub(super) fn pop_ann_scope(&mut self) {
        let vars = self.scopes.ann_var_scopes.pop();
        let effs = self.scopes.ann_eff_scopes.pop();
        if self.arena.trail_depth > 0 {
            if let (Some(vars), Some(effs)) = (vars, effs) {
                self.scopes
                    .ann_scope_trail
                    .push(AnnScopeUndoEntry::PopFrame { vars, effs });
            }
        }
    }

    /// Inserts `sym -> ty` into the active inline annotation type-variable
    /// scope while recording a WAM undo entry if a speculative trail is active.
    pub(super) fn insert_ann_var(&mut self, sym: SharedSymbol, ty: Ty) {
        if let Some(depth) = self.scopes.ann_var_scopes.len().checked_sub(1) {
            let prev = self.scopes.ann_var_scopes[depth].insert(sym, ty);
            if self.arena.trail_depth > 0 {
                self.scopes
                    .ann_scope_trail
                    .push(AnnScopeUndoEntry::SetVar { depth, sym, prev });
            }
        }
    }

    /// Inserts `sym -> rv` into the active inline annotation effect-row scope
    /// while recording a WAM undo entry if a speculative trail is active.
    pub(super) fn insert_ann_eff(&mut self, sym: SharedSymbol, rv: RowVarId) {
        if let Some(depth) = self.scopes.ann_eff_scopes.len().checked_sub(1) {
            let prev = self.scopes.ann_eff_scopes[depth].insert(sym, rv);
            if self.arena.trail_depth > 0 {
                self.scopes
                    .ann_scope_trail
                    .push(AnnScopeUndoEntry::SetEff { depth, sym, prev });
            }
        }
    }

    pub(super) fn begin_trail(&mut self) -> TrailMark {
        self.arena.trail_depth += 1;
        let env_trail_len = self.scopes.env.mark();
        let modules_trail_len = self.scopes.modules.mark();
        let mut_contracts_trail_len = self.scopes.mut_sym_contracts.mark();
        let pending_forward_mut_trail_len = self.scopes.pending_forward_mut_decls.mark();
        let uninit_forward_syms_trail_len = self.scopes.uninitialized_forward_syms.mark();
        let contract_sym_to_qname_trail_len = self.scopes.contract_sym_to_qname.mark();
        let dead_mod_syms_trail_len = self.scopes.dead_mod_syms.mark();
        let effect_handles_trail_len = self.effects.effect_tag_handles.mark();
        let escape_sink_vars_trail_len = self.effects.escape_sink_ty_vars.mark();
        let escape_sink_row_vars_trail_len = self.effects.escape_sink_row_vars.mark();
        let solved_tuple_indices_trail_len = self.traits.solved_tuple_indices.mark();
        let (side_expr_trail_len, side_field_trail_len) =
            if let Some(ref mut st) = self.trackers.side_table {
                (st.expr_types.mark(), st.field_resolutions.mark())
            } else {
                (0, 0)
            };
        TrailMark {
            ty_trail_len: self.arena.ty_trail.len(),
            row_trail_len: self.arena.row_trail.len(),
            ty_vars_len: self.arena.ty_vars.len(),
            row_vars_len: self.arena.row_vars.len(),
            decimal_lit_vars_len: self.trackers.decimal_lit_vars.len(),
            field_access_sites_len: self.trackers.field_access_sites.len(),
            inter_arm_bound_syms_stack_len: self.trackers.inter_arm_bound_syms_stack.len(),
            inter_arm_bound_syms_top_len: self
                .trackers
                .inter_arm_bound_syms_stack
                .last()
                .map_or(0, Vec::len),
            wanted_stack_len: self.traits.wanted_stack.len(),
            wanted_top_len: self.traits.wanted_stack.last().map_or(0, Vec::len),
            smartmatch_stack_len: self.traits.smartmatch_stack.len(),
            smartmatch_top_len: self.traits.smartmatch_stack.last().map_or(0, Vec::len),
            tuple_index_stack_len: self.traits.tuple_index_stack.len(),
            tuple_index_top_len: self.traits.tuple_index_stack.last().map_or(0, Vec::len),
            solved_tuple_indices_trail_len,
            smartmatch_sites_trail_len: self.traits.smartmatch_sites_trail.len(),
            eq_sites_trail_len: self.traits.eq_sites_trail.len(),
            record_default_sites_trail_len: self.traits.record_default_sites_trail.len(),
            given_dicts_len: self.traits.given_dicts.len(),
            effect_scope_stack_len: self.effects.effect_scope_stack.len(),
            effect_scope_top_len: self
                .effects
                .effect_scope_stack
                .last()
                .map_or(0, |f| f.tags.len()),
            effect_mut_ty_len: self.effects.mutated_ty_vars.len(),
            effect_mut_row_len: self.effects.mutated_row_vars.len(),
            effect_payload_log_len: self.effects.escape_payloads.len(),
            closed_eff_cands_len: self
                .effects
                .closed_eff_candidates
                .as_ref()
                .map_or(0, |(_, v)| v.len()),
            decl_undo_len: self.scopes.decl_undo_stack.len(),
            decl_scope_depth: self.scopes.decl_scope_depth,
            decl_scope_id: self.scopes.decl_scope_id,
            in_root_block: self.effects.in_root_block,
            active_decl_scopes_len: self.scopes.active_decl_scopes.len(),
            active_trait_shadow_log_len: self.scopes.active_trait_shadow_log.len(),
            active_any_trait_shadows_len: self.scopes.active_any_trait_shadows.len(),
            ann_scope_trail_len: self.scopes.ann_scope_trail.len(),
            impls_len: self.traits.impl_defs.len(),
            env_trail_len,
            modules_trail_len,
            mut_contracts_trail_len,
            pending_forward_mut_trail_len,
            uninit_forward_syms_trail_len,
            contract_sym_to_qname_trail_len,
            dead_mod_syms_trail_len,
            effect_handles_trail_len,
            escape_sink_vars_trail_len,
            escape_sink_row_vars_trail_len,
            live_mut_syms_len: self.scopes.live_mut_syms.len(),
            live_mod_syms_len: self.scopes.live_mod_syms.len(),
            side_expr_trail_len,
            side_field_trail_len,
            level: self.arena.level,
        }
    }

    pub(super) fn commit_trail(&mut self, mark: TrailMark) {
        self.scopes.env.commit(mark.env_trail_len);
        self.scopes.modules.commit(mark.modules_trail_len);
        self.scopes.mut_sym_contracts.commit(mark.mut_contracts_trail_len);
        self.scopes
            .pending_forward_mut_decls
            .commit(mark.pending_forward_mut_trail_len);
        self.scopes
            .uninitialized_forward_syms
            .commit(mark.uninit_forward_syms_trail_len);
        self.scopes
            .contract_sym_to_qname
            .commit(mark.contract_sym_to_qname_trail_len);
        self.scopes.dead_mod_syms.commit(mark.dead_mod_syms_trail_len);
        self.effects.effect_tag_handles.commit(mark.effect_handles_trail_len);
        self.effects
            .escape_sink_ty_vars
            .commit(mark.escape_sink_vars_trail_len);
        self.effects
            .escape_sink_row_vars
            .commit(mark.escape_sink_row_vars_trail_len);
        self.traits
            .solved_tuple_indices
            .commit(mark.solved_tuple_indices_trail_len);
        if let Some(ref mut st) = self.trackers.side_table {
            st.expr_types.commit(mark.side_expr_trail_len);
            st.field_resolutions.commit(mark.side_field_trail_len);
        }
        self.arena.trail_depth -= 1;
        if self.arena.trail_depth == 0 {
            self.arena.ty_trail.clear();
            self.arena.row_trail.clear();
            self.traits.smartmatch_sites_trail.clear();
            self.traits.eq_sites_trail.clear();
            self.traits.record_default_sites_trail.clear();
            if !self.traits.solved_tuple_indices.is_empty() {
                for frame in &mut self.traits.tuple_index_stack {
                    frame.retain(|ti| !self.traits.solved_tuple_indices.contains_key(&ti.id));
                }
                self.traits.solved_tuple_indices.clear();
            }
            self.scopes.ann_scope_trail.clear();
            self.maybe_clear_effect_mut_logs();
            if self.scopes.decl_scope_depth == 0
                && self.scopes.module_decl_base_stack.is_empty()
                && self.scopes.active_decl_scopes.is_empty()
            {
                self.scopes.decl_undo_stack.clear();
            } else {
                self.scopes
                    .decl_undo_stack
                    .retain(|rec| rec.owner_scope_depth.is_some() || rec.owner_mod_depth.is_some());
            }
        }
    }

    pub(super) fn rollback_trail(&mut self, mark: TrailMark) {
        self.scopes.env.rollback(mark.env_trail_len);
        self.scopes.modules.rollback(mark.modules_trail_len);
        self.scopes.mut_sym_contracts.rollback(mark.mut_contracts_trail_len);
        self.scopes
            .pending_forward_mut_decls
            .rollback(mark.pending_forward_mut_trail_len);
        self.scopes
            .uninitialized_forward_syms
            .rollback(mark.uninit_forward_syms_trail_len);
        self.scopes
            .contract_sym_to_qname
            .rollback(mark.contract_sym_to_qname_trail_len);
        self.scopes
            .dead_mod_syms
            .rollback(mark.dead_mod_syms_trail_len);
        self.effects.effect_tag_handles.rollback(mark.effect_handles_trail_len);
        self.effects
            .escape_sink_ty_vars
            .rollback(mark.escape_sink_vars_trail_len);
        self.effects
            .escape_sink_row_vars
            .rollback(mark.escape_sink_row_vars_trail_len);
        self.traits
            .solved_tuple_indices
            .rollback(mark.solved_tuple_indices_trail_len);
        if let Some(ref mut st) = self.trackers.side_table {
            st.expr_types.rollback(mark.side_expr_trail_len);
            st.field_resolutions.rollback(mark.side_field_trail_len);
        }
        while self.scopes.ann_scope_trail.len() > mark.ann_scope_trail_len {
            match self.scopes.ann_scope_trail.pop().unwrap() {
                AnnScopeUndoEntry::PushFrame => {
                    self.scopes.ann_var_scopes.pop();
                    self.scopes.ann_eff_scopes.pop();
                }
                AnnScopeUndoEntry::PopFrame { vars, effs } => {
                    self.scopes.ann_var_scopes.push(vars);
                    self.scopes.ann_eff_scopes.push(effs);
                }
                AnnScopeUndoEntry::SetVar { depth, sym, prev } => {
                    if let Some(frame) = self.scopes.ann_var_scopes.get_mut(depth) {
                        match prev {
                            Some(old) => {
                                frame.insert(sym, old);
                            }
                            None => {
                                frame.remove(&sym);
                            }
                        }
                    }
                }
                AnnScopeUndoEntry::SetEff { depth, sym, prev } => {
                    if let Some(frame) = self.scopes.ann_eff_scopes.get_mut(depth) {
                        match prev {
                            Some(old) => {
                                frame.insert(sym, old);
                            }
                            None => {
                                frame.remove(&sym);
                            }
                        }
                    }
                }
            }
        }
        while self.arena.ty_trail.len() > mark.ty_trail_len {
            let (idx, prev) = self.arena.ty_trail.pop().unwrap();
            if idx < mark.ty_vars_len {
                self.arena.ty_vars[idx] = prev;
            }
        }
        while self.arena.row_trail.len() > mark.row_trail_len {
            let (idx, prev) = self.arena.row_trail.pop().unwrap();
            if idx < mark.row_vars_len {
                self.arena.row_vars[idx] = prev;
            }
        }
        self.arena.ty_vars.truncate(mark.ty_vars_len);
        self.arena.row_vars.truncate(mark.row_vars_len);
        if !self.effects.skolem_row_levels.is_empty() {
            self.effects
                .skolem_row_levels
                .retain(|rv, _| rv.0 < mark.row_vars_len);
        }
        if !self.effects.dynamic_record_rows.is_empty() {
            self.effects
                .dynamic_record_rows
                .retain(|rv| rv.0 < mark.row_vars_len);
        }
        self.scopes.live_mut_syms.truncate(mark.live_mut_syms_len);
        self.scopes.live_mod_syms.truncate(mark.live_mod_syms_len);
        self.trackers.decimal_lit_vars.truncate(mark.decimal_lit_vars_len);
        self.trackers.field_access_sites.truncate(mark.field_access_sites_len);
        self.trackers
            .inter_arm_bound_syms_stack
            .truncate(mark.inter_arm_bound_syms_stack_len);
        if let Some(top) = self.trackers.inter_arm_bound_syms_stack.last_mut() {
            top.truncate(mark.inter_arm_bound_syms_top_len);
        }
        self.traits.wanted_stack.truncate(mark.wanted_stack_len);
        if let Some(top) = self.traits.wanted_stack.last_mut() {
            top.truncate(mark.wanted_top_len);
        }
        self.traits.smartmatch_stack.truncate(mark.smartmatch_stack_len);
        if let Some(top) = self.traits.smartmatch_stack.last_mut() {
            top.truncate(mark.smartmatch_top_len);
        }
        self.traits
            .tuple_index_stack
            .truncate(mark.tuple_index_stack_len);
        if let Some(top) = self.traits.tuple_index_stack.last_mut() {
            top.truncate(mark.tuple_index_top_len);
        }
        self.traits.given_dicts.truncate(mark.given_dicts_len);
        self.effects
            .effect_scope_stack
            .truncate(mark.effect_scope_stack_len);
        if let Some(top) = self.effects.effect_scope_stack.last_mut() {
            top.tags.truncate(mark.effect_scope_top_len);
        }
        self.effects
            .mutated_ty_vars
            .truncate(mark.effect_mut_ty_len);
        self.effects
            .mutated_row_vars
            .truncate(mark.effect_mut_row_len);
        self.effects
            .escape_payloads
            .truncate(mark.effect_payload_log_len);
        while self.traits.smartmatch_sites_trail.len() > mark.smartmatch_sites_trail_len {
            let (key, prev) = self.traits.smartmatch_sites_trail.pop().unwrap();
            match prev {
                Some(old) => {
                    self.traits.trait_plan.smartmatch_sites.insert(key, old);
                }
                None => {
                    self.traits.trait_plan.smartmatch_sites.remove(&key);
                }
            }
        }
        while self.traits.eq_sites_trail.len() > mark.eq_sites_trail_len {
            let (key, prev) = self.traits.eq_sites_trail.pop().unwrap();
            match prev {
                Some(old) => {
                    self.traits.trait_plan.eq_sites.insert(key, old);
                }
                None => {
                    self.traits.trait_plan.eq_sites.remove(&key);
                }
            }
        }
        while self.traits.record_default_sites_trail.len() > mark.record_default_sites_trail_len {
            let (key, prev) = self.traits.record_default_sites_trail.pop().unwrap();
            match prev {
                Some(old) => {
                    self.traits.trait_plan.record_default_sites.insert(key, old);
                }
                None => {
                    self.traits.trait_plan.record_default_sites.remove(&key);
                }
            }
        }
        if let Some((_, ref mut cands)) = self.effects.closed_eff_candidates {
            cands.truncate(mark.closed_eff_cands_len);
        }
        self.truncate_impl_defs(mark.impls_len);
        self.replay_decl_undo_to(mark.decl_undo_len);
        while self.scopes.active_trait_shadow_log.len() > mark.active_trait_shadow_log_len {
            self.pop_active_trait_shadow_entry();
        }
        self.scopes
            .active_any_trait_shadows
            .truncate(mark.active_any_trait_shadows_len);
        self.truncate_active_decl_scopes(mark.active_decl_scopes_len);
        self.scopes.decl_scope_depth = mark.decl_scope_depth;
        self.scopes.decl_scope_id = mark.decl_scope_id;
        self.effects.in_root_block = mark.in_root_block;
        self.arena.level = mark.level;
        self.arena.trail_depth -= 1;
        if self.arena.trail_depth == 0 {
            self.arena.ty_trail.clear();
            self.arena.row_trail.clear();
            self.traits.smartmatch_sites_trail.clear();
            self.traits.eq_sites_trail.clear();
            self.traits.record_default_sites_trail.clear();
            self.scopes.ann_scope_trail.clear();
            self.maybe_clear_effect_mut_logs();
            if self.scopes.decl_scope_depth == 0
                && self.scopes.module_decl_base_stack.is_empty()
                && self.scopes.active_decl_scopes.is_empty()
            {
                self.scopes.decl_undo_stack.clear();
            } else {
                self.scopes
                    .decl_undo_stack
                    .retain(|rec| rec.owner_scope_depth.is_some() || rec.owner_mod_depth.is_some());
            }
        }
    }

    /// Defaults any unbound `VarKind::Fractional` variable strictly above
    /// `min_level_exclusive` to exact `Ty::Rat` so polymorphic decimal literals
    /// (`0.1`, `19.99`) resolve deterministically to exact `Rat` unless
    /// constrained to `Float` by their enclosing context.
    fn default_fractional_vars_above(&mut self, min_level_exclusive: usize) {
        let len = self.arena.ty_vars.len();
        for idx in 0..len {
            if let TyVarState::Unbound {
                level,
                kind: VarKind::Fractional,
                record: None,
            } = self.arena.ty_vars[idx]
            {
                if level > min_level_exclusive {
                    self.set_ty_var(TyVarId(idx), TyVarState::Link(Ty::Rat));
                }
            }
        }
    }

    fn collect_decimal_float_spans(&self) -> HashSet<crate::common::SpanKey> {
        let mut out = HashSet::new();
        for &(span_key, var) in &self.trackers.decimal_lit_vars {
            if matches!(self.prune_ty(&Ty::Var(var)), Ty::Float) {
                out.insert(span_key);
            }
        }
        out
    }

    /// Resolves statically closed/nominal record field accesses to exact
    /// alphabetical `RecordData::Small` slot indices (`<= SMALL_RECORD_LIMIT`),
    /// failing closed (omitting the span) on open rows, unions, intersections,
    /// large records, or conflicting duplicate span keys.
    fn collect_field_slots(&self) -> HashMap<crate::common::SpanKey, u16> {
        let mut out: HashMap<crate::common::SpanKey, u16> = HashMap::new();
        let mut conflicts: HashSet<crate::common::SpanKey> = HashSet::new();
        for (span_key, rec_ty, field_name) in &self.trackers.field_access_sites {
            if conflicts.contains(span_key) {
                continue;
            }
            match self.resolve_closed_record_field_slot(rec_ty, field_name) {
                Some(slot) => {
                    if let Some(&prev) = out.get(span_key) {
                        if prev != slot {
                            out.remove(span_key);
                            conflicts.insert(*span_key);
                        }
                    } else {
                        out.insert(*span_key, slot);
                    }
                }
                None => {
                    out.remove(span_key);
                    conflicts.insert(*span_key);
                }
            }
        }
        out
    }

    fn resolve_closed_record_field_slot(&self, rec_ty: &Ty, field_name: &str) -> Option<u16> {
        use crate::common::SMALL_RECORD_LIMIT;
        match self.prune_ty(rec_ty) {
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                if tail.is_some() || fields.len() > SMALL_RECORD_LIMIT {
                    return None;
                }
                let pos = fields.keys().position(|k| k == field_name)?;
                u16::try_from(pos).ok()
            }
            Ty::Named(name, _) => {
                let TypeDef::Record(rdef) = self.lookup_canonical_type_def(&name)? else {
                    return None;
                };
                if rdef.fields.len() > SMALL_RECORD_LIMIT {
                    return None;
                }
                let mut names: Vec<&str> = rdef.fields.iter().map(|(k, _)| k.as_str()).collect();
                names.sort_unstable();
                names.dedup();
                if names.len() > SMALL_RECORD_LIMIT {
                    return None;
                }
                let pos = names.iter().position(|&k| k == field_name)?;
                u16::try_from(pos).ok()
            }
            _ => None,
        }
    }

    fn generalize_checked(
        &mut self,
        ty: &Ty,
        span: &crate::common::Span,
    ) -> Result<Scheme, Syntax> {
        self.default_fractional_vars_above(self.arena.level);
        let mut collect_budget = MAX_RESOLVE_NODES;
        let mut ty_vars = Vec::new();
        let mut row_vars = Vec::new();
        self.collect_unbound_vars(
            ty,
            self.arena.level,
            &mut ty_vars,
            &mut row_vars,
            &mut collect_budget,
        );
        if collect_budget == 0 {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit (inferred type too large)",
                span,
            ));
        }
        let mut resolve_budget = MAX_RESOLVE_NODES;
        let resolved_ty = self.resolve_ty_bounded(ty, &mut resolve_budget);
        if resolve_budget == 0 {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit (inferred type too large)",
                span,
            ));
        }
        let mut homogeneous_rows = Vec::new();
        let mut lacks_rows = Vec::new();
        for &rv in &row_vars {
            if let RowVarState::UnboundField {
                homogeneous,
                lacks,
                ..
            } = &self.arena.row_vars[rv.0]
            {
                if let Some(elem_ty) = homogeneous {
                    homogeneous_rows
                        .push((rv, self.resolve_ty_bounded(elem_ty, &mut resolve_budget)));
                    if resolve_budget == 0 {
                        return Err(Syntax::error(
                            "Type inference exceeded complexity limit (inferred type too large)",
                            span,
                        ));
                    }
                }
                if !lacks.is_empty() {
                    let mut lacks_cost = 1usize;
                    for name in lacks {
                        lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                        if lacks_cost > resolve_budget {
                            break;
                        }
                    }
                    if lacks_cost > resolve_budget {
                        return Err(Syntax::error(
                            "Type inference exceeded complexity limit (inferred type too large)",
                            span,
                        ));
                    }
                    resolve_budget -= lacks_cost;
                    lacks_rows.push((rv, lacks.clone()));
                }
            }
        }
        let mut record_constraints = Vec::new();
        for &(id, _) in &ty_vars {
            if let TyVarState::Unbound {
                record: Some(rc), ..
            } = &self.arena.ty_vars[id.0]
            {
                let resolved_rc = self.resolve_record_constraint_bounded(rc, &mut resolve_budget);
                if resolve_budget == 0 {
                    return Err(Syntax::error(
                        "Type inference exceeded complexity limit (inferred type too large)",
                        span,
                    ));
                }
                record_constraints.push((id, resolved_rc));
            }
        }
        let (escape_sink_ty_vars, escape_sink_row_vars) =
            self.project_escape_sink_vars(&[], &[], &ty_vars, &row_vars, None, None);
        let dynamic_record_rows = self
            .collect_dynamic_record_rows_bounded(
                &resolved_ty,
                &homogeneous_rows,
                &record_constraints,
                &[],
                &mut resolve_budget,
            )
            .map_err(|()| {
                Syntax::error(
                    "Type inference exceeded complexity limit (inferred type too large)",
                    span,
                )
            })?;
        Ok(Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds: Vec::new(),
            escape_sink_ty_vars,
            escape_sink_row_vars,
            dynamic_record_rows,
            ty: resolved_ty,
        })
    }

    /// Lowers every unbound variable in `ty` to at most `max_level` (used for
    /// monomorphic `mut` bindings and ML Value Restriction). Fails closed on
    /// complexity or nesting-depth overflow so expansive cells can never
    /// escape clamping and generalize unsoundly.
    fn clamp_levels(
        &mut self,
        ty: &Ty,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let mut visited_ty = HashSet::new();
        let mut visited_row = HashSet::new();
        let mut budget = MAX_RESOLVE_NODES;
        self.clamp_levels_inner(
            ty,
            max_level,
            &mut visited_ty,
            &mut visited_row,
            &mut budget,
            span,
        )
    }

    /// Clamps every unquantified (free) type/row variable in `scheme` down to
    /// `max_level`, leaving variables explicitly quantified in `scheme.ty_vars`
    /// and `scheme.row_vars` untouched.
    pub(super) fn clamp_scheme_free_levels(
        &mut self,
        scheme: &Scheme,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let mut visited_ty: HashSet<TyVarId> = scheme.ty_vars.iter().map(|(id, _)| *id).collect();
        let mut visited_row: HashSet<RowVarId> = scheme.row_vars.iter().copied().collect();
        let mut budget = MAX_RESOLVE_NODES;
        self.clamp_levels_inner(
            &scheme.ty,
            max_level,
            &mut visited_ty,
            &mut visited_row,
            &mut budget,
            span,
        )?;
        for (_, hom) in &scheme.homogeneous_rows {
            self.clamp_levels_inner(
                hom,
                max_level,
                &mut visited_ty,
                &mut visited_row,
                &mut budget,
                span,
            )?;
        }
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                self.clamp_levels_inner(
                    fty,
                    max_level,
                    &mut visited_ty,
                    &mut visited_row,
                    &mut budget,
                    span,
                )?;
            }
            if let Some(ref hom) = rc.homogeneous {
                self.clamp_levels_inner(
                    hom,
                    max_level,
                    &mut visited_ty,
                    &mut visited_row,
                    &mut budget,
                    span,
                )?;
            }
        }
        for tb in &scheme.trait_bounds {
            for &vid in &tb.ty_vars {
                if !visited_ty.contains(&vid) {
                    self.clamp_levels_inner(
                        &Ty::Var(vid),
                        max_level,
                        &mut visited_ty,
                        &mut visited_row,
                        &mut budget,
                        span,
                    )?;
                }
            }
            if let Some(rv) = tb.eff_var {
                if !visited_row.contains(&rv) {
                    let eff_row = EffectRow::Var(rv);
                    let mut vars_to_lower: Vec<TyVarId> = Vec::new();
                    let mut rows_to_lower: Vec<RowVarId> = Vec::new();
                    let mut steps = self.limits.unify_steps;
                    let phase1_res = {
                        let mut worklist: Vec<ClampItem<'_>> =
                            vec![ClampItem::EffectRow(&eff_row)];
                        Self::clamp_phase1_collect(
                            &self.arena,
                            &mut worklist,
                            max_level,
                            &mut visited_ty,
                            &mut visited_row,
                            &mut budget,
                            &mut steps,
                            &mut vars_to_lower,
                            &mut rows_to_lower,
                            span,
                        )
                    };
                    self.limits.unify_steps = steps;
                    phase1_res?;
                    self.apply_clamped_levels(vars_to_lower, rows_to_lower, max_level, span)?;
                }
            }
        }
        Ok(())
    }

    /// Follows `EffectRow::Extend` and `RowVarState::LinkEffect` chains with zero
    /// heap allocation, metering every traversal step against `MAX_UNIFY_STEPS`
    /// and returning the unbound tail `RowVarId` (if any).
    fn effect_row_unbound_tail_metered(
        &mut self,
        er: &EffectRow,
        span: &crate::common::Span,
    ) -> Result<Option<RowVarId>, Syntax> {
        let mut cur = er;
        let mut steps = self.limits.unify_steps;
        loop {
            steps = steps.saturating_add(1);
            if steps > MAX_UNIFY_STEPS {
                self.limits.unify_steps = steps;
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (inferred type too large)",
                    span,
                ));
            }
            match cur {
                EffectRow::Empty => {
                    self.limits.unify_steps = steps;
                    return Ok(None);
                }
                EffectRow::Extend { tail, .. } => cur = tail,
                EffectRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                    Some(RowVarState::LinkEffect(next)) => cur = next,
                    Some(RowVarState::UnboundEffect { .. }) | None => {
                        self.limits.unify_steps = steps;
                        return Ok(Some(*rv));
                    }
                    _ => {
                        self.limits.unify_steps = steps;
                        return Ok(None);
                    }
                },
            }
        }
    }

    /// Lowers the unbound tail row variable of `er` (if any) to at most
    /// `max_level` without allocating a `BTreeSet` of effect tags, metering every
    /// traversal step against `MAX_UNIFY_STEPS`.
    fn clamp_effect_row_levels(
        &mut self,
        er: &EffectRow,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        if let Some(rv) = self.effect_row_unbound_tail_metered(er, span)? {
            if rv.0 < self.arena.row_vars.len() {
                self.lower_row_var_level(rv, max_level);
            }
        }
        Ok(())
    }

    /// Clamps every unquantified (free) type/row variable across every exported
    /// scheme in `exports` and its transitive nested submodules down to
    /// `max_level`, deduplicating shared `ModuleExportsData` graphs by
    /// `data_ptr()` and pre-charging `unify_steps` before traversing each node.
    fn clamp_module_exports_free_levels(
        &mut self,
        exports: &ModuleExports,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let mut visited: HashSet<usize> = HashSet::new();
        let mut stack: Vec<&ModuleExports> = vec![exports];
        while let Some(cur) = stack.pop() {
            if !visited.insert(cur.data_ptr()) {
                continue;
            }
            let cost = 1usize
                .saturating_add(cur.schemes.len())
                .saturating_add(cur.nested.len());
            cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                cost,
                "Type inference exceeded unification complexity limit while clamping module exports",
                span,
            )?;
            for sch in cur.schemes.values() {
                self.clamp_scheme_free_levels(sch, max_level, span)?;
            }
            for sub in cur.nested.values() {
                if !visited.contains(&sub.data_ptr()) {
                    stack.push(sub.as_ref());
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn clamp_phase1_collect<'a>(
        arena: &'a InferArena,
        worklist: &mut Vec<ClampItem<'a>>,
        max_level: usize,
        visited_ty: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        budget: &mut usize,
        steps: &mut usize,
        vars_to_lower: &mut Vec<TyVarId>,
        rows_to_lower: &mut Vec<RowVarId>,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        // Borrow-only iterative walk over `&InferArena`: zero `Ty`,
        // `FieldRow`, or `EffectRow` cloning, strict `worklist.len() <= *budget`
        // cap before every push, and cumulative `unify_steps` metering.
        while let Some(item) = worklist.pop() {
            if *budget == 0 {
                return Err(Syntax::error(
                    "Type inference exceeded complexity limit (inferred type too large)",
                    span,
                ));
            }
            *budget -= 1;
            *steps = steps.saturating_add(1);
            if *steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (inferred type too large)",
                    span,
                ));
            }
            match item {
                ClampItem::Ty(cur_ty) => match cur_ty {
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
                    | Ty::Skolem(_, _) => {}
                    Ty::Var(start_id) => {
                        let mut cur_id = *start_id;
                        let mut first = true;
                        loop {
                            if !visited_ty.insert(cur_id) {
                                break;
                            }
                            if !first {
                                if *budget == 0 {
                                    return Err(Syntax::error(
                                        "Type inference exceeded complexity limit (inferred type too large)",
                                        span,
                                    ));
                                }
                                *budget -= 1;
                                *steps = steps.saturating_add(1);
                                if *steps > MAX_UNIFY_STEPS {
                                    return Err(Syntax::error(
                                        "Type inference exceeded unification complexity limit (inferred type too large)",
                                        span,
                                    ));
                                }
                            }
                            first = false;
                            match arena.ty_vars.get(cur_id.0) {
                                Some(TyVarState::Link(Ty::Var(next_id))) => {
                                    cur_id = *next_id;
                                }
                                Some(TyVarState::Link(target)) => {
                                    if worklist.len().saturating_add(1) > *budget {
                                        *budget = 0;
                                        return Err(Syntax::error(
                                            "Type inference exceeded complexity limit (inferred type too large)",
                                            span,
                                        ));
                                    }
                                    worklist.push(ClampItem::Ty(target));
                                    break;
                                }
                                Some(TyVarState::Unbound { level, record, .. }) => {
                                    if *level > max_level {
                                        vars_to_lower.push(cur_id);
                                    }
                                    if let Some(rc) = record {
                                        let add_len = rc
                                            .fields
                                            .len()
                                            .saturating_add(usize::from(rc.homogeneous.is_some()));
                                        if worklist.len().saturating_add(add_len) > *budget {
                                            *budget = 0;
                                            return Err(Syntax::error(
                                                "Type inference exceeded complexity limit (inferred type too large)",
                                                span,
                                            ));
                                        }
                                        if steps.saturating_add(add_len) > MAX_UNIFY_STEPS {
                                            *steps = MAX_UNIFY_STEPS.saturating_add(1);
                                            return Err(Syntax::error(
                                                "Type inference exceeded unification complexity limit (record constraint too large)",
                                                span,
                                            ));
                                        }
                                        for fty in rc.fields.values() {
                                            worklist.push(ClampItem::Ty(fty));
                                        }
                                        if let Some(ref hom) = rc.homogeneous {
                                            worklist.push(ClampItem::Ty(hom));
                                        }
                                    }
                                    break;
                                }
                                None => break,
                            }
                        }
                    }
                    Ty::Tuple(elems)
                    | Ty::Named(_, elems)
                    | Ty::Union(elems)
                    | Ty::Intersection(elems) => {
                        let add_len = elems.len();
                        if worklist.len().saturating_add(add_len) > *budget {
                            *budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        if steps.saturating_add(add_len) > MAX_UNIFY_STEPS {
                            *steps = MAX_UNIFY_STEPS.saturating_add(1);
                            return Err(Syntax::error(
                                "Type inference exceeded unification complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        for elem in elems {
                            worklist.push(ClampItem::Ty(elem));
                        }
                    }
                    Ty::List(elem) | Ty::Set(elem) | Ty::Neg(elem) => {
                        if worklist.len().saturating_add(1) > *budget {
                            *budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        worklist.push(ClampItem::Ty(elem));
                    }
                    Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => {
                        if worklist.len().saturating_add(2) > *budget {
                            *budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        worklist.push(ClampItem::Ty(k));
                        worklist.push(ClampItem::Ty(v));
                    }
                    Ty::Function { arg, ret, effect } => {
                        let has_eff = !matches!(effect, EffectRow::Empty);
                        let add_len = 2 + usize::from(has_eff);
                        if worklist.len().saturating_add(add_len) > *budget {
                            *budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        worklist.push(ClampItem::Ty(arg));
                        worklist.push(ClampItem::Ty(ret));
                        if has_eff {
                            worklist.push(ClampItem::EffectRow(effect));
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) if !matches!(row, FieldRow::Empty) => {
                        if worklist.len().saturating_add(1) > *budget {
                            *budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit (inferred type too large)",
                                span,
                            ));
                        }
                        worklist.push(ClampItem::FieldRow(row));
                    }
                    _ => {}
                },
                ClampItem::FieldRow(start_row) => {
                    let mut cur_row = start_row;
                    let mut first = true;
                    loop {
                        if !first {
                            if *budget == 0 {
                                return Err(Syntax::error(
                                    "Type inference exceeded complexity limit (inferred type too large)",
                                    span,
                                ));
                            }
                            *budget -= 1;
                            *steps = steps.saturating_add(1);
                            if *steps > MAX_UNIFY_STEPS {
                                return Err(Syntax::error(
                                    "Type inference exceeded unification complexity limit (inferred type too large)",
                                    span,
                                ));
                            }
                        }
                        first = false;
                        match cur_row {
                            FieldRow::Empty => break,
                            FieldRow::Extend { ty: fty, tail, .. } => {
                                if worklist.len().saturating_add(1) > *budget {
                                    *budget = 0;
                                    return Err(Syntax::error(
                                        "Type inference exceeded complexity limit (inferred type too large)",
                                        span,
                                    ));
                                }
                                worklist.push(ClampItem::Ty(fty));
                                if matches!(tail.as_ref(), FieldRow::Empty) {
                                    break;
                                }
                                cur_row = tail;
                            }
                            FieldRow::Var(rv) => {
                                if !visited_row.insert(*rv) {
                                    break;
                                }
                                match arena.row_vars.get(rv.0) {
                                    Some(RowVarState::LinkField(next)) => {
                                        if matches!(next, FieldRow::Empty) {
                                            break;
                                        }
                                        cur_row = next;
                                    }
                                    Some(RowVarState::UnboundField {
                                        level,
                                        homogeneous,
                                        ..
                                    }) => {
                                        if *level > max_level {
                                            rows_to_lower.push(*rv);
                                        }
                                        if let Some(ref hom) = homogeneous {
                                            if worklist.len().saturating_add(1) > *budget {
                                                *budget = 0;
                                                return Err(Syntax::error(
                                                    "Type inference exceeded complexity limit (inferred type too large)",
                                                    span,
                                                ));
                                            }
                                            worklist.push(ClampItem::Ty(hom));
                                        }
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
                }
                ClampItem::EffectRow(start_row) => {
                    let mut cur_row = start_row;
                    let mut first = true;
                    loop {
                        if !first {
                            if *budget == 0 {
                                return Err(Syntax::error(
                                    "Type inference exceeded complexity limit (inferred type too large)",
                                    span,
                                ));
                            }
                            *budget -= 1;
                            *steps = steps.saturating_add(1);
                            if *steps > MAX_UNIFY_STEPS {
                                return Err(Syntax::error(
                                    "Type inference exceeded unification complexity limit (inferred type too large)",
                                    span,
                                ));
                            }
                        }
                        first = false;
                        match cur_row {
                            EffectRow::Empty => break,
                            EffectRow::Extend { tail, .. } => {
                                if matches!(tail.as_ref(), EffectRow::Empty) {
                                    break;
                                }
                                cur_row = tail;
                            }
                            EffectRow::Var(rv) => {
                                if !visited_row.insert(*rv) {
                                    break;
                                }
                                match arena.row_vars.get(rv.0) {
                                    Some(RowVarState::LinkEffect(next)) => {
                                        if matches!(next, EffectRow::Empty) {
                                            break;
                                        }
                                        cur_row = next;
                                    }
                                    Some(RowVarState::UnboundEffect { level }) => {
                                        if *level > max_level {
                                            rows_to_lower.push(*rv);
                                        }
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn apply_clamped_levels(
        &mut self,
        vars_to_lower: Vec<TyVarId>,
        rows_to_lower: Vec<RowVarId>,
        max_level: usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        for var_id in vars_to_lower {
            if self.arena.trail_depth == 0 {
                if let Some(TyVarState::Unbound { level, .. }) =
                    self.arena.ty_vars.get_mut(var_id.0)
                {
                    if *level > max_level {
                        *level = max_level;
                    }
                }
            } else {
                let rc_len = match self.arena.ty_vars.get(var_id.0) {
                    Some(TyVarState::Unbound { level, record, .. }) if *level > max_level => {
                        record.as_ref().map_or(0, |rc| {
                            rc.fields
                                .len()
                                .saturating_add(usize::from(rc.homogeneous.is_some()))
                        })
                    }
                    _ => continue,
                };
                if rc_len > 0 {
                    self.limits.unify_steps = self.limits.unify_steps.saturating_add(rc_len);
                    if self.limits.unify_steps > MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit (record constraint too large)",
                            span,
                        ));
                    }
                }
                if let TyVarState::Unbound { kind, record, .. } =
                    self.arena.ty_vars[var_id.0].clone()
                {
                    self.set_ty_var(
                        var_id,
                        TyVarState::Unbound {
                            level: max_level,
                            kind,
                            record,
                        },
                    );
                }
            }
        }
        for rv in rows_to_lower {
            self.lower_row_var_level(rv, max_level);
        }
        Ok(())
    }

    fn clamp_levels_inner(
        &mut self,
        ty: &Ty,
        max_level: usize,
        visited_ty: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        budget: &mut usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        let mut vars_to_lower: Vec<TyVarId> = Vec::new();
        let mut rows_to_lower: Vec<RowVarId> = Vec::new();
        let mut steps = self.limits.unify_steps;
        let phase1_res = {
            let mut worklist: Vec<ClampItem<'_>> = vec![ClampItem::Ty(ty)];
            Self::clamp_phase1_collect(
                &self.arena,
                &mut worklist,
                max_level,
                visited_ty,
                visited_row,
                budget,
                &mut steps,
                &mut vars_to_lower,
                &mut rows_to_lower,
                span,
            )
        };
        self.limits.unify_steps = steps;
        phase1_res?;
        self.apply_clamped_levels(vars_to_lower, rows_to_lower, max_level, span)
    }

    pub(super) fn instantiate_record_constraints(
        &mut self,
        scheme: &Scheme,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
        span: &crate::common::Span,
    ) -> Result<(), Syntax> {
        for (id, rc) in &scheme.record_constraints {
            if let Some(&Ty::Var(fresh_id)) = ty_subst.get(id) {
                let mut fields = BTreeMap::new();
                for (k, fty) in &rc.fields {
                    Self::debit_budget(budget, Self::ty_str_cost(k)).map_err(|()| {
                        Syntax::error(
                            "Type inference exceeded complexity limit (instantiated type too large)",
                            span,
                        )
                    })?;
                    let inst_fty = self
                        .apply_subst(fty, ty_subst, row_subst, budget)
                        .map_err(|()| {
                            Syntax::error(
                                "Type inference exceeded complexity limit (instantiated type too large)",
                                span,
                            )
                        })?;
                    fields.insert(k.clone(), inst_fty);
                }
                let homogeneous = match &rc.homogeneous {
                    Some(h) => Some(
                        self.apply_subst(h, ty_subst, row_subst, budget)
                            .map_err(|()| {
                                Syntax::error(
                                    "Type inference exceeded complexity limit (instantiated type too large)",
                                    span,
                                )
                            })?,
                    ),
                    None => None,
                };
                if let TyVarState::Unbound { level, kind, .. } = self.arena.ty_vars[fresh_id.0] {
                    self.set_ty_var_checked(
                        fresh_id,
                        TyVarState::Unbound {
                            level,
                            kind,
                            record: Some(Box::new(RecordConstraint {
                                fields,
                                homogeneous,
                            })),
                        },
                        span,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Instantiates `scheme` under the cumulative string-weighted
    /// `instantiate_node_budget`, returning `(instantiated_ty, ty_subst, row_subst)`.
    pub(super) fn instantiate_core(
        &mut self,
        scheme: &Scheme,
        span: &crate::common::Span,
    ) -> Result<InstantiatedScheme, Syntax> {
        if scheme.ty_vars.is_empty() && scheme.row_vars.is_empty() {
            let remaining = self.limits.instantiate_node_budget;
            let cost = Self::ty_instantiate_cost_capped(&scheme.ty, remaining.saturating_add(1));
            if cost > remaining {
                self.limits.instantiate_node_budget = 0;
                return Err(Syntax::error(
                    "Type inference exceeded complexity limit (instantiated type too large)",
                    span,
                ));
            }
            self.limits.instantiate_node_budget = remaining - cost;
            return Ok((scheme.ty.clone(), HashMap::new(), HashMap::new()));
        }
        let var_alloc_cost = scheme.ty_vars.len().saturating_add(scheme.row_vars.len());
        if var_alloc_cost > self.limits.instantiate_node_budget {
            self.limits.instantiate_node_budget = 0;
            return Err(Syntax::error(
                "Type inference exceeded complexity limit (instantiated type too large)",
                span,
            ));
        }
        self.limits.instantiate_node_budget -= var_alloc_cost;
        let sink_ty_set: HashSet<TyVarId> = if scheme.escape_sink_ty_vars.is_empty() {
            HashSet::new()
        } else {
            scheme.escape_sink_ty_vars.iter().copied().collect()
        };
        let sink_row_set: HashSet<RowVarId> = if scheme.escape_sink_row_vars.is_empty() {
            HashSet::new()
        } else {
            scheme.escape_sink_row_vars.iter().copied().collect()
        };
        let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &scheme.ty_vars {
            let fresh = self.fresh_ty_var(kind);
            let is_sink = (!sink_ty_set.is_empty() && sink_ty_set.contains(&id))
                || (!self.effects.escape_sink_ty_vars.is_empty()
                    && self.effects.escape_sink_ty_vars.contains_key(&id));
            if is_sink {
                if let Ty::Var(fresh_id) = fresh {
                    self.effects.escape_sink_ty_vars.insert(fresh_id, ());
                }
                self.note_effect_escape_payload(&fresh);
            }
            ty_subst.insert(id, fresh);
        }
        let mut row_subst: HashMap<RowVarId, RowVarId> = HashMap::new();
        for &rv in &scheme.row_vars {
            let is_field = matches!(
                self.arena.row_vars[rv.0],
                RowVarState::UnboundField { .. }
                    | RowVarState::LinkField(_)
                    | RowVarState::SkolemField { .. }
            );
            let fresh = if is_field {
                self.fresh_field_row_var()
            } else {
                self.fresh_effect_row_var()
            };
            let is_sink = (!sink_row_set.is_empty() && sink_row_set.contains(&rv))
                || (!self.effects.escape_sink_row_vars.is_empty()
                    && self.effects.escape_sink_row_vars.contains_key(&rv));
            if is_sink {
                self.effects.escape_sink_row_vars.insert(fresh, ());
                if is_field {
                    self.note_effect_escape_field_row(FieldRow::Var(fresh));
                } else {
                    self.note_effect_escape_effect_row(EffectRow::Var(fresh));
                }
            }
            row_subst.insert(rv, fresh);
        }
        let start_budget = MAX_RESOLVE_NODES.min(self.limits.instantiate_node_budget);
        let mut budget = start_budget;
        let inst_res: Result<Ty, Syntax> = (|| {
            for (rv, elem_ty) in &scheme.homogeneous_rows {
                if let Some(&fresh_rv) = row_subst.get(rv) {
                    let inst_elem = self
                        .apply_subst(elem_ty, &ty_subst, &row_subst, &mut budget)
                        .map_err(|()| {
                            Syntax::error(
                                "Type inference exceeded complexity limit (instantiated type too large)",
                                span,
                            )
                        })?;
                    if let RowVarState::UnboundField { level, lacks, .. } =
                        self.arena.row_vars[fresh_rv.0].clone()
                    {
                        self.set_row_var_checked(
                            fresh_rv,
                            RowVarState::UnboundField {
                                level,
                                homogeneous: Some(inst_elem),
                                lacks,
                            },
                            span,
                        )?;
                    }
                }
            }
            for (rv, lacks) in &scheme.lacks_rows {
                if let Some(&fresh_rv) = row_subst.get(rv) {
                    let mut lacks_cost = 1usize;
                    for name in lacks {
                        lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                        if lacks_cost > budget {
                            break;
                        }
                    }
                    Self::debit_budget(&mut budget, lacks_cost).map_err(|()| {
                        Syntax::error(
                            "Type inference exceeded complexity limit (instantiated type too large)",
                            span,
                        )
                    })?;
                    if let RowVarState::UnboundField {
                        level,
                        homogeneous,
                        lacks: mut existing,
                    } = self.arena.row_vars[fresh_rv.0].clone()
                    {
                        existing.extend(lacks.iter().cloned());
                        self.set_row_var(
                            fresh_rv,
                            RowVarState::UnboundField {
                                level,
                                homogeneous,
                                lacks: existing,
                            },
                        );
                    }
                }
            }
            self.instantiate_record_constraints(scheme, &ty_subst, &row_subst, &mut budget, span)?;
            self.apply_subst(&scheme.ty, &ty_subst, &row_subst, &mut budget)
                .map_err(|()| {
                    Syntax::error(
                        "Type inference exceeded complexity limit (instantiated type too large)",
                        span,
                    )
                })
        })();
        self.limits.instantiate_node_budget = self
            .limits
            .instantiate_node_budget
            .saturating_sub(start_budget.saturating_sub(budget));
        let out = inst_res?;
        Ok((out, ty_subst, row_subst))
    }

    fn instantiate(
        &mut self,
        scheme: &Scheme,
        span: &crate::common::Span,
    ) -> Result<Ty, Syntax> {
        self.instantiate_core(scheme, span).map(|(ty, _, _)| ty)
    }

    fn apply_subst(
        &self,
        ty: &Ty,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
    ) -> Result<Ty, ()> {
        self.apply_subst_inner(ty, ty_subst, row_subst, budget, 0)
    }

    fn apply_subst_inner(
        &self,
        ty: &Ty,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
        depth: usize,
    ) -> Result<Ty, ()> {
        if *budget == 0 || depth > MAX_TY_WALK_DEPTH {
            *budget = 0;
            return Err(());
        }
        *budget -= 1;
        Ok(match self.prune_ty_ref(ty) {
            Ty::Unit => Ty::Unit,
            Ty::Int => Ty::Int,
            Ty::Float => Ty::Float,
            Ty::Rat => Ty::Rat,
            Ty::Bool => Ty::Bool,
            Ty::String => Ty::String,
            Ty::Keyword => Ty::Keyword,
            Ty::Bytes => Ty::Bytes,
            Ty::FloatArray => Ty::FloatArray,
            Ty::Regex => Ty::Regex,
            Ty::Var(id) => ty_subst.get(id).cloned().unwrap_or(Ty::Var(*id)),
            Ty::Tuple(elems) => {
                if elems.len() > *budget {
                    *budget = 0;
                    return Err(());
                }
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.apply_subst_inner(e, ty_subst, row_subst, budget, depth + 1)?);
                }
                Ty::Tuple(out)
            }
            Ty::List(elem) => Ty::List(Box::new(self.apply_subst_inner(
                elem,
                ty_subst,
                row_subst,
                budget,
                depth + 1,
            )?)),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.apply_subst_inner(k, ty_subst, row_subst, budget, depth + 1)?),
                Box::new(self.apply_subst_inner(v, ty_subst, row_subst, budget, depth + 1)?),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(self.apply_subst_inner(
                elem,
                ty_subst,
                row_subst,
                budget,
                depth + 1,
            )?)),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.apply_subst_inner(arg, ty_subst, row_subst, budget, depth + 1)?),
                ret: Box::new(self.apply_subst_inner(ret, ty_subst, row_subst, budget, depth + 1)?),
                effect: self.apply_subst_effect_row(effect, row_subst, budget)?,
            },
            Ty::Record(row) => Ty::Record(self.apply_subst_field_row_inner(
                row,
                ty_subst,
                row_subst,
                budget,
                depth + 1,
            )?),
            Ty::Variant(row) => Ty::Variant(self.apply_subst_field_row_inner(
                row,
                ty_subst,
                row_subst,
                budget,
                depth + 1,
            )?),
            Ty::Named(name, args) => {
                Self::debit_budget(budget, Self::ty_str_cost(name))?;
                if args.len() > *budget {
                    *budget = 0;
                    return Err(());
                }
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(self.apply_subst_inner(a, ty_subst, row_subst, budget, depth + 1)?);
                }
                Ty::Named(name.clone(), out)
            }
            Ty::EffectHandle { tag, arg, ret } => {
                Self::debit_budget(budget, Self::ty_str_cost(&tag.name))?;
                Ty::EffectHandle {
                    tag: tag.clone(),
                    arg: Box::new(
                        self.apply_subst_inner(arg, ty_subst, row_subst, budget, depth + 1)?,
                    ),
                    ret: Box::new(
                        self.apply_subst_inner(ret, ty_subst, row_subst, budget, depth + 1)?,
                    ),
                }
            }
            Ty::Skolem(id, name) => {
                Self::debit_budget(budget, Self::ty_str_cost(name))?;
                Ty::Skolem(*id, name.clone())
            }
            Ty::Never => Ty::Never,
            Ty::Singleton(s) => {
                match s {
                    crate::common::SingletonTy::String(lit)
                    | crate::common::SingletonTy::Keyword(lit) => {
                        Self::debit_budget(budget, Self::ty_str_cost(lit))?;
                    }
                    crate::common::SingletonTy::Bool(_) | crate::common::SingletonTy::Int(_) => {}
                }
                Ty::Singleton(s.clone())
            }
            Ty::Neg(inner) => {
                let res = Ty::neg(self.apply_subst_inner(
                    inner,
                    ty_subst,
                    row_subst,
                    budget,
                    depth + 1,
                )?);
                let cost = Self::ty_instantiate_cost_capped(&res, (*budget).saturating_add(1));
                Self::debit_budget(budget, cost)?;
                res
            }
            Ty::Union(members) => {
                if members.len() > *budget {
                    *budget = 0;
                    return Err(());
                }
                let mut out = Vec::with_capacity(members.len());
                for m in members {
                    out.push(self.apply_subst_inner(m, ty_subst, row_subst, budget, depth + 1)?);
                }
                let res = Ty::union(out);
                let cost = Self::ty_instantiate_cost_capped(&res, (*budget).saturating_add(1));
                Self::debit_budget(budget, cost)?;
                res
            }
            Ty::Intersection(members) => {
                if members.len() > *budget {
                    *budget = 0;
                    return Err(());
                }
                let mut out = Vec::with_capacity(members.len());
                for m in members {
                    out.push(self.apply_subst_inner(m, ty_subst, row_subst, budget, depth + 1)?);
                }
                let res = Ty::intersection(out);
                let cost = Self::ty_instantiate_cost_capped(&res, (*budget).saturating_add(1));
                Self::debit_budget(budget, cost)?;
                res
            }
            other => other.clone(),
        })
    }

    fn apply_subst_field_row_inner(
        &self,
        row: &FieldRow,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
        depth: usize,
    ) -> Result<FieldRow, ()> {
        let mut mapped_fields: BTreeMap<String, Ty> = BTreeMap::new();
        let mut mapped_tail: Option<RowVarId> = None;
        let mut cur = row;
        loop {
            match cur {
                FieldRow::Empty => break,
                FieldRow::Var(id) => {
                    Self::debit_budget(budget, 1)?;
                    match self.arena.row_vars.get(id.0) {
                        Some(RowVarState::LinkField(next)) => cur = next,
                        Some(RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. })
                        | None => {
                            mapped_tail = Some(row_subst.get(id).copied().unwrap_or(*id));
                            break;
                        }
                        _ => unreachable!("FieldRow variable linked to non-field row"),
                    }
                }
                FieldRow::Extend {
                    label,
                    ty: v,
                    tail: next,
                } => {
                    if mapped_fields.contains_key(label) {
                        Self::debit_budget(budget, 1)?;
                        cur = next;
                        continue;
                    }
                    Self::debit_budget(budget, Self::ty_str_cost(label))?;
                    let mapped_v =
                        self.apply_subst_inner(v, ty_subst, row_subst, budget, depth)?;
                    mapped_fields.insert(label.clone(), mapped_v);
                    cur = next;
                }
            }
        }
        Ok(FieldRow::from_fields(mapped_fields, mapped_tail))
    }

    fn apply_subst_effect_row(
        &self,
        row: &EffectRow,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
    ) -> Result<EffectRow, ()> {
        let mut tags: BTreeSet<EffectTag> = BTreeSet::new();
        let mut mapped_tail: Option<RowVarId> = None;
        let mut cur = row;
        loop {
            match cur {
                EffectRow::Empty => break,
                EffectRow::Var(id) => {
                    Self::debit_budget(budget, 1)?;
                    match self.arena.row_vars.get(id.0) {
                        Some(RowVarState::LinkEffect(next)) => cur = next,
                        Some(RowVarState::UnboundEffect { .. }) | None => {
                            mapped_tail = Some(row_subst.get(id).copied().unwrap_or(*id));
                            break;
                        }
                        _ => unreachable!("EffectRow variable linked to non-effect row"),
                    }
                }
                EffectRow::Extend { tag, tail: next } => {
                    Self::debit_budget(budget, Self::ty_str_cost(&tag.name))?;
                    tags.insert(tag.clone());
                    cur = next;
                }
            }
        }
        EffectTag::normalize_set(&mut tags);
        Ok(EffectRow::from_tags(tags, mapped_tail))
    }
}

pub(super) type InstantiatedScheme = (Ty, HashMap<TyVarId, Ty>, HashMap<RowVarId, RowVarId>);

#[cfg(test)]
mod r14_l2_tests {
    use super::*;

    #[test]
    fn r14_l2_clamp_scheme_free_levels_clamps_unquantified_homogeneous_row_vars() {
        let mut u = Unifier::new(&HoistMeta::default());
        u.arena.level = 3;
        let quant_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let free_hom_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let rv = u.fresh_field_row_var();
        let scheme = Scheme {
            ty_vars: vec![(quant_var, VarKind::Any)],
            row_vars: vec![rv],
            homogeneous_rows: vec![(rv, Ty::List(Box::new(Ty::Var(free_hom_var))))],
            lacks_rows: Vec::new(),
            record_constraints: Vec::new(),
            trait_bounds: Vec::new(),
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
            dynamic_record_rows: Vec::new(),
            ty: Ty::Function {
                arg: Box::new(Ty::Var(quant_var)),
                ret: Box::new(Ty::Record(FieldRow::Var(rv))),
                effect: EffectRow::Empty,
            },
        };
        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);
        u.clamp_scheme_free_levels(&scheme, 1, &span)
            .expect("clamp_scheme_free_levels must succeed");
        match &u.arena.ty_vars[free_hom_var.0] {
            TyVarState::Unbound { level, .. } => assert_eq!(
                *level, 1,
                "unquantified Ty::Var in scheme.homogeneous_rows must be clamped to max_level"
            ),
            other => panic!("expected Unbound for free_hom_var, got {other:?}"),
        }
        match &u.arena.ty_vars[quant_var.0] {
            TyVarState::Unbound { level, .. } => assert_eq!(
                *level, 3,
                "explicitly quantified Ty::Var in scheme.ty_vars must remain untouched"
            ),
            other => panic!("expected Unbound for quant_var, got {other:?}"),
        }
    }

    #[test]
    fn r15_l1_clamp_scheme_free_levels_clamps_linked_trait_bound_eff_var() {
        let mut u = Unifier::new(&HoistMeta::default());
        u.arena.level = 3;
        let quant_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let linked_rv = u.fresh_effect_row_var();
        let tail_rv = u.fresh_effect_row_var();
        let tag = u.fresh_effect_tag("EffTail");
        u.set_row_var(
            linked_rv,
            RowVarState::LinkEffect(EffectRow::Extend {
                tag,
                tail: Box::new(EffectRow::Var(tail_rv)),
            }),
        );
        let scheme = Scheme {
            ty_vars: vec![(quant_var, VarKind::Any)],
            row_vars: Vec::new(),
            homogeneous_rows: Vec::new(),
            lacks_rows: Vec::new(),
            record_constraints: Vec::new(),
            trait_bounds: vec![crate::common::TraitBound {
                trait_name: "Run".to_string(),
                ty_vars: vec![quant_var],
                eff_var: Some(linked_rv),
                eq_sig_filter: crate::common::EqSigFilter::Any,
            }],
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
            dynamic_record_rows: Vec::new(),
            ty: Ty::Var(quant_var),
        };
        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);
        u.clamp_scheme_free_levels(&scheme, 1, &span)
            .expect("clamp_scheme_free_levels on linked tb.eff_var must succeed");
        match &u.arena.row_vars[tail_rv.0] {
            RowVarState::UnboundEffect { level } => assert_eq!(
                *level, 1,
                "unbound tail behind RowVarState::LinkEffect in tb.eff_var must be clamped to max_level"
            ),
            other => panic!("expected UnboundEffect for tail_rv, got {other:?}"),
        }
    }

    #[test]
    fn r8_b_l1_clamp_effect_row_levels_metered_zero_alloc() {
        let mut u = Unifier::new(&HoistMeta::default());
        u.arena.level = 3;
        let hop1 = u.fresh_effect_row_var();
        let tail_rv = u.fresh_effect_row_var();
        let tag_a = u.fresh_effect_tag("EffA");
        let tag_b = u.fresh_effect_tag("EffB");
        u.set_row_var(
            hop1,
            RowVarState::LinkEffect(EffectRow::Extend {
                tag: tag_b,
                tail: Box::new(EffectRow::Var(tail_rv)),
            }),
        );
        let row = EffectRow::Extend {
            tag: tag_a,
            tail: Box::new(EffectRow::Var(hop1)),
        };
        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);
        let steps_before = u.limits.unify_steps;
        u.clamp_effect_row_levels(&row, 1, &span)
            .expect("R8-B-L1: clamp_effect_row_levels must succeed on linked chain");
        assert!(
            u.limits.unify_steps > steps_before,
            "R8-B-L1: clamp_effect_row_levels must charge unify_steps"
        );
        match &u.arena.row_vars[tail_rv.0] {
            RowVarState::UnboundEffect { level } => assert_eq!(
                *level, 1,
                "R8-B-L1: tail row var must be clamped down to max_level"
            ),
            other => panic!("expected UnboundEffect for tail_rv, got {other:?}"),
        }

        // Budget exhaustion must fail closed without lowering tail_rv2.
        let tail_rv2 = u.fresh_effect_row_var();
        let row2 = EffectRow::Var(tail_rv2);
        u.limits.unify_steps = MAX_UNIFY_STEPS;
        let err = u
            .clamp_effect_row_levels(&row2, 0, &span)
            .expect_err("R8-B-L1: exhausted unify_steps must fail closed");
        assert!(
            err.to_string().contains("complexity limit"),
            "R8-B-L1: expected complexity limit error, got: {err}"
        );
        match &u.arena.row_vars[tail_rv2.0] {
            RowVarState::UnboundEffect { level } => assert_eq!(
                *level, 3,
                "R8-B-L1: tail_rv2 must remain untouched when step budget fails closed"
            ),
            other => panic!("expected UnboundEffect for tail_rv2, got {other:?}"),
        }
    }

    #[test]
    fn r9_c1_export_import_trait_bounds_fail_closed() {
        let mut u = Unifier::new(&HoistMeta::default());
        u.arena.level = 1;
        let quant_v = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let free_v = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let linked_v = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        u.set_ty_var(linked_v, TyVarState::Link(Ty::Int));
        let quant_ev = u.fresh_effect_row_var();
        let free_ev = u.fresh_effect_row_var();
        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);

        // 1. Export must fail closed when a TraitBound's type var resolved to a concrete type.
        let mut bad_linked = Scheme {
            ty_vars: vec![(quant_v, VarKind::Any)],
            row_vars: vec![quant_ev],
            homogeneous_rows: Vec::new(),
            lacks_rows: Vec::new(),
            record_constraints: Vec::new(),
            trait_bounds: vec![crate::common::TraitBound {
                trait_name: "Doer".to_string(),
                ty_vars: vec![linked_v],
                eff_var: Some(quant_ev),
                eq_sig_filter: crate::common::EqSigFilter::Any,
            }],
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
            dynamic_record_rows: Vec::new(),
            ty: Ty::Var(quant_v),
        };
        let mut budget = MAX_UNIFY_STEPS;
        let err1 = u
            .resolve_scheme_for_export(&bad_linked, &mut budget, &span)
            .expect_err("R9-C1: linked concrete bound var must fail closed on export");
        assert!(err1.to_string().contains("unresolved trait bound"));

        // 2. Export must fail closed when a TraitBound references an unquantified free type var.
        bad_linked.trait_bounds[0].ty_vars = vec![free_v];
        let mut budget2 = MAX_UNIFY_STEPS;
        let err2 = u
            .resolve_scheme_for_export(&bad_linked, &mut budget2, &span)
            .expect_err("R9-C1: unquantified bound ty_var must fail closed on export");
        assert!(err2.to_string().contains("unquantified trait bound"));

        // 3. Export must fail closed when a TraitBound references an unquantified effect row var.
        bad_linked.trait_bounds[0].ty_vars = vec![quant_v];
        bad_linked.trait_bounds[0].eff_var = Some(free_ev);
        let mut budget3 = MAX_UNIFY_STEPS;
        let err3 = u
            .resolve_scheme_for_export(&bad_linked, &mut budget3, &span)
            .expect_err("R9-C1: unquantified bound eff_var must fail closed on export");
        assert!(err3.to_string().contains("unquantified trait bound effect"));

        // 4. Import must fail closed on unquantified bound ty_var and eff_var without leaking level.
        let mut u_imp = Unifier::new(&HoistMeta::default());
        let level_before = u_imp.arena.level;
        let mut ctx = ModuleImportCtx::default();
        bad_linked.trait_bounds[0].ty_vars = vec![free_v];
        bad_linked.trait_bounds[0].eff_var = Some(quant_ev);
        let err4 = u_imp
            .import_scheme_with_ctx(&bad_linked, &mut ctx, &span)
            .expect_err("R9-C1: unquantified bound ty_var must fail closed on import");
        assert!(err4.to_string().contains("unquantified trait bound"));
        assert_eq!(u_imp.arena.level, level_before);

        bad_linked.trait_bounds[0].ty_vars = vec![quant_v];
        bad_linked.trait_bounds[0].eff_var = Some(free_ev);
        let err5 = u_imp
            .import_scheme_with_ctx(&bad_linked, &mut ctx, &span)
            .expect_err("R9-C1: unquantified bound eff_var must fail closed on import");
        assert!(err5.to_string().contains("unquantified trait bound effect"));
        assert_eq!(u_imp.arena.level, level_before);
    }

    #[test]
    fn r9_b_l1_instantiated_bound_effect_metered_fail_closed() {
        let mut u = Unifier::new(&HoistMeta::default());
        let ev = u.fresh_effect_row_var();
        let fresh_ev = u.fresh_effect_row_var();
        let mut row_subst = HashMap::new();
        row_subst.insert(ev, fresh_ev);
        let bound = crate::common::TraitBound {
            trait_name: "Doer".to_string(),
            ty_vars: Vec::new(),
            eff_var: Some(ev),
            eq_sig_filter: crate::common::EqSigFilter::Any,
        };
        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);

        let before = u.limits.unify_steps;
        let row = u
            .instantiated_bound_effect(&bound, &row_subst, &span)
            .expect("R9-B-L1: normal bound effect instantiation must succeed");
        assert_eq!(row, Some(EffectRow::Var(fresh_ev)));
        assert!(
            u.limits.unify_steps > before,
            "R9-B-L1: instantiated_bound_effect must charge unify_steps"
        );

        u.limits.unify_steps = MAX_UNIFY_STEPS;
        let err = u
            .instantiated_bound_effect(&bound, &row_subst, &span)
            .expect_err("R9-B-L1: exhausted unify_steps must fail closed");
        assert!(
            err.to_string().contains("complexity limit"),
            "R9-B-L1: expected complexity limit error, got: {err}"
        );
    }

    #[test]
    fn r8_b_c2_clamp_module_exports_free_levels_nested_and_budgeted() {
        let mut u = Unifier::new(&HoistMeta::default());
        u.arena.level = 3;
        let quant_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let free_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };
        let free_eff = u.fresh_effect_row_var();
        let nested_free_var = match u.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!(),
        };

        let mut sub_schemes = HashMap::new();
        sub_schemes.insert("g".to_string(), Scheme::mono(Ty::Var(nested_free_var)));
        let shared_sub = Arc::new(ModuleExports::from_schemes(sub_schemes));

        let mut root_schemes = HashMap::new();
        root_schemes.insert(
            "poly".to_string(),
            Scheme {
                ty_vars: vec![(quant_var, VarKind::Any)],
                row_vars: Vec::new(),
                homogeneous_rows: Vec::new(),
                lacks_rows: Vec::new(),
                record_constraints: Vec::new(),
                trait_bounds: Vec::new(),
                escape_sink_ty_vars: Vec::new(),
                escape_sink_row_vars: Vec::new(),
                dynamic_record_rows: Vec::new(),
                ty: Ty::Var(quant_var),
            },
        );
        root_schemes.insert(
            "mono".to_string(),
            Scheme::mono(Ty::Function {
                arg: Box::new(Ty::Var(free_var)),
                ret: Box::new(Ty::Int),
                effect: EffectRow::Var(free_eff),
            }),
        );
        let mut nested = HashMap::new();
        nested.insert("a".to_string(), Arc::clone(&shared_sub));
        nested.insert("b".to_string(), Arc::clone(&shared_sub));
        let root_exports = ModuleExports::new(
            ModuleExportsData {
                schemes: root_schemes,
                nested,
                ..ModuleExportsData::default()
            },
            ModuleOrigin::BuiltinOrEnv,
        );

        let src = crate::common::Source::source("");
        let span = crate::common::Span::point(&src, 0);
        u.clamp_module_exports_free_levels(&root_exports, 1, &span)
            .expect("R8-B-C2: clamp_module_exports_free_levels must succeed");

        // Quantified export stays at level 3 while free export and nested free export clamp to 1.
        match &u.arena.ty_vars[quant_var.0] {
            TyVarState::Unbound { level, .. } => assert_eq!(
                *level, 3,
                "R8-B-C2: quantified scheme var in exports must remain untouched"
            ),
            other => panic!("expected Unbound for quant_var, got {other:?}"),
        }
        match &u.arena.ty_vars[free_var.0] {
            TyVarState::Unbound { level, .. } => assert_eq!(
                *level, 1,
                "R8-B-C2: free type var in exports must be clamped to max_level"
            ),
            other => panic!("expected Unbound for free_var, got {other:?}"),
        }
        match &u.arena.row_vars[free_eff.0] {
            RowVarState::UnboundEffect { level } => assert_eq!(
                *level, 1,
                "R8-B-C2: free effect row var in exports must be clamped to max_level"
            ),
            other => panic!("expected UnboundEffect for free_eff, got {other:?}"),
        }
        match &u.arena.ty_vars[nested_free_var.0] {
            TyVarState::Unbound { level, .. } => assert_eq!(
                *level, 1,
                "R8-B-C2: free type var in nested module exports must be clamped to max_level"
            ),
            other => panic!("expected Unbound for nested_free_var, got {other:?}"),
        }

        // Budget exhaustion must fail closed.
        u.limits.unify_steps = MAX_UNIFY_STEPS;
        let err = u
            .clamp_module_exports_free_levels(&root_exports, 0, &span)
            .expect_err("R8-B-C2: exhausted unify_steps must fail closed");
        assert!(
            err.to_string().contains("complexity limit"),
            "R8-B-C2: expected complexity limit error, got: {err}"
        );
    }

    #[test]
    fn w12a_r2_opaque_std_map_path_module_and_mutable_annotated_guards() {
        use crate::{
            common::Source,
            prelude::{compile_with_prelude, typecheck_with_prelude},
            vm::fiber::Fiber,
        };

        // Positive: direct std.map, aliased std.map, named imports, std.json.get-in,
        // and std.ii.get-in continue to work cleanly.
        let ok_src = r#"
use std.map.{ select as sm-sel, get-in as sm-gi }
use std.map as sm

spec-a = Map-Select-Spec { required = [:a], defaults = {} }
spec-k = Map-Select-Spec { required = [:k], defaults = {} }
a = std.map.select spec-a { :a 1 }
b = std.map.get-in [:a] { :a 10 } |> map-option inc
c = sm.get-in [:a, :b] { :a { :b 20 } } |> map-option inc
d = sm.select spec-k { :k 2 }
e = sm-sel spec-k { :k 3 }
f = sm-gi [:x] { :x 30 } |> map-option inc
j = std.json.get-in ["a"] (Json-Obj { "a" (Json-Int 4) })
ii = std.ii.get-in [II-Str "a"] (II-Map { (II-Str "a") (II-Int 5) })
(b, c, f, j, ii, a, d, e)
"#;
        let closure = compile_with_prelude(Source::source(ok_src))
            .expect("valid std.map, std.json, and std.ii calls must typecheck");
        let val = Fiber::init(closure)
            .with_step_budget(500_000)
            .eval()
            .expect("valid std.map, std.json, and std.ii calls must evaluate");
        assert!(val.to_string().contains("Some 11"));
        assert!(val.to_string().contains("Some 21"));
        assert!(val.to_string().contains("Some 31"));

        // R2-A-H1: structural operations on `std.map` or re-exporting user modules
        // must all be rejected statically because they carry `__StdMapPathModule`.
        let h1_cases = [
            (
                "record-merge std.map override",
                "record Patch = { get-in :: Int }\nrecord-merge std.map (Patch { get-in = 42 })",
            ),
            (
                "record-merge override std.map",
                "record Patch = { get-in :: Int }\nrecord-merge (Patch { get-in = 42 }) std.map",
            ),
            (
                "record-merge (id std.map)",
                "record Patch = { get-in :: Int }\nid = x -> x\nrecord-merge (id std.map) (Patch { get-in = 42 })",
            ),
            (
                "record-merge user re-export module",
                "record Patch = { get-in :: Int }\nu = module do\n    @pub use std.map.{ get-in }\nend\nrecord-merge u (Patch { get-in = 42 })",
            ),
            (
                "record-to-map user re-export module",
                "u = module do\n    @pub use std.map.{ get-in }\nend\nrecord-to-map u",
            ),
            (
                "nominal record update spread on std.map",
                "record Tagged = { tag :: Int }\nTagged { ..std.map, tag = 1 }",
            ),
            (
                "field projection on (id std.map)",
                "id = x -> x\n(id std.map).get-in [:a] { :a 1 }",
            ),
            (
                "polymorphic field extraction on std.map",
                "extract = r -> r.get-in\nextract std.map",
            ),
            (
                "nominal record pattern match on std.map",
                "record Map-Like = { get-in :: Int }\nmatch std.map do\n    | Map-Like { get-in = g } -> g\n    | _ -> 0\nend",
            ),
            (
                "structural has-fields function applied to std.map",
                "extract :: (r has { get-in :: a }) => r -> a\nextract = r -> r.get-in\nextract std.map",
            ),
            (
                "record-merge (id std).map",
                "record Patch = { get-in :: Int }\nid = x -> x\nrecord-merge (id std).map (Patch { get-in = 42 })",
            ),
        ];
        for (label, src) in h1_cases {
            let err = typecheck_with_prelude(Source::source(src))
                .expect_err(&format!("R2-A-H1 case must fail statically: {}", label));
            let msg = err.to_string();
            assert!(
                !msg.contains("Anonymous record literals"),
                "R2-A-H1 case `{}` failed due to anonymous record syntax instead of opaque type: {}",
                label,
                msg
            );
        }

        // R2-A-H2: mutable or explicitly type-annotated bindings must never enter
        // `std_map_mod_syms`, `std_map_path_fns`, or live module tables.
        let h2_cases = [
            (
                "mutable user module alias reassigned to empty record",
                "record Empty = {}\nu = module do\n    @pub use std.map.{ get-in }\nend\nmut r = u\nr := Empty {}\nr.get-in [:a] { :a 1 }",
            ),
            (
                "mutable top-annotated std.map alias reassigned to spoofed record",
                "record Spoof = { get-in :: List[Keyword] -> Map[Keyword, Int] -> String }\nmut sm :: (Int | not Int) = std.map\nsm := Spoof { get-in = _ _ -> \"NOT AN OPTION\" }\nx :: Option[Int] = sm.get-in [:a] { :a 1 }\nx",
            ),
            (
                "mutable top-annotated user module alias reassigned to spoofed record",
                "record Spoof = { get-in :: List[Keyword] -> Map[Keyword, Int] -> String }\nu = module do\n    @pub use std.map.{ get-in }\nend\nmut r :: (Int | not Int) = u\nr := Spoof { get-in = _ _ -> \"NOT AN OPTION\" }\nx :: Option[Int] = r.get-in [:a] { :a 1 }\nx",
            ),
            (
                "mutable std.map alias without annotation",
                "mut sm = std.map\nsm.get-in [:a] { :a 1 }",
            ),
            (
                "immutable top-annotated std.map alias",
                "sm :: (Int | not Int) = std.map\nsm.get-in [:a] { :a 1 }",
            ),
        ];
        for (label, src) in h2_cases {
            let err = typecheck_with_prelude(Source::source(src))
                .expect_err(&format!("R2-A-H2 case must fail statically: {}", label));
            let msg = err.to_string();
            assert!(
                !msg.contains("Anonymous record literals"),
                "R2-A-H2 case `{}` failed due to anonymous record syntax instead of guard: {}",
                label,
                msg
            );
        }
    }

    #[test]
    fn w12a_r3_unforgeable_sentinel_and_truncated_opaque_subtree_propagation() {
        use crate::common::{is_reserved_builtin_type_name, NOMINAL_PROVENANCE_SEP};

        // R3-A-H1: sentinel names are provenance-qualified and rejected by reserved checks.
        assert!(STD_MAP_PATH_MODULE_TY_NAME.contains(NOMINAL_PROVENANCE_SEP));
        assert!(OPAQUE_SESSION_VALUE_TY_NAME.contains(NOMINAL_PROVENANCE_SEP));
        assert!(is_reserved_builtin_type_name("__StdMapPathModule"));
        assert!(is_reserved_builtin_type_name(STD_MAP_PATH_MODULE_TY_NAME));
        assert!(is_reserved_builtin_type_name("__OpaqueSessionValue"));
        assert!(is_reserved_builtin_type_name(OPAQUE_SESSION_VALUE_TY_NAME));
        assert!(is_reserved_builtin_type_name("Fake\x1f<builtin>"));
        assert!(is_reserved_builtin_type_name("__CustomInternal"));
        assert!(!is_reserved_builtin_type_name("NormalType"));

        // `lookup_canonical_type_def` always short-circuits internal sentinels to `None`.
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);
        u.scopes.canonical_type_defs.insert(
            STD_MAP_PATH_MODULE_TY_NAME.to_string(),
            TypeDef::Record(RecordDef {
                name: "__StdMapPathModule".to_string(),
                qualified_name: STD_MAP_PATH_MODULE_TY_NAME.to_string(),
                param_count: 0,
                fields: vec![("get-in".to_string(), PortableTypeExpr::Int)],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );
        assert!(
            u.lookup_canonical_type_def(STD_MAP_PATH_MODULE_TY_NAME)
                .is_none(),
            "lookup_canonical_type_def must never resolve STD_MAP_PATH_MODULE_TY_NAME"
        );
        assert!(
            u.lookup_canonical_type_def(OPAQUE_SESSION_VALUE_TY_NAME)
                .is_none(),
            "lookup_canonical_type_def must never resolve OPAQUE_SESSION_VALUE_TY_NAME"
        );

        // R3-A-L1 / R3-B-L2: truncated_opaque propagates into `has_std_map_path_in_subtree`.
        let truncated = SessionModuleSchemes {
            truncated_opaque: true,
            ..SessionModuleSchemes::default()
        };
        let mut import_ctx = ModuleImportCtx::default();
        let imported_src = crate::common::Source::source("");
        let imported_span = crate::common::Span::point(&imported_src, 0);
        let imported = u
            .import_session_module_schemes(&truncated, &mut import_ctx, &imported_span)
            .expect("truncated_opaque session module must import cleanly");
        assert!(
            imported.has_std_map_path_in_subtree,
            "truncated_opaque module must set has_std_map_path_in_subtree"
        );

        // R3-A-H3 / R3-B-H2: semantic `ty_may_contain_std_map_path_module` checks.
        assert!(u.ty_may_contain_std_map_path_module(&std_map_path_module_ty()));
        assert!(u.ty_may_contain_std_map_path_module(&Ty::neg(Ty::Int)));
        assert!(u.ty_may_contain_std_map_path_module(&Ty::union(vec![Ty::Int, Ty::neg(Ty::Int)])));
        assert!(u.ty_may_contain_std_map_path_module(&Ty::Var(TyVarId(999))));
        assert!(u.ty_may_contain_std_map_path_module(&Ty::Named(
            "MissingNominal\x1froot".to_string(),
            Vec::new(),
        )));
        assert!(!u.ty_may_contain_std_map_path_module(&Ty::Int));
        assert!(!u.ty_may_contain_std_map_path_module(&Ty::List(Box::new(Ty::String))));
    }

    #[test]
    fn w12a_r4_effects_atomic_closure_budget_and_closed_safe_hygiene() {
        use crate::common::{
            EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Source, Span, TyVarId,
        };
        use crate::compiler::interface::{PortableRecordDef, PortableTypeDef, PortableTypeExpr};

        let meta = HoistMeta::default();
        let src = Source::source("");
        let span = Span::point(&src, 0);

        // R4-A-H2: `ty_may_contain_std_map_path_module_inner` inspects generative
        // `Ty::EffectHandle` and `Ty::Function` effect rows and fails closed when
        // a generative tag is absent from `effect_tag_handles`.
        {
            let mut u = Unifier::new(&meta);
            let missing_tag = EffectTag::user(100, "Missing".to_string());
            let handle_missing = Ty::EffectHandle {
                tag: missing_tag.clone(),
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Int),
            };
            assert!(
                u.ty_may_contain_std_map_path_module_inner(&handle_missing, false),
                "missing generative EffectHandle must fail closed"
            );
            let fn_missing = Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Int),
                effect: EffectRow::Extend {
                    tag: missing_tag,
                    tail: Box::new(EffectRow::Empty),
                },
            };
            assert!(
                u.ty_may_contain_std_map_path_module_inner(&fn_missing, false),
                "Function carrying missing generative EffectTag must fail closed"
            );

            let leak_tag = EffectTag::user(101, "Leak".to_string());
            u.effects.effect_tag_handles.insert(
                leak_tag.clone(),
                (Ty::Unit, std_map_path_module_ty(), span.clone()),
            );
            let fn_leak = Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Unit),
                effect: EffectRow::Extend {
                    tag: leak_tag,
                    tail: Box::new(EffectRow::Empty),
                },
            };
            assert!(
                u.ty_may_contain_std_map_path_module_inner(&fn_leak, false),
                "Function carrying generative effect resuming __StdMapPathModule must report opaque"
            );

            let pure_eff_tag = EffectTag::user(102, "PureEff".to_string());
            u.effects
                .effect_tag_handles
                .insert(pure_eff_tag.clone(), (Ty::Unit, Ty::Int, span.clone()));
            let fn_pure_eff = Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Unit),
                effect: EffectRow::Extend {
                    tag: pure_eff_tag,
                    tail: Box::new(EffectRow::Empty),
                },
            };
            assert!(
                !u.ty_may_contain_std_map_path_module_inner(&fn_pure_eff, false),
                "registered generative effect with concrete Int arg/ret must not falsely claim std.map"
            );

            let open_rv = u.fresh_effect_row_var();
            let fn_open_eff = Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Unit),
                effect: EffectRow::Var(open_rv),
            };
            assert!(
                u.ty_may_contain_std_map_path_module_inner(&fn_open_eff, true),
                "unbound EffectRow::Var must report true when count_ty_vars is true"
            );
            assert!(
                !u.ty_may_contain_std_map_path_module_inner(&fn_open_eff, false),
                "unbound EffectRow::Var must report false when count_ty_vars is false"
            );
        }

        // R4-A-M1: atomic rejection when `MAX_SESSION_CANONICAL_TYPE_DEFS` would be
        // exceeded mid-closure (zero partial keys inserted).
        {
            let mut u = Unifier::new(&meta);
            let inner_qname = format!("Inner{}root.m0", crate::common::NOMINAL_PROVENANCE_SEP);
            let outer_qname = format!("Outer{}root.m0", crate::common::NOMINAL_PROVENANCE_SEP);
            let inner_def = TypeDef::Record(RecordDef {
                name: "Inner".to_string(),
                qualified_name: inner_qname.clone(),
                param_count: 0,
                fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            let outer_def = TypeDef::Record(RecordDef {
                name: "Outer".to_string(),
                qualified_name: outer_qname.clone(),
                param_count: 0,
                fields: vec![(
                    "inner".to_string(),
                    PortableTypeExpr::Named(inner_qname.clone(), Vec::new()),
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            u.scopes
                .canonical_type_defs
                .insert(inner_qname.clone(), inner_def);
            u.scopes
                .canonical_type_defs
                .insert(outer_qname.clone(), outer_def.clone());

            let mut out = SessionExtractedSchemes::default();
            for i in 0..(MAX_SESSION_CANONICAL_TYPE_DEFS - 1) {
                let q = format!("Fill{}{}root.m9", i, crate::common::NOMINAL_PROVENANCE_SEP);
                out.imported_canonical_type_defs.insert(
                    q.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name: format!("Fill{}", i),
                        qualified_name: q,
                        param_count: 0,
                        fields: Vec::new(),
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
            }
            let mut budget = MAX_UNIFY_STEPS;
            let no_contracts = HashSet::new();
            u.try_insert_session_imported_type(
                "Outer".to_string(),
                &outer_def,
                &no_contracts,
                &mut out,
                &mut budget,
            );
            assert_eq!(
                out.imported_canonical_type_defs.len(),
                MAX_SESSION_CANONICAL_TYPE_DEFS - 1,
                "mid-closure cap overflow must insert zero partial canonical defs"
            );
            assert!(!out.imported_canonical_type_defs.contains_key(&inner_qname));
            assert!(!out.imported_canonical_type_defs.contains_key(&outer_qname));
            assert!(!out.imported_type_defs.contains_key("Outer"));
            assert!(out.unpersisted_imported_type_names.contains("Outer"));
        }

        // R4-B-L1: `import_session_type_defs` pre-charges cost against a bounded
        // import budget and stops cleanly instead of converting unbounded defs.
        {
            let mut u = Unifier::new(&meta);
            u.limits.resolve_type_budget = 64;
            let mut canonical = BTreeMap::new();
            for i in 0..40 {
                let q = format!("Big{}{}root.m0", i, crate::common::NOMINAL_PROVENANCE_SEP);
                canonical.insert(
                    q.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name: format!("Big{}", i),
                        qualified_name: q,
                        param_count: 0,
                        fields: vec![
                            ("a".to_string(), PortableTypeExpr::Int),
                            ("b".to_string(), PortableTypeExpr::String),
                        ],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
            }
            let imported = u.import_session_type_defs(&BTreeMap::new(), &canonical, None);
            assert!(imported.is_empty());
            assert!(
                u.scopes.canonical_type_defs.len() < canonical.len(),
                "import_session_type_defs must stop once import budget is exhausted"
            );
        }

        // R4-B-L2: `scheme_is_session_closed_safe` checks constraint keys and
        // meters `EffectRow::Extend` and `FieldRow::Extend` traversal steps.
        {
            let u = Unifier::new(&meta);
            let free_rc = Scheme {
                ty_vars: Vec::new(),
                row_vars: Vec::new(),
                homogeneous_rows: Vec::new(),
                lacks_rows: Vec::new(),
                record_constraints: vec![(TyVarId(7), RecordConstraint::default())],
                trait_bounds: Vec::new(),
                escape_sink_ty_vars: Vec::new(),
                escape_sink_row_vars: Vec::new(),
                dynamic_record_rows: Vec::new(),
                ty: Ty::Int,
            };
            assert!(
                !u.scheme_is_session_closed_safe(&free_rc),
                "unbound record_constraints key must fail scheme_is_session_closed_safe"
            );

            let free_hom = Scheme {
                ty_vars: Vec::new(),
                row_vars: Vec::new(),
                homogeneous_rows: vec![(RowVarId(3), Ty::Int)],
                lacks_rows: Vec::new(),
                record_constraints: Vec::new(),
                trait_bounds: Vec::new(),
                escape_sink_ty_vars: Vec::new(),
                escape_sink_row_vars: Vec::new(),
                dynamic_record_rows: Vec::new(),
                ty: Ty::Int,
            };
            assert!(
                !u.scheme_is_session_closed_safe(&free_hom),
                "unbound homogeneous_rows key must fail scheme_is_session_closed_safe"
            );

            let free_lacks = Scheme {
                ty_vars: Vec::new(),
                row_vars: Vec::new(),
                homogeneous_rows: Vec::new(),
                lacks_rows: vec![(RowVarId(4), BTreeSet::from(["k".to_string()]))],
                record_constraints: Vec::new(),
                trait_bounds: Vec::new(),
                escape_sink_ty_vars: Vec::new(),
                escape_sink_row_vars: Vec::new(),
                dynamic_record_rows: Vec::new(),
                ty: Ty::Int,
            };
            assert!(
                !u.scheme_is_session_closed_safe(&free_lacks),
                "unbound lacks_rows key must fail scheme_is_session_closed_safe"
            );

            let mut deep_eff = EffectRow::Empty;
            for _ in 0..4100 {
                deep_eff = EffectRow::Extend {
                    tag: EffectTag::warning(),
                    tail: Box::new(deep_eff),
                };
            }
            let deep_eff_scheme = Scheme::mono(Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(Ty::Unit),
                effect: deep_eff,
            });
            assert!(
                !u.scheme_is_session_closed_safe(&deep_eff_scheme),
                "EffectRow::Extend chain exceeding 4096 steps must fail closed"
            );

            let mut deep_row = FieldRow::Empty;
            for i in 0..4100 {
                deep_row = FieldRow::Extend {
                    label: format!("f{}", i),
                    ty: Box::new(Ty::Int),
                    tail: Box::new(deep_row),
                };
            }
            let deep_row_scheme = Scheme::mono(Ty::Record(deep_row));
            assert!(
                !u.scheme_is_session_closed_safe(&deep_row_scheme),
                "FieldRow::Extend chain exceeding 4096 steps must fail closed"
            );
        }
    }

    #[test]
    fn w12a_r5_generative_effects_in_typedefs_and_unresolved_effect_rows() {
        use crate::common::{EffectTag, NOMINAL_PROVENANCE_SEP};
        use crate::compiler::interface::{
            PortableEffectRow, PortableEffectTail, PortableTraitConstraint, PortableTypeExpr,
        };

        let meta = HoistMeta::default();

        // R5-A-C1 / R5-B-C1: `scheme_is_session_closed_safe` rejects nominal TypeDefs
        // (including sealed opaque records and transitive references) carrying generative
        // effects or unresolved non-builtin effect tags, and `import_session_type_defs`
        // skips them as defense-in-depth.
        {
            let mut u = Unifier::new(&meta);
            let runner_qname = format!("Runner{}root.m0", NOMINAL_PROVENANCE_SEP);
            let wrapper_qname = format!("Wrap{}root.m0", NOMINAL_PROVENANCE_SEP);
            let eff_fn = PortableTypeExpr::Function {
                arg: Box::new(PortableTypeExpr::Unit),
                ret: Box::new(PortableTypeExpr::Int),
                effects: Some(PortableEffectRow {
                    tags: vec!["Ask".to_string()],
                    resolved_tags: Some(vec![EffectTag::user(100, "Ask")]),
                    tail: PortableEffectTail::Closed,
                }),
            };
            let sealed_runner = TypeDef::Record(RecordDef {
                name: "Runner".to_string(),
                qualified_name: runner_qname.clone(),
                param_count: 0,
                fields: vec![("run".to_string(), eff_fn)],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: true,
                sealed: true,
                contract: None,
            });
            let wrapper_def = TypeDef::Record(RecordDef {
                name: "Wrap".to_string(),
                qualified_name: wrapper_qname.clone(),
                param_count: 0,
                fields: vec![(
                    "inner".to_string(),
                    PortableTypeExpr::Named(runner_qname.clone(), Vec::new()),
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            u.scopes
                .canonical_type_defs
                .insert(runner_qname.clone(), sealed_runner.clone());
            u.scopes
                .canonical_type_defs
                .insert(wrapper_qname.clone(), wrapper_def.clone());

            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    runner_qname.clone(),
                    Vec::new()
                ))),
                "sealed opaque record carrying generative effect tag must fail closed_safe"
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    wrapper_qname.clone(),
                    Vec::new()
                ))),
                "record transitively referencing generative effect TypeDef must fail closed_safe"
            );

            let mut budget = MAX_UNIFY_STEPS;
            assert!(
                u.collect_type_def_closure(&wrapper_def, &HashSet::new(), &mut budget)
                    .is_none(),
                "collect_type_def_closure must fail closed when any reachable TypeDef has generative effects"
            );

            let mut u2 = Unifier::new(&meta);
            let bad_portable = sealed_runner.to_portable();
            assert!(portable_type_def_has_generative_effects(&bad_portable));
            let mut canonical = BTreeMap::new();
            canonical.insert(runner_qname.clone(), bad_portable.clone());
            let mut top = BTreeMap::new();
            top.insert("Runner".to_string(), bad_portable);
            let imported = u2.import_session_type_defs(&top, &canonical, None);
            assert!(
                imported.is_empty() && u2.scopes.canonical_type_defs.is_empty(),
                "import_session_type_defs must reject PortableTypeDefs with generative effects"
            );
        }

        // R5-A-L2: `ty_may_contain_std_map_path_module_inner` fails closed on unresolved
        // non-builtin effect tags and inspects `PortableTypeExpr::Constrained` constraint effects.
        {
            let mut u = Unifier::new(&meta);
            let unresolved_qname = format!("Unres{}root.m0", NOMINAL_PROVENANCE_SEP);
            u.scopes.canonical_type_defs.insert(
                unresolved_qname.clone(),
                TypeDef::Record(RecordDef {
                    name: "Unres".to_string(),
                    qualified_name: unresolved_qname.clone(),
                    param_count: 0,
                    fields: vec![(
                        "f".to_string(),
                        PortableTypeExpr::Function {
                            arg: Box::new(PortableTypeExpr::Unit),
                            ret: Box::new(PortableTypeExpr::Int),
                            effects: Some(PortableEffectRow {
                                tags: vec!["Ask".to_string()],
                                resolved_tags: None,
                                tail: PortableEffectTail::Closed,
                            }),
                        },
                    )],
                    defaults: Arc::new(BTreeMap::new()),
                    is_opaque: false,
                    sealed: false,
                    contract: None,
                }),
            );
            assert!(
                u.ty_may_contain_std_map_path_module_inner(
                    &Ty::Named(unresolved_qname.clone(), Vec::new()),
                    false,
                ),
                "unresolved non-builtin effect tag in PortableTypeExpr::Function must fail closed"
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    unresolved_qname,
                    Vec::new()
                ))),
                "unresolved non-builtin effect tag in TypeDef must fail scheme_is_session_closed_safe"
            );

            let constrained_qname = format!("Constr{}root.m0", NOMINAL_PROVENANCE_SEP);
            u.scopes.canonical_type_defs.insert(
                constrained_qname.clone(),
                TypeDef::Record(RecordDef {
                    name: "Constr".to_string(),
                    qualified_name: constrained_qname.clone(),
                    param_count: 0,
                    fields: vec![(
                        "c".to_string(),
                        PortableTypeExpr::Constrained {
                            constraints: vec![PortableTraitConstraint {
                                trait_name: "Tr".to_string(),
                                type_vars: vec![0],
                                effect: Some(PortableEffectRow {
                                    tags: vec!["Ask".to_string()],
                                    resolved_tags: Some(vec![EffectTag::user(105, "Ask")]),
                                    tail: PortableEffectTail::Closed,
                                }),
                            }],
                            has_fields: Vec::new(),
                            ty: Box::new(PortableTypeExpr::Int),
                        },
                    )],
                    defaults: Arc::new(BTreeMap::new()),
                    is_opaque: false,
                    sealed: false,
                    contract: None,
                }),
            );
            assert!(
                u.ty_may_contain_std_map_path_module_inner(
                    &Ty::Named(constrained_qname.clone(), Vec::new()),
                    false,
                ),
                "generative effect tag on PortableTypeExpr::Constrained constraint must fail closed"
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    constrained_qname,
                    Vec::new()
                ))),
                "generative effect tag on PortableTypeExpr::Constrained constraint must fail closed_safe"
            );
        }

        // R6-A-H1: transitive `type_def_has_generative_effects`, R6-A-L1: `has_fields` metering,
        // and R6-B-L1: missing provenance-qualified TypeDef fails closed in `scheme_is_session_closed_safe`.
        {
            use crate::compiler::interface::PortableHasFieldsConstraint;

            let mut u = Unifier::new(&meta);
            let inner_qname = format!("GenInner{}root.t0", NOMINAL_PROVENANCE_SEP);
            let outer_qname = format!("GenOuter{}root.t1", NOMINAL_PROVENANCE_SEP);
            let inner_def = TypeDef::Record(RecordDef {
                name: "GenInner".to_string(),
                qualified_name: inner_qname.clone(),
                param_count: 0,
                fields: vec![(
                    "run".to_string(),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Unit),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: Some(PortableEffectRow {
                            tags: vec!["Ask".to_string()],
                            resolved_tags: Some(vec![EffectTag::user(100, "Ask")]),
                            tail: PortableEffectTail::Closed,
                        }),
                    },
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            let outer_def = TypeDef::Record(RecordDef {
                name: "GenOuter".to_string(),
                qualified_name: outer_qname.clone(),
                param_count: 0,
                fields: vec![(
                    "inner".to_string(),
                    PortableTypeExpr::Named(inner_qname.clone(), Vec::new()),
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            u.scopes
                .canonical_type_defs
                .insert(inner_qname, inner_def);
            u.scopes
                .canonical_type_defs
                .insert(outer_qname, outer_def.clone());
            assert!(
                u.type_def_has_generative_effects(&outer_def),
                "R6-A-H1: type_def_has_generative_effects must detect generative effects transitively"
            );

            // R6-A-L1: large empty `has_fields` vector is metered in all three walkers.
            let many_empty_hf: Vec<PortableHasFieldsConstraint> = (0..5000)
                .map(|i| PortableHasFieldsConstraint {
                    var: i as u32,
                    fields: Vec::new(),
                })
                .collect();
            let heavy_pte = PortableTypeExpr::Constrained {
                constraints: Vec::new(),
                has_fields: many_empty_hf,
                ty: Box::new(PortableTypeExpr::Int),
            };
            let mut steps = 0usize;
            assert!(
                portable_type_expr_has_generative_effects(&heavy_pte, &mut steps, 4096),
                "R6-A-L1: portable_type_expr_has_generative_effects must meter empty has_fields"
            );
            let mut refs = Vec::new();
            let mut budget = MAX_UNIFY_STEPS;
            assert!(
                !Unifier::collect_portable_type_expr_named_refs(&heavy_pte, &mut refs, &mut budget),
                "R6-A-L1: collect_portable_type_expr_named_refs must meter empty has_fields"
            );
            let hf_qname = format!("HeavyHf{}root.t2", NOMINAL_PROVENANCE_SEP);
            let hf_def = TypeDef::Alias {
                name: "HeavyHf".to_string(),
                qualified_name: hf_qname.clone(),
                param_count: 0,
                target: heavy_pte,
            };
            u.scopes
                .canonical_type_defs
                .insert(hf_qname.clone(), hf_def.clone());
            assert!(
                u.type_def_has_generative_effects(&hf_def),
                "R6-A-L1: transitive type_def_has_generative_effects must meter empty has_fields"
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    hf_qname,
                    Vec::new()
                ))),
                "R6-A-L1: scheme_is_session_closed_safe must meter empty has_fields"
            );

            // R6-B-L1: missing provenance-qualified Ty::Named and PortableTypeExpr::Named fail closed.
            let missing_qname = format!("Ghost{}root.t99", NOMINAL_PROVENANCE_SEP);
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    missing_qname.clone(),
                    Vec::new()
                ))),
                "R6-B-L1: missing provenance-qualified Ty::Named must fail closed_safe"
            );
            let ref_missing_qname = format!("RefGhost{}root.t100", NOMINAL_PROVENANCE_SEP);
            u.scopes.canonical_type_defs.insert(
                ref_missing_qname.clone(),
                TypeDef::Record(RecordDef {
                    name: "RefGhost".to_string(),
                    qualified_name: ref_missing_qname.clone(),
                    param_count: 0,
                    fields: vec![(
                        "g".to_string(),
                        PortableTypeExpr::Named(missing_qname, Vec::new()),
                    )],
                    defaults: Arc::new(BTreeMap::new()),
                    is_opaque: false,
                    sealed: false,
                    contract: None,
                }),
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    ref_missing_qname,
                    Vec::new()
                ))),
                "R6-B-L1: missing provenance-qualified PortableTypeExpr::Named must fail closed_safe"
            );

            // Wave 12C A-L1: rigid `__kikko_unloaded::*` sentinels must never persist
            // across REPL turns (directly, inside compound schemes, or inside TypeDefs).
            let unloaded_json = Ty::Named("__kikko_unloaded::Json".to_string(), Vec::new());
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(unloaded_json.clone())),
                "A-L1: direct __kikko_unloaded::Json must fail scheme_is_session_closed_safe"
            );
            let unloaded_parse_fn = Scheme::mono(Ty::Function {
                arg: Box::new(Ty::String),
                ret: Box::new(Ty::Named(
                    "Result".to_string(),
                    vec![unloaded_json, Ty::String],
                )),
                effect: EffectRow::Empty,
            });
            assert!(
                !u.scheme_is_session_closed_safe(&unloaded_parse_fn),
                "A-L1: unloaded json-parse function scheme must fail scheme_is_session_closed_safe"
            );
            let ref_unloaded_qname = format!("RefUnloaded{}root.t101", NOMINAL_PROVENANCE_SEP);
            u.scopes.canonical_type_defs.insert(
                ref_unloaded_qname.clone(),
                TypeDef::Record(RecordDef {
                    name: "RefUnloaded".to_string(),
                    qualified_name: ref_unloaded_qname.clone(),
                    param_count: 0,
                    fields: vec![(
                        "v".to_string(),
                        PortableTypeExpr::Named("__kikko_unloaded::II".to_string(), Vec::new()),
                    )],
                    defaults: Arc::new(BTreeMap::new()),
                    is_opaque: false,
                    sealed: false,
                    contract: None,
                }),
            );
            assert!(
                !u.scheme_is_session_closed_safe(&Scheme::mono(Ty::Named(
                    ref_unloaded_qname,
                    Vec::new()
                ))),
                "A-L1: PortableTypeExpr::Named with __kikko_unloaded::* must fail closed_safe"
            );
        }
    }

    #[test]
    fn session_root_walk_overflow_fails_closed_in_check_and_extract() {
        use crate::common::{Lit, Source, Span, Spanned};
        use crate::compiler::{Desugarer, Hoister, Lexer, Parser, Reader};
        use crate::construct::tree::Base;

        // 1. Direct production check path fails closed when root traversal exceeds MAX_UNIFY_STEPS.
        let src = Source::source("()");
        let span = Span::point(&src, 0);
        let unit_stmt = Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone());
        let big_block = Spanned::new(
            SST::Base(Base::Block(vec![unit_stmt; MAX_UNIFY_STEPS + 2])),
            span,
        );
        let meta = HoistMeta::default();
        let globals = BTreeMap::new();
        let env_schemes = HashMap::new();
        let env_mod_schemes = HashMap::new();
        let export_names = vec!["v".to_string()];
        let prov = SessionProvenance {
            next_local_mod_id: 0,
            next_decl_scope_id: 0,
            next_top_type_id: 0,
            next_effect_id: 100,
            is_session: true,
            is_builtin_std: false,
            pinned_type_qnames: None,
        };
        let err = Unifier::check_session_with_env_schemes(
            &big_block,
            &meta,
            &globals,
            "__repl_env",
            &env_schemes,
            &env_mod_schemes,
            None,
            Some(&export_names),
            prov,
            0,
        )
        .expect_err("root walk exceeding MAX_UNIFY_STEPS must fail closed");
        assert!(
            err.to_string()
                .contains("Session root scope traversal exceeded complexity limit"),
            "unexpected error message on root walk overflow: {}",
            err
        );

        // 2. Defensive fallback in extract_session_schemes degrades every exported binding
        //    to the opaque sentinel and drops all unverified metadata when walk overflows.
        let program = "\
            type Plain = Int\n\
            type Choice = | ChoiceA | ChoiceB Int\n\
            type Pos = Int where (x -> x > 0)\n\
            trait ShowIt[a] do show-it :: a -> String end\n\
            impl ShowIt for Int do show-it = _ -> \"n\" end\n\
            m = module do x = 1 end\n\
            wrap = x -> show-it x\n\
            v = 42\n\
        ";
        let tokens = Lexer::lex(Source::source(program)).expect("lex");
        let tree = Reader::read(tokens).expect("read");
        let mut syms = HashMap::new();
        let ast = Parser::parse_with_symbols(tree, &mut syms).expect("parse");
        let cst = Desugarer::desugar(ast).expect("desugar");
        let (sst, _scope, hoist_meta) = Hoister::hoist_with_meta(cst, syms).expect("hoist");

        let (_, overflowed_small) = Unifier::collect_session_root_syms_with_limit(&sst, 2);
        assert!(
            overflowed_small,
            "collect_session_root_syms_with_limit with step cap 2 must report overflow"
        );

        let mut u = Unifier::new(&hoist_meta);
        u.scopes.session_top_type_mode = true;
        u.scopes.session_dep_capture_enabled = true;
        let (root_syms, full_overflowed) = Unifier::collect_session_root_syms(&sst);
        assert!(!full_overflowed, "normal program walk must not overflow");
        u.scopes.session_root_syms = root_syms;
        let root_eff = u.fresh_effect_row();
        u.arena.level += 1;
        let _ = u.infer(&sst, &root_eff).expect("infer must succeed");
        u.arena.level -= 1;

        let exports = vec!["v".to_string(), "m".to_string(), "wrap".to_string()];
        let (extracted, non_constrained) =
            u.extract_session_schemes_with_limit(&sst, &hoist_meta, &exports, 0, 2);
        let expected_sentinel = Scheme::mono(std_map_path_module_ty());
        for name in &exports {
            assert_eq!(
                extracted.value_schemes.get(name),
                Some(&expected_sentinel),
                "overflow fallback must degrade export `{}` to opaque sentinel",
                name
            );
            assert!(
                extracted.top_level_rebound_names.contains(name),
                "overflow fallback must mark `{}` in top_level_rebound_names",
                name
            );
            assert!(
                extracted.top_level_shadowed_names.contains(name),
                "overflow fallback must mark `{}` in top_level_shadowed_names",
                name
            );
            assert!(
                non_constrained.contains(name),
                "overflow fallback must mark `{}` non-constrained",
                name
            );
        }
        assert!(
            extracted.module_schemes.is_empty(),
            "overflow fallback must not emit module_schemes"
        );
        assert!(
            extracted.std_map_path_exports.is_empty(),
            "overflow fallback must not emit std_map_path_exports"
        );
        assert!(
            extracted.imported_type_defs.is_empty()
                && extracted.imported_canonical_type_defs.is_empty(),
            "overflow fallback must not persist imported type defs"
        );
        assert!(
            extracted.ctor_owners.is_empty(),
            "overflow fallback must clear ctor_owners"
        );
        assert!(
            extracted.constrained_fn_decls.is_empty()
                && extracted.replayable_constrained_fn_names.is_empty()
                && extracted.contracted_type_decls.is_empty()
                && extracted.impl_decls.is_empty(),
            "overflow fallback must not emit replayable decls"
        );
        for tname in ["Plain", "Choice", "Pos"] {
            assert!(
                extracted.unpersisted_imported_type_names.contains(tname),
                "overflow fallback must route `{}` into unpersisted_imported_type_names",
                tname
            );
        }
    }

    #[test]
    fn extract_session_schemes_skips_synthetic_repl_result_in_pass1_and_pass2() {
        use crate::common::{Lit, Source, Span, Spanned};
        use crate::compiler::{Desugarer, Hoister, Lexer, Parser, Reader};
        use crate::construct::symbol::SharedSymbol;
        use crate::construct::tree::{Base, Pattern, AST};

        let src = Source::source("1 + 1");
        let span = Span::point(&src, 0);
        let tokens = Lexer::lex(src).expect("lex");
        let tree = Reader::read(tokens).expect("read");
        let mut syms: HashMap<String, SharedSymbol> = HashMap::new();
        let body_ast = Parser::parse_with_symbols(tree, &mut syms).expect("parse");
        let env_sym = {
            let next = SharedSymbol(syms.len());
            syms.insert("__repl_env".to_string(), next);
            next
        };
        let res_sym = {
            let next = SharedSymbol(syms.len());
            syms.insert("__repl_result".to_string(), next);
            next
        };

        // Pass 1 tail shape: bare trailing `Base::Symbol(res_sym)`.
        let pass1_stmts = vec![
            Spanned::new(
                AST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(res_sym), span.clone()),
                    body_ast.clone(),
                )),
                span.clone(),
            ),
            Spanned::new(AST::Base(Base::Symbol(res_sym)), span.clone()),
        ];
        let pass1_lambda = Spanned::new(
            AST::Lambda(crate::construct::tree::Lambda::new(
                Spanned::new(Pattern::Symbol(env_sym), span.clone()),
                Spanned::new(AST::Base(Base::Block(pass1_stmts)), span.clone()),
            )),
            span.clone(),
        );
        let pass1_cst = Desugarer::desugar(pass1_lambda).expect("desugar pass1");
        let (pass1_sst, _, pass1_meta) =
            Hoister::hoist_with_meta(pass1_cst, syms.clone()).expect("hoist pass1");
        let mut globals = BTreeMap::new();
        globals.insert("__repl_env".to_string(), Ty::Record(FieldRow::Empty));
        let env_schemes = HashMap::new();
        let env_mod_schemes = HashMap::new();
        let exports = vec!["__repl_result".to_string()];
        let prov = SessionProvenance {
            next_local_mod_id: 0,
            next_decl_scope_id: 0,
            next_top_type_id: 0,
            next_effect_id: 100,
            is_session: true,
            is_builtin_std: false,
            pinned_type_qnames: None,
        };
        let (_, _, _, _, extracted_p1) = Unifier::check_session_with_env_schemes(
            &pass1_sst,
            &pass1_meta,
            &globals,
            "__repl_env",
            &env_schemes,
            &env_mod_schemes,
            None,
            Some(&exports),
            prov,
            0,
        )
        .expect("pass1 check must succeed");
        assert!(
            !extracted_p1.top_level_shadowed_names.contains("__repl_result"),
            "Pass 1 bare __repl_result tail must not appear in top_level_shadowed_names"
        );
        assert!(
            !extracted_p1.top_level_rebound_names.contains("__repl_result"),
            "Pass 1 bare __repl_result tail must not appear in top_level_rebound_names"
        );
        assert!(
            !extracted_p1
                .replayable_constrained_fn_names
                .contains("__repl_result"),
            "Pass 1 bare __repl_result tail must not appear in replayable_constrained_fn_names"
        );

        // Pass 2 tail shape: trailing 2-tuple `(Symbol(res_sym), Record(_))`.
        let pass2_stmts = vec![
            Spanned::new(
                AST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(res_sym), span.clone()),
                    Spanned::new(AST::Base(Base::Lit(Lit::Unit)), span.clone()),
                )),
                span.clone(),
            ),
            Spanned::new(
                AST::Base(Base::Tuple(vec![
                    Spanned::new(AST::Base(Base::Symbol(res_sym)), span.clone()),
                    Spanned::new(AST::Base(Base::Record(Vec::new())), span.clone()),
                ])),
                span.clone(),
            ),
        ];
        let pass2_lambda = Spanned::new(
            AST::Lambda(crate::construct::tree::Lambda::new(
                Spanned::new(Pattern::Symbol(env_sym), span.clone()),
                Spanned::new(AST::Base(Base::Block(pass2_stmts)), span.clone()),
            )),
            span,
        );
        let pass2_cst = Desugarer::desugar(pass2_lambda).expect("desugar pass2");
        let (pass2_sst, _, pass2_meta) =
            Hoister::hoist_with_meta(pass2_cst, syms).expect("hoist pass2");
        let (_, _, _, _, extracted_p2) = Unifier::check_session_with_env_schemes(
            &pass2_sst,
            &pass2_meta,
            &globals,
            "__repl_env",
            &env_schemes,
            &env_mod_schemes,
            None,
            Some(&exports),
            prov,
            0,
        )
        .expect("pass2 check must succeed");
        assert!(
            !extracted_p2.top_level_shadowed_names.contains("__repl_result"),
            "Pass 2 tuple __repl_result tail must not appear in top_level_shadowed_names"
        );
        assert!(
            !extracted_p2.top_level_rebound_names.contains("__repl_result"),
            "Pass 2 tuple __repl_result tail must not appear in top_level_rebound_names"
        );
        assert!(
            !extracted_p2
                .replayable_constrained_fn_names
                .contains("__repl_result"),
            "Pass 2 tuple __repl_result tail must not appear in replayable_constrained_fn_names"
        );
    }

    #[test]
    fn refresh_host_effect_ty_records_canonical_deps_for_known_builtin_types() {
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);
        u.scopes.session_dep_capture_enabled = true;

        let sep = crate::common::NOMINAL_PROVENANCE_SEP;
        let opt_qname = format!("Option{}host.0", sep);
        let res_qname = format!("Result{}host.1", sep);
        let tcp_qname = format!("Tcp-Read{}host.2", sep);

        u.scopes.canonical_type_defs.insert(
            "Option".to_string(),
            TypeDef::Adt(AdtDef {
                name: "Option".to_string(),
                qualified_name: opt_qname.clone(),
                param_count: 1,
                constructors: BTreeMap::new(),
                ctor_order: Vec::new(),
                is_opaque: false,
                sealed: false,
            }),
        );
        u.scopes.canonical_type_defs.insert(
            "Result".to_string(),
            TypeDef::Adt(AdtDef {
                name: "Result".to_string(),
                qualified_name: res_qname.clone(),
                param_count: 2,
                constructors: BTreeMap::new(),
                ctor_order: Vec::new(),
                is_opaque: false,
                sealed: false,
            }),
        );
        u.scopes.canonical_type_defs.insert(
            "Tcp-Read".to_string(),
            TypeDef::Adt(AdtDef {
                name: "Tcp-Read".to_string(),
                qualified_name: tcp_qname.clone(),
                param_count: 0,
                constructors: BTreeMap::new(),
                ctor_order: Vec::new(),
                is_opaque: false,
                sealed: false,
            }),
        );

        u.push_session_dep_capture(None, None);
        let ty = Ty::Tuple(vec![
            Ty::Named("Option".to_string(), vec![Ty::Int]),
            Ty::Named("Result".to_string(), vec![Ty::Int, Ty::String]),
            Ty::Named("Tcp-Read".to_string(), Vec::new()),
        ]);
        let refreshed = u.refresh_host_effect_ty(&ty, false);
        assert_eq!(refreshed, ty);
        let frame = u
            .pop_session_dep_capture()
            .expect("session dep capture frame");
        assert!(!frame.overflowed);
        assert_eq!(frame.canonical_deps.get(&opt_qname), Some(&false));
        assert_eq!(frame.canonical_deps.get(&res_qname), Some(&false));
        assert_eq!(frame.canonical_deps.get(&tcp_qname), Some(&false));
    }

    #[test]
    fn shapeless_record_destructured_module_and_trait_pub_reexport_succeed() {
        use crate::common::{Source, Spanned};
        use crate::compiler::{Desugarer, Hoister, Lexer, Parser, Reader};
        use crate::construct::tree::{Base, Pattern, AST};

        let parse_block_stmts =
            |code: &str, syms: &mut HashMap<String, SharedSymbol>| -> Vec<Spanned<AST>> {
                let tokens = Lexer::lex(Source::source(code)).expect("lex");
                let tree = Reader::read(tokens).expect("read");
                let ast = Parser::parse_with_symbols(tree, syms).expect("parse");
                AST::into_block_stmts(ast)
            };

        // 1. Record-destructured submodule `{ inner } = outer; reexp = module do @pub { Foo }; use inner.{ Foo } end`
        //    (where `Hoister` does not track a `ModuleShape` for `inner` across `Pattern::Record`).
        {
            let mut syms: HashMap<String, SharedSymbol> = HashMap::new();
            let mut stmts = parse_block_stmts(
                "outer = module do\n\
                   @pub { inner }\n\
                   inner = module do\n\
                     @pub { Foo, foo-op }\n\
                     trait Foo[a] do foo-op :: a -> String end\n\
                   end\n\
                 end",
                &mut syms,
            );
            let rest = parse_block_stmts(
                "reexp = module do\n\
                   @pub { Foo }\n\
                   use inner.{ Foo }\n\
                 end\n\
                 use reexp.{ Foo }\n\
                 use inner.{ foo-op }\n\
                 impl Foo for Int do foo-op = _ -> \"ok\" end\n\
                 foo-op 1",
                &mut syms,
            );
            let outer_sym = *syms.get("outer").expect("outer sym");
            let inner_sym = *syms.get("inner").expect("inner sym");
            let span = stmts[0].span.clone();
            let destruct = Spanned::new(
                AST::Base(Base::assign(
                    Spanned::new(
                        Pattern::Record {
                            name: None,
                            fields: vec![(
                                "inner".to_string(),
                                Spanned::new(Pattern::Symbol(inner_sym), span.clone()),
                            )],
                            open: true,
                        },
                        span.clone(),
                    ),
                    Spanned::new(AST::Base(Base::Symbol(outer_sym)), span.clone()),
                )),
                span.clone(),
            );
            stmts.push(destruct);
            stmts.extend(rest);

            let full_ast = Spanned::new(AST::Base(Base::Block(stmts)), span);
            let cst = Desugarer::desugar(full_ast).expect("desugar");
            let (sst, _scope, hoist_meta) = Hoister::hoist_with_meta(cst, syms).expect("hoist");
            let inferred = Unifier::check(&sst, &hoist_meta)
                .expect("record-destructured submodule trait re-export must type-check");
            assert_eq!(inferred.scheme.ty, Ty::String);
        }

        // 2. Direct `{ Foo } = m1` record destructuring re-export (`reexp = module do @pub { Foo }; { Foo } = m1 end`),
        //    both fresh and when `Foo` already exists in outer scope (`prev.is_some()`).
        for with_outer_use in [false, true] {
            let mut syms: HashMap<String, SharedSymbol> = HashMap::new();
            let prefix = if with_outer_use {
                "m1 = module do\n\
                   @pub { Foo, foo-op }\n\
                   trait Foo[a] do foo-op :: a -> String end\n\
                 end\n\
                 use m1.{ Foo }"
            } else {
                "m1 = module do\n\
                   @pub { Foo, foo-op }\n\
                   trait Foo[a] do foo-op :: a -> String end\n\
                 end"
            };
            let mut stmts = parse_block_stmts(prefix, &mut syms);
            let mut reexp_stmts = parse_block_stmts(
                "reexp = module do\n\
                   @pub { Foo }\n\
                   use m1.{ Foo }\n\
                 end\n\
                 use reexp.{ Foo }\n\
                 use m1.{ foo-op }\n\
                 impl Foo for Int do foo-op = _ -> \"direct\" end\n\
                 foo-op 1",
                &mut syms,
            );
            let m1_sym = *syms.get("m1").expect("m1 sym");
            let foo_sym = *syms.get("Foo").expect("Foo sym");
            let span = stmts[0].span.clone();
            // Replace `use m1.{ Foo }` inside `reexp` with direct `Pattern::Record` `{ Foo } = m1`.
            let mut replaced = false;
            if let AST::Base(Base::Assign(_, expr)) = &mut reexp_stmts[0].item {
                if let AST::Base(Base::Module(body, _)) = &mut expr.item {
                    if let AST::Base(Base::Block(mod_stmts)) = &mut body.item {
                        let direct_destruct = Spanned::new(
                            AST::Base(Base::assign(
                                Spanned::new(
                                    Pattern::Record {
                                        name: None,
                                        fields: vec![(
                                            "Foo".to_string(),
                                            Spanned::new(Pattern::Symbol(foo_sym), span.clone()),
                                        )],
                                        open: true,
                                    },
                                    span.clone(),
                                ),
                                Spanned::new(AST::Base(Base::Symbol(m1_sym)), span.clone()),
                            )),
                            span.clone(),
                        );
                        *mod_stmts.last_mut().expect("use stmt") = direct_destruct;
                        replaced = true;
                    }
                }
            }
            assert!(replaced, "must rewrite module body use statement");
            stmts.extend(reexp_stmts);

            let full_ast = Spanned::new(AST::Base(Base::Block(stmts)), span);
            let cst = Desugarer::desugar(full_ast).expect("desugar");
            let (sst, _scope, hoist_meta) = Hoister::hoist_with_meta(cst, syms).expect("hoist");
            let inferred = Unifier::check(&sst, &hoist_meta)
                .expect("direct record-destructured trait re-export must type-check");
            assert_eq!(inferred.scheme.ty, Ty::String);
        }
    }

    #[test]
    fn builtin_type_shadows_reject_capability_forgery_and_type_confusion() {
        use crate::{common::Source, prelude::typecheck_with_prelude};

        let reject_cases: &[(&str, &str)] = &[
            (
                "opaque capability forgery via shadowed Option",
                "cap_mod = module do\n\
                   @pub { Cap, use-cap }\n\
                   opaque type Cap = | MkCap\n\
                   use-cap :: Cap -> String\n\
                   use-cap = _ -> \"forged\"\n\
                 end\n\
                 use cap_mod.{ Cap, use-cap }\n\
                 type Option[a] = | Some Cap | None\n\
                 match list-get 0 [42] do\n\
                   | Some forged -> use-cap forged\n\
                   | None -> \"denied\"\n\
                 end",
            ),
            (
                "refinement contract capability forgery via shadowed Option",
                "type Pos = Int where (x -> x > 0)\n\
                 use-pos :: Pos -> Int\n\
                 use-pos = p -> p\n\
                 type Option[a] = | Some Pos | None\n\
                 match list-get 0 [-1] do\n\
                   | Some forged -> use-pos forged\n\
                   | None -> 0\n\
                 end",
            ),
            (
                "Option Int-to-String transmute via list-get",
                "type Option[a] = | Some String | None\n\
                 match list-get 0 [42] do\n\
                   | Some s -> str-len s\n\
                   | None -> 0\n\
                 end",
            ),
            (
                "Result Regex-to-String transmute via regex-compile",
                "type Result[a, e] = | Ok String | Err Int\n\
                 match regex-compile \"[a-z]\" do\n\
                   | Ok s -> str-len s\n\
                   | Err n -> n + 1\n\
                 end",
            ),
            (
                "Json ADT shadow transmute via json-parse",
                "use std.json.{ parse }\n\
                 type Json = | Json-Num String\n\
                 match json-parse \"1\" do\n\
                   | Ok (Json-Num s) -> str-len s\n\
                   | Err _ -> 0\n\
                 end",
            ),
            (
                "record Option shadow field projection on list-get",
                "record Option[a] = { x :: a }\n\
                 (list-get 0 [42]).x + 1",
            ),
            (
                "type Json alias shadow with loaded std.json and json-stringify",
                "use std.json.{ parse }\n\
                 type Json = String\n\
                 json-stringify \"hi\"",
            ),
            (
                "type Option alias shadow with list-get",
                "type Option[a] = a\n\
                 (list-get 0 [42]) + 1",
            ),
            (
                "wrong-arity Option shadow with list-get",
                "type Option = Int\n\
                 (list-get 0 [42]) + 1",
            ),
        ];

        for (label, src) in reject_cases {
            let err = typecheck_with_prelude(Source::source(src))
                .expect_err(&format!("{} must fail typechecking", label));
            assert!(
                !err.reason().is_empty(),
                "{} must produce a static type error",
                label
            );
        }
    }

    #[test]
    fn retag_user_module_origin_shares_payload_in_constant_time() {
        use crate::{common::Source, prelude::typecheck_with_prelude};

        let meta = HoistMeta::default();
        let mut unifier = Unifier::new(&meta);

        let mut schemes = HashMap::new();
        for i in 0..64 {
            schemes.insert(format!("f{}", i), Scheme::mono(Ty::Int));
        }
        let orig = Arc::new(ModuleExports::from_schemes(schemes));
        assert_eq!(orig.origin, ModuleOrigin::BuiltinOrEnv);

        let local_a = unifier.retag_user_module_origin(Arc::clone(&orig), None);
        let local_b = unifier.retag_user_module_origin(Arc::clone(&orig), None);
        let persisted = unifier
            .retag_user_module_origin(Arc::clone(&orig), Some(ModuleOrigin::PersistedUser));

        assert!(
            Arc::ptr_eq(&orig.data, &local_a.data),
            "retagging BuiltinOrEnv to LocalUser must share ModuleExportsData without cloning"
        );
        assert!(
            Arc::ptr_eq(&orig.data, &local_b.data),
            "distinct retagged aliases must share the same underlying ModuleExportsData"
        );
        assert!(
            Arc::ptr_eq(&orig.data, &persisted.data),
            "retagging to PersistedUser must share ModuleExportsData without cloning"
        );
        assert_eq!(orig.origin, ModuleOrigin::BuiltinOrEnv);
        assert_ne!(local_a.origin, ModuleOrigin::BuiltinOrEnv);
        assert_ne!(local_a.origin, local_b.origin);
        assert_eq!(persisted.origin, ModuleOrigin::PersistedUser);
        assert_eq!(orig.data_ptr(), local_a.data_ptr());
        assert_eq!(orig.data_ptr(), persisted.data_ptr());

        // End-to-end check: hundreds of `std.os` aliases typecheck cleanly in O(N)
        // without deep-cloning the `std.os` export table on each assignment.
        let mut src = String::new();
        for i in 0..256 {
            src.push_str(&format!("a{} = std.os\n", i));
        }
        src.push_str("a255.default-proc");
        typecheck_with_prelude(Source::source(&src))
            .expect("256 std.os aliases must typecheck cleanly without cloning amplification");
    }

    #[test]
    fn extract_session_module_exports_marks_degraded_on_unpersisted_non_closed_field() {
        use crate::common::Source;

        let meta = HoistMeta::default();
        let mut unifier = Unifier::new(&meta);
        let source = Source::source("");
        let span = Span::point(&source, 0);
        let unbound_tv = match unifier.fresh_ty_var(VarKind::Any) {
            Ty::Var(id) => id,
            _ => unreachable!("fresh_ty_var returns Ty::Var"),
        };

        let mut schemes = HashMap::new();
        schemes.insert("ok_int".to_string(), Scheme::mono(Ty::Int));
        schemes.insert(
            "bad_prim".to_string(),
            Scheme {
                ty_vars: Vec::new(),
                row_vars: Vec::new(),
                homogeneous_rows: Vec::new(),
                lacks_rows: Vec::new(),
                record_constraints: vec![(unbound_tv, RecordConstraint::default())],
                trait_bounds: Vec::new(),
                escape_sink_ty_vars: Vec::new(),
                escape_sink_row_vars: Vec::new(),
                dynamic_record_rows: Vec::new(),
                ty: Ty::Int,
            },
        );
        let exports = ModuleExports::from_schemes(schemes);
        let mut budget = 10_000;
        let mut degraded = false;
        let extracted = unifier
            .extract_session_module_exports(&exports, &mut budget, &span, 0, &mut degraded)
            .expect("module with ok_int must extract");
        assert!(
            extracted.schemes.contains_key("ok_int"),
            "closed-safe primitive field must be preserved in SessionModuleSchemes"
        );
        assert!(
            !extracted.schemes.contains_key("bad_prim"),
            "non-closed-safe primitive field must not be persisted verbatim"
        );
        assert!(
            degraded,
            "omitting any non-closed-safe field must mark module exports degraded fail-closed"
        );
    }

    #[test]
    fn r10_c1_sync_and_export_rebuild_merged_lacks_and_homogeneous_rows() {
        let src = crate::common::Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut unifier = Unifier::new(&meta);

        // Allocate two generalized field row vars at level 1 with distinct `lacks`
        // and `homogeneous` constraints.
        unifier.arena.level = 1;
        let rv1 = unifier.fresh_field_row_var();
        let rv2 = unifier.fresh_field_row_var();
        let mut lacks1 = BTreeSet::new();
        lacks1.insert("a".to_string());
        unifier.set_row_var(
            rv1,
            RowVarState::UnboundField {
                level: 1,
                homogeneous: None,
                lacks: lacks1,
            },
        );
        let mut lacks2 = BTreeSet::new();
        lacks2.insert("b".to_string());
        unifier.set_row_var(
            rv2,
            RowVarState::UnboundField {
                level: 1,
                homogeneous: Some(Ty::Int),
                lacks: lacks2,
            },
        );
        unifier.arena.level = 0;

        let pair_ty = Ty::Tuple(vec![
            Ty::Record(FieldRow::Var(rv1)),
            Ty::Record(FieldRow::Var(rv2)),
        ]);
        let mut scheme = unifier
            .generalize_checked(&pair_ty, &span)
            .expect("generalize_checked must succeed");
        let pre_sync_scheme = scheme.clone();

        // Simulate unique-impl unification merging `rv1` and `rv2` in the arena after
        // `generalize_checked` captured the pre-unification constraints.
        unifier
            .unify_field_row(&FieldRow::Var(rv1), &FieldRow::Var(rv2), false, &span)
            .expect("unifying rv1 and rv2 must merge lacks and homogeneous state");

        let root_rv = unifier
            .resolve_row_var_id(rv1)
            .expect("unified row var must remain open");
        assert_eq!(unifier.resolve_row_var_id(rv2), Some(root_rv));

        // 1. `sync_scheme_after_resolve` must rebuild BOTH merged `lacks` (`a`, `b`)
        //    and live `homogeneous` (`Int`) from the arena.
        let gen_row_ids = vec![root_rv];
        let gen_row_set: HashSet<RowVarId> = gen_row_ids.iter().copied().collect();
        unifier
            .sync_scheme_after_resolve(
                &mut scheme,
                &[],
                &HashSet::new(),
                &gen_row_ids,
                &gen_row_set,
                &span,
            )
            .expect("sync_scheme_after_resolve must succeed");
        assert_eq!(scheme.homogeneous_rows, vec![(root_rv, Ty::Int)]);
        let mut expected_lacks = BTreeSet::new();
        expected_lacks.insert("a".to_string());
        expected_lacks.insert("b".to_string());
        assert_eq!(scheme.lacks_rows, vec![(root_rv, expected_lacks.clone())]);

        // 2. `resolve_scheme_for_export` on the pre-sync scheme must also read live
        //    merged `homogeneous` and `lacks` state from the arena without dropping `b`.
        let mut export_budget = MAX_RESOLVE_NODES;
        let exported = unifier
            .resolve_scheme_for_export(&pre_sync_scheme, &mut export_budget, &span)
            .expect("resolve_scheme_for_export must succeed");
        assert_eq!(exported.homogeneous_rows, vec![(root_rv, Ty::Int)]);
        assert_eq!(exported.lacks_rows, vec![(root_rv, expected_lacks)]);
    }

    #[test]
    fn r10_l1_l2_l4_import_bound_check_deterministic_hover_and_eff_budget() {
        let src = crate::common::Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut unifier = Unifier::new(&meta);

        // R10-L1: `import_scheme_with_ctx` must fail closed if a trait bound references
        // a quantified type variable that is absent from `ext.ty` (and therefore not in
        // `scheme.ty_vars` after `generalize_unbounded`).
        let phantom_scheme = Scheme {
            ty_vars: vec![(TyVarId(0), VarKind::Any)],
            row_vars: Vec::new(),
            homogeneous_rows: Vec::new(),
            lacks_rows: Vec::new(),
            record_constraints: Vec::new(),
            trait_bounds: vec![crate::common::TraitBound {
                trait_name: "Show".to_string(),
                ty_vars: vec![TyVarId(0)],
                eff_var: None,
                eq_sig_filter: crate::common::EqSigFilter::Any,
            }],
            escape_sink_ty_vars: Vec::new(),
            escape_sink_row_vars: Vec::new(),
            dynamic_record_rows: Vec::new(),
            ty: Ty::Int,
        };
        let mut import_ctx = ModuleImportCtx::default();
        let l1_err = unifier
            .import_scheme_with_ctx(&phantom_scheme, &mut import_ctx, &span)
            .expect_err("R10-L1: phantom trait bound variable must fail closed on import");
        assert!(
            l1_err.reason().contains("not generalized"),
            "R10-L1: unexpected error reason: {}",
            l1_err.reason()
        );

        // R10-L2: `display_module_record_ty` must truncate deterministically in
        // sorted key order regardless of `HashMap` iteration order.
        let mut schemes = HashMap::new();
        for name in ["zeta", "alpha", "mu", "beta", "omega"] {
            schemes.insert(name.to_string(), Scheme::mono(Ty::Int));
        }
        let exports = ModuleExports::from_schemes(schemes);
        let mut hover_budget = 2usize;
        let truncated = unifier.display_module_record_ty(&exports, 0, &mut hover_budget);
        let Ty::Record(row) = truncated else {
            panic!("R10-L2: expected Ty::Record, got: {:?}", truncated);
        };
        let (fields, _) = row.flatten();
        let keys: Vec<&str> = fields.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            vec!["alpha", "beta"],
            "R10-L2: hover truncation must pick lexicographically first fields deterministically"
        );

        // R10-L4: `instantiated_bound_effect` must fail closed immediately when
        // `unify_steps` is already at `MAX_UNIFY_STEPS`.
        let ev = unifier.fresh_effect_row_var();
        let bound = crate::common::TraitBound {
            trait_name: "Render".to_string(),
            ty_vars: Vec::new(),
            eff_var: Some(ev),
            eq_sig_filter: crate::common::EqSigFilter::Any,
        };
        unifier.limits.unify_steps = MAX_UNIFY_STEPS;
        let l4_err = unifier
            .instantiated_bound_effect(&bound, &HashMap::new(), &span)
            .expect_err("R10-L4: exhausted unify_steps must fail closed before substituting effect row");
        assert!(
            l4_err.reason().contains("complexity limit"),
            "R10-L4: unexpected error reason: {}",
            l4_err.reason()
        );
    }

    #[test]
    fn audit_r8_trail_mark_restores_decl_scope_state() {
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Case 1: Root block starts with depth 0, scope_id 0, in_root_block = true.
        assert_eq!(u.scopes.decl_scope_depth, 0);
        assert_eq!(u.scopes.decl_scope_id, 0);
        assert!(u.effects.in_root_block);

        let root_mark = u.begin_trail();
        let _leaked_inner = u.push_decl_scope();
        assert_eq!(u.scopes.decl_scope_depth, 1);
        assert_ne!(u.scopes.decl_scope_id, 0);
        assert!(!u.effects.in_root_block);

        u.rollback_trail(root_mark);
        assert_eq!(
            u.scopes.decl_scope_depth, 0,
            "R8-B-LOW-1: rollback_trail must restore decl_scope_depth"
        );
        assert_eq!(
            u.scopes.decl_scope_id, 0,
            "R8-B-LOW-1: rollback_trail must restore decl_scope_id"
        );
        assert!(
            u.effects.in_root_block,
            "R8-B-LOW-1: rollback_trail must restore in_root_block"
        );
        assert!(
            u.scopes.decl_undo_stack.is_empty(),
            "R8-B-LOW-1: restored root depth 0 must allow decl_undo_stack to clear"
        );

        // Case 2: Nested inside an outer decl scope with undo entries; rolling back
        // a speculative trail must restore the outer scope depth/id and preserve
        // outer undo entries.
        let outer_scope = u.push_decl_scope();
        let outer_depth = u.scopes.decl_scope_depth;
        let outer_id = u.scopes.decl_scope_id;
        u.insert_scoped_effect_alias("OuterAlias".to_string(), Vec::new());
        let undo_before = u.scopes.decl_undo_stack.len();

        let nested_mark = u.begin_trail();
        let _spec_inner = u.push_decl_scope();
        u.insert_scoped_effect_alias("SpecAlias".to_string(), Vec::new());
        u.rollback_trail(nested_mark);

        assert_eq!(u.scopes.decl_scope_depth, outer_depth);
        assert_eq!(u.scopes.decl_scope_id, outer_id);
        assert!(!u.effects.in_root_block);
        assert_eq!(u.scopes.decl_undo_stack.len(), undo_before);
        assert!(u.effects.effect_aliases.contains_key("OuterAlias"));
        assert!(!u.effects.effect_aliases.contains_key("SpecAlias"));

        u.finish_pop_decl_scope_state(&outer_scope);
        u.replay_decl_undo_to(outer_scope.undo_len);
    }
}
