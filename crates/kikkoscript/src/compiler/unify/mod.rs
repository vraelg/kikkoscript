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
        Spanned,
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
mod decls;
mod hybrid;
mod infer;
mod infer_effects;
mod interface_bridge;
mod solve;
mod traits;

pub(crate) use interface_bridge::{ExternalCheckOptions, ExternalDep, ExtractModuleSpec};
pub use traits::{ConstraintEffect, ContractKind, DictAccess, DictExpr, TraitPlan};

use traits::{
    ActiveSelfImpl, DeferredSmartMatch, GivenDict, ImplDef, ModuleTraitExports, TraitDef,
    WantedConstraint,
};

use crate::construct::tree::Pattern;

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
    fn walk_field(
        row: &FieldRow,
        field_rvs: &mut HashSet<RowVarId>,
        eff_rvs: &mut HashSet<RowVarId>,
    ) {
        match row {
            FieldRow::Empty => {}
            FieldRow::Var(rv) => {
                field_rvs.insert(*rv);
            }
            FieldRow::Extend { ty, tail, .. } => {
                collect_scheme_row_var_kinds(ty, field_rvs, eff_rvs);
                walk_field(tail, field_rvs, eff_rvs);
            }
        }
    }
    fn walk_eff(row: &EffectRow, eff_rvs: &mut HashSet<RowVarId>) {
        match row {
            EffectRow::Empty => {}
            EffectRow::Var(rv) => {
                eff_rvs.insert(*rv);
            }
            EffectRow::Extend { tail, .. } => walk_eff(tail, eff_rvs),
        }
    }
    match ty {
        Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
            for x in xs {
                collect_scheme_row_var_kinds(x, field_rvs, eff_rvs);
            }
        }
        Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => {
            collect_scheme_row_var_kinds(e, field_rvs, eff_rvs);
        }
        Ty::Map(k, v) => {
            collect_scheme_row_var_kinds(k, field_rvs, eff_rvs);
            collect_scheme_row_var_kinds(v, field_rvs, eff_rvs);
        }
        Ty::Function { arg, ret, effect } => {
            collect_scheme_row_var_kinds(arg, field_rvs, eff_rvs);
            collect_scheme_row_var_kinds(ret, field_rvs, eff_rvs);
            walk_eff(effect, eff_rvs);
        }
        Ty::EffectHandle { arg, ret, .. } => {
            collect_scheme_row_var_kinds(arg, field_rvs, eff_rvs);
            collect_scheme_row_var_kinds(ret, field_rvs, eff_rvs);
        }
        Ty::Record(row) | Ty::Variant(row) => walk_field(row, field_rvs, eff_rvs),
        _ => {}
    }
}

/// Arbitrary-depth static export table for a statically known module binding
/// (inline `mod do ... end`, file module, `HostModule`, or separately compiled
/// [`ModuleInterface`](crate::compiler::interface::ModuleInterface)).
#[derive(Debug, Clone, Default)]
struct ModuleExports {
    pub schemes: HashMap<String, Scheme>,
    pub traits: ModuleTraitExports,
    pub nested: HashMap<String, ModuleExports>,
    pub is_pure_init: bool,
    /// `true` exclusively for inline `mod do ... end` blocks without `@pub`
    /// whose locally declared types/contracts are exposed to the immediately
    /// enclosing lexical scope upon assignment (`m = mod do ... end`).
    pub expose_types_to_outer: bool,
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
}

#[derive(Debug, Clone)]
struct AdtDef {
    name: String,
    qualified_name: String,
    param_count: usize,
    constructors: BTreeMap<String, Option<PortableTypeExpr>>,
    ctor_order: Vec<String>,
    is_opaque: bool,
    sealed: bool,
}

#[derive(Debug, Clone)]
struct RecordDef {
    name: String,
    qualified_name: String,
    param_count: usize,
    fields: Vec<(String, PortableTypeExpr)>,
    is_opaque: bool,
    sealed: bool,
    contract: Option<(DictAccess, String)>,
}

#[derive(Debug, Clone)]
enum TypeDef {
    Adt(AdtDef),
    Record(RecordDef),
    Alias {
        name: String,
        qualified_name: String,
        param_count: usize,
        target: PortableTypeExpr,
        is_opaque: bool,
        sealed: bool,
    },
    Contract {
        name: String,
        qualified_name: String,
        param_count: usize,
        base: PortableTypeExpr,
        is_opaque: bool,
        sealed: bool,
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
const MAX_RESOLVE_NODES: usize = 20_000;
/// Hard cumulative node-expansion budget for surface `TypeExpr` lowering
/// (`resolve_type_expr`), stopping exponential type-alias DAGs (`T1 -> (T0, T0, T0, T0)`).
pub(super) const MAX_TYPE_EXPR_NODES: usize = 50_000;
/// Maximum nested speculative backtracking depth when checking against explicit
/// Hybrid B unions (`A | B`), eliminating exponential `O(2^N)` compile-time DoS.
pub(super) const MAX_HYBRID_BACKTRACK_DEPTH: usize = 12;
/// Maximum recursion depth for `Unifier::check_subtype`.
pub(super) const MAX_HYBRID_SUBTYPE_DEPTH: usize = 128;
/// Maximum recursion depth for `Unifier::check_expr`.
pub(super) const MAX_HYBRID_CHECK_DEPTH: usize = 128;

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
    wanted_top_len: usize,
    smartmatch_top_len: usize,
    smartmatch_sites_trail_len: usize,
    closed_eff_cands_len: usize,
    decl_undo_len: usize,
    impls_len: usize,
    level: usize,
}

/// Isolated snapshot of per-site elaboration maps in [`TraitPlan`], used to
/// keep failed speculative probes and Castagna intersection arms from leaking
/// or silently overwriting each other's static dispatch sites.
#[derive(Debug, Clone, Default)]
pub(super) struct TraitPlanSitesSnapshot {
    pub method_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), (String, DictExpr)>,
    pub field_method_sites: HashMap<crate::common::SpanKey, (String, DictExpr)>,
    pub call_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), Vec<DictExpr>>,
    pub field_call_sites: HashMap<crate::common::SpanKey, Vec<DictExpr>>,
    pub fn_dict_params: HashMap<UniqueSymbol, Vec<UniqueSymbol>>,
    pub impl_info: HashMap<UniqueSymbol, traits::ImplElabInfo>,
    pub contract_defs: HashMap<UniqueSymbol, traits::ContractKind>,
    pub contract_ascribe_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    pub contract_assign_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    pub contract_ctor_arg_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    pub contract_ctor_fn_sites:
        HashMap<crate::common::SpanKey, (String, Vec<(String, DictAccess)>)>,
    pub contract_return_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    pub contract_param_checks: HashMap<UniqueSymbol, Vec<(String, DictAccess)>>,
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
    SkolemField { name: String },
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
    hybrid_backtrack_depth: usize,
    hybrid_subtype_depth: usize,
    hybrid_check_depth: usize,
    /// Guard depth for transparent `type` alias expansion to catch cyclic aliases.
    alias_depth: usize,
    /// Cumulative node budget for `resolve_type_expr` to prevent exponential alias DAG OOM.
    resolve_type_budget: usize,
    /// When `true` (exclusively while resolving `impl Trait for Target`), lower
    /// `{ field :: T, .. }` to structural `Ty::Record(FieldRow::from_fields(..., Some(rv)))`
    /// instead of a `HasFields`-constrained type variable.
    resolve_open_record_as_row: bool,
}

impl Default for CheckLimits {
    fn default() -> Self {
        CheckLimits {
            unify_steps: 0,
            hybrid_backtrack_depth: 0,
            hybrid_subtype_depth: 0,
            hybrid_check_depth: 0,
            alias_depth: 0,
            resolve_type_budget: MAX_TYPE_EXPR_NODES,
            resolve_open_record_as_row: false,
        }
    }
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
    effect_tag_handles: HashMap<EffectTag, (Ty, Ty, crate::common::Span)>,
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
    /// Structural effect groups / aliases (`effect Net-IO = (Tcp-Open, ...)`).
    effect_aliases: HashMap<String, Vec<EffectTag>>,
    /// Stack of generative `EffectTag`s owned by each active non-root block scope,
    /// used to reject closure-private local effects that escape without their handle.
    effect_scope_stack: Vec<Vec<EffectTag>>,
    /// `true` when entering the top-level program block or a `mod { ... }` root block.
    in_root_block: bool,
}

impl Default for EffectCtx {
    fn default() -> Self {
        EffectCtx {
            next_effect_id: 100,
            module_id: None,
            local_effect_counter: 0,
            effect_tag_handles: HashMap::new(),
            strict_effect_match: false,
            closed_eff_candidates: None,
            effect_tags_by_name: HashMap::new(),
            poly_effect_schemes: HashMap::new(),
            skolem_levels: HashMap::new(),
            effect_aliases: HashMap::new(),
            effect_scope_stack: Vec::new(),
            in_root_block: true,
        }
    }
}

/// Undo entry restoring lexical declaration tables (`trait_defs`, `type_defs`,
/// `canonical_type_defs`, `ctor_to_adt`, `effect_aliases`, `effect_tags_by_name`)
/// when leaving a nested scope or rolling back a speculative trail.
#[derive(Debug, Clone)]
enum DeclUndoEntry {
    TraitDef(String, Option<TraitDef>),
    TypeDef(String, Option<TypeDef>),
    CanonicalTypeDef(String, Option<TypeDef>),
    CtorToAdt(String, Option<String>),
    EffectAlias(String, Option<Vec<EffectTag>>),
    EffectTagByName(String, Option<EffectTag>),
}

/// Checkpoint saved when entering a nested lexical declaration scope.
#[derive(Debug, Clone, Copy)]
pub(in crate::compiler::unify) struct DeclScopeMark {
    undo_len: usize,
    impls_len: usize,
    wanted_len: usize,
    sm_len: usize,
    prev_scope_id: usize,
}

/// Lexical value/module/type environments, prelude authentication anchors, and
/// scoped type-annotation bindings.
#[derive(Debug, Clone)]
struct TypeEnv {
    /// Lexical type environment mapping hoisted `UniqueSymbol`s to polymorphic schemes.
    env: HashMap<UniqueSymbol, Scheme>,
    /// Arbitrary-depth static export tables (schemes, traits, impls, types,
    /// contracts, and nested submodules) for statically known module bindings.
    modules: HashMap<UniqueSymbol, ModuleExports>,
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
    /// Symbols explicitly declared mutable with `mut` (never generalized).
    mutable_symbols: HashSet<UniqueSymbol>,
    /// Human-readable source names for diagnostics.
    symbol_names: HashMap<UniqueSymbol, String>,
    /// Scoped type-variable bindings for inline annotations (e.g. `(x: a) -> x: a`).
    ann_var_scopes: Vec<HashMap<SharedSymbol, Ty>>,
    /// Scoped effect-row variable bindings for inline annotations (e.g. `(a -> b / e, [a]) -> [b] / e`).
    ann_eff_scopes: Vec<HashMap<SharedSymbol, RowVarId>>,
    /// Named algebraic data types and transparent type aliases declared via `type`
    /// keyed by lexical binding name in the active scope.
    type_defs: HashMap<String, TypeDef>,
    /// Deterministic provenance-qualified registry of every nominal `TypeDef`
    /// declared or imported during compilation (`qualified_name -> TypeDef`).
    canonical_type_defs: BTreeMap<String, TypeDef>,
    /// Provenance prefix stamped onto newly declared nominal types in the
    /// current module (`""` for built-in `prelude`/`std.*`, hex `ModuleId` for
    /// user file modules, `"root"` or `"<parent>.m<idx>"` for inline modules).
    module_provenance_prefix: String,
    /// Monotonic counter generating distinct provenance tags for inline `mod` blocks.
    next_local_mod_id: usize,
    /// Stack of type names declared inside each active `mod do ... end` body so
    /// opaque sealing and private-type restoration remain exact even when a
    /// module shadows a prelude or outer-scope type name (`Option`, `Result`, etc.).
    local_declared_types_stack: Vec<HashSet<String>>,
    /// Stack of trait names declared inside each active `mod do ... end` body so
    /// shadowed or renamed `@pub` traits are exported accurately.
    local_declared_traits_stack: Vec<HashSet<String>>,
    /// Reverse index from ADT constructor name (`"Leaf"`) to owning ADT (`"Tree"`).
    ctor_to_adt: HashMap<String, String>,
    /// Tracks boundary contracts attached to `mut` bindings so later `x := ...`
    /// mutations enforce the same contract as the initial declaration.
    mut_sym_contracts: HashMap<UniqueSymbol, Vec<(String, DictAccess)>>,
    /// Active nested lexical declaration scope depth (`0` at program/module root).
    decl_scope_depth: usize,
    /// Unique monotonic identifier of the active nested declaration scope (`0` at root).
    decl_scope_id: usize,
    /// Counter generating fresh `decl_scope_id`s so sibling nested scopes never
    /// collide on nominal type provenance.
    next_decl_scope_id: usize,
    /// Undo log restoring declaration table mutations upon leaving nested scopes
    /// or rolling back speculative trails.
    decl_undo_stack: Vec<DeclUndoEntry>,
}

/// Static trait/impl tables, wanted constraint stacks, and elaboration plan.
#[derive(Debug, Clone)]
struct TraitCtx {
    /// Declared static single-parameter traits keyed by trait name.
    trait_defs: HashMap<String, TraitDef>,
    /// Maps a trait method's `UniqueSymbol` to `(trait_name, method_name)`.
    trait_method_syms: HashMap<UniqueSymbol, (String, String)>,
    /// In-scope static `impl` declarations (ordered lexically).
    impl_defs: Vec<ImplDef>,
    /// Per-module stack capturing `@pub use` re-exported impl dictionaries bound
    /// to local symbols even when the same-origin impl was already imported into
    /// `impl_defs` via a prior non-pub `use` or enclosing scope.
    reexported_impls_stack: Vec<Vec<ImplDef>>,
    /// Local given dictionaries (from constrained `impl`s and `Trait a => ...`).
    given_dicts: Vec<GivenDict>,
    /// Enclosing `impl` blocks allowing zero-allocation direct recursive method calls.
    active_self_impls: Vec<ActiveSelfImpl>,
    /// Stack of unsolved wanted trait constraints per generalization scope.
    wanted_stack: Vec<Vec<WantedConstraint>>,
    /// Stack of deferred `lhs ~~ rhs` constraints aligned 1-to-1 with `wanted_stack`.
    smartmatch_stack: Vec<Vec<DeferredSmartMatch>>,
    /// Undo trail for `trait_plan.smartmatch_sites` mutations during speculative backtracking.
    smartmatch_sites_trail: Vec<(crate::common::SpanKey, Option<DictExpr>)>,
    /// Next unique wanted-constraint ID for `DictExpr::Deferred`.
    next_constraint_id: usize,
    /// Next fresh synthetic `UniqueSymbol` ID for impl-local method bindings.
    next_synthetic_sym: usize,
    /// Output compile-time dictionary elaboration plan consumed by `elaborate.rs`.
    trait_plan: TraitPlan,
}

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
    pub(super) expr_types: HashMap<crate::common::SpanKey, Ty>,
    pub(super) field_resolutions: HashMap<crate::common::SpanKey, RawFieldResolution>,
}

/// Resolution of a `Base::Field(recv, name)` expression recorded by [`Unifier`]
/// for editor/LSP hover and go-to-definition.
#[derive(Debug, Clone)]
pub(crate) enum FieldResolution {
    /// Static module field lookup (`m.export` or `a.b.export`).
    ModuleExport { field: String, scheme: Scheme },
    /// Structural or nominal record field projection (`rec.field`).
    RecordField { field: String, ty: Ty },
}

#[derive(Debug, Clone)]
pub(super) enum RawFieldResolution {
    ModuleExport { field: String, scheme: Scheme },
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
    pub(super) arm_sig: String,
    pub(super) arm_span: Option<crate::common::Span>,
    pub(super) param_name: Option<String>,
    pub(super) active_input: Option<Ty>,
    pub(super) catchall_pat_span: Option<crate::common::Span>,
}

impl Unifier {
    fn new(meta: &HoistMeta) -> Self {
        Unifier {
            arena: InferArena::default(),
            limits: CheckLimits::default(),
            effects: EffectCtx::default(),
            scopes: TypeEnv {
                env: HashMap::new(),
                modules: HashMap::new(),
                std_map_path_fns: HashMap::new(),
                prelude_not_sym: None,
                std_root_sym: None,
                std_map_mod_syms: HashSet::new(),
                mutable_symbols: meta.mutable_symbols.clone(),
                symbol_names: meta.symbol_names.clone(),
                ann_var_scopes: vec![HashMap::new()],
                ann_eff_scopes: vec![HashMap::new()],
                type_defs: HashMap::new(),
                canonical_type_defs: BTreeMap::new(),
                module_provenance_prefix: String::from("root"),
                next_local_mod_id: 0,
                local_declared_types_stack: Vec::new(),
                local_declared_traits_stack: Vec::new(),
                ctor_to_adt: HashMap::new(),
                mut_sym_contracts: HashMap::new(),
                decl_scope_depth: 0,
                decl_scope_id: 0,
                next_decl_scope_id: 0,
                decl_undo_stack: Vec::new(),
            },
            traits: TraitCtx {
                trait_defs: HashMap::new(),
                trait_method_syms: HashMap::new(),
                impl_defs: Vec::new(),
                reexported_impls_stack: Vec::new(),
                given_dicts: Vec::new(),
                active_self_impls: Vec::new(),
                wanted_stack: vec![Vec::new()],
                smartmatch_stack: vec![Vec::new()],
                smartmatch_sites_trail: Vec::new(),
                next_constraint_id: 0,
                next_synthetic_sym: meta.next_unique_id + 1,
                trait_plan: TraitPlan::default(),
            },
            trackers: ElaborateTrackers::default(),
        }
    }

    #[inline]
    fn should_record_decl_undo(&self) -> bool {
        self.scopes.decl_scope_depth > 0 || self.arena.trail_depth > 0
    }

    /// Records a `trait_defs` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_trait_def(
        &mut self,
        name: String,
        def: TraitDef,
    ) {
        let prev = self.traits.trait_defs.insert(name.clone(), def);
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::TraitDef(name, prev));
        }
    }

    /// Records a `type_defs` insertion with automatic undo when inside a nested
    /// lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_type_def(
        &mut self,
        name: String,
        def: TypeDef,
    ) {
        let prev = self.scopes.type_defs.insert(name.clone(), def);
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::TypeDef(name, prev));
        }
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
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::CanonicalTypeDef(qualified_name, prev));
        }
    }

    /// Records a `ctor_to_adt` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_ctor_to_adt(
        &mut self,
        ctor: String,
        adt: String,
    ) {
        let prev = self.scopes.ctor_to_adt.insert(ctor.clone(), adt);
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::CtorToAdt(ctor, prev));
        }
    }

    /// Records an `effect_aliases` insertion with automatic undo when inside a
    /// nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_effect_alias(
        &mut self,
        name: String,
        tags: Vec<EffectTag>,
    ) {
        let prev = self.effects.effect_aliases.insert(name.clone(), tags);
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::EffectAlias(name, prev));
        }
    }

    /// Records an `effect_tags_by_name` insertion with automatic undo when
    /// inside a nested lexical declaration scope or speculative trail.
    pub(in crate::compiler::unify) fn insert_scoped_effect_tag_by_name(
        &mut self,
        name: String,
        tag: EffectTag,
    ) {
        let prev = self.effects.effect_tags_by_name.insert(name.clone(), tag);
        if self.should_record_decl_undo() {
            self.scopes
                .decl_undo_stack
                .push(DeclUndoEntry::EffectTagByName(name, prev));
        }
    }

    /// Enters a nested lexical declaration scope (`lambda`, non-root block,
    /// `if` branch, `match` arm, `handle`, `restart`, `defer`) in O(1) with
    /// zero allocations on the fast path.
    pub(in crate::compiler::unify) fn push_decl_scope(&mut self) -> DeclScopeMark {
        self.scopes.decl_scope_depth += 1;
        let prev_scope_id = self.scopes.decl_scope_id;
        self.scopes.next_decl_scope_id += 1;
        self.scopes.decl_scope_id = self.scopes.next_decl_scope_id;
        DeclScopeMark {
            undo_len: self.scopes.decl_undo_stack.len(),
            impls_len: self.traits.impl_defs.len(),
            wanted_len: self.traits.wanted_stack.last().map_or(0, Vec::len),
            sm_len: self.traits.smartmatch_stack.last().map_or(0, Vec::len),
            prev_scope_id,
        }
    }

    fn replay_decl_undo_to(&mut self, target_len: usize) {
        while self.scopes.decl_undo_stack.len() > target_len {
            if let Some(entry) = self.scopes.decl_undo_stack.pop() {
                match entry {
                    DeclUndoEntry::TraitDef(k, prev) => match prev {
                        Some(v) => {
                            self.traits.trait_defs.insert(k, v);
                        }
                        None => {
                            self.traits.trait_defs.remove(&k);
                        }
                    },
                    DeclUndoEntry::TypeDef(k, prev) => match prev {
                        Some(v) => {
                            self.scopes.type_defs.insert(k, v);
                        }
                        None => {
                            self.scopes.type_defs.remove(&k);
                        }
                    },
                    DeclUndoEntry::CanonicalTypeDef(k, prev) => match prev {
                        Some(v) => {
                            self.scopes.canonical_type_defs.insert(k, v);
                        }
                        None => {
                            self.scopes.canonical_type_defs.remove(&k);
                        }
                    },
                    DeclUndoEntry::CtorToAdt(k, prev) => match prev {
                        Some(v) => {
                            self.scopes.ctor_to_adt.insert(k, v);
                        }
                        None => {
                            self.scopes.ctor_to_adt.remove(&k);
                        }
                    },
                    DeclUndoEntry::EffectAlias(k, prev) => match prev {
                        Some(v) => {
                            self.effects.effect_aliases.insert(k, v);
                        }
                        None => {
                            self.effects.effect_aliases.remove(&k);
                        }
                    },
                    DeclUndoEntry::EffectTagByName(k, prev) => match prev {
                        Some(v) => {
                            self.effects.effect_tags_by_name.insert(k, v);
                        }
                        None => {
                            self.effects.effect_tags_by_name.remove(&k);
                        }
                    },
                }
            }
        }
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
    ) -> Result<(), Syntax> {
        self.scopes.decl_scope_depth = self.scopes.decl_scope_depth.saturating_sub(1);
        self.scopes.decl_scope_id = mark.prev_scope_id;
        let has_undo = self.scopes.decl_undo_stack.len() > mark.undo_len;
        let has_impls = self.traits.impl_defs.len() > mark.impls_len;
        if !has_undo && !has_impls {
            return Ok(());
        }

        let mut resolve_res: Result<(), Syntax> = Ok(());
        if resolve_local {
            let local_trait_names: HashSet<String> = self.scopes.decl_undo_stack[mark.undo_len..]
                .iter()
                .filter_map(|e| match e {
                    DeclUndoEntry::TraitDef(name, _) => Some(name.clone()),
                    _ => None,
                })
                .collect();
            let has_local_trait = !local_trait_names.is_empty();
            if has_impls || has_local_trait {
                resolve_res = (|| {
                    if let Some(top_sm) = self.traits.smartmatch_stack.last_mut() {
                        if top_sm.len() > mark.sm_len {
                            let new_sms = top_sm.split_off(mark.sm_len);
                            let mut extra_wanted = Vec::new();
                            let pending =
                                self.drain_resolved_smartmatches(new_sms, &mut extra_wanted, false)?;
                            if let Some(top_sm) = self.traits.smartmatch_stack.last_mut() {
                                top_sm.extend(pending);
                            }
                            if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                                top_w.extend(extra_wanted);
                            }
                        }
                    }
                    let new_wanted = if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                        if top_w.len() > mark.wanted_len {
                            top_w.split_off(mark.wanted_len)
                        } else {
                            Vec::new()
                        }
                    } else {
                        Vec::new()
                    };
                    if !new_wanted.is_empty() {
                        let _ = self.resolve_wanted_for_scope(
                            new_wanted,
                            None,
                            &[],
                            &[],
                            None,
                            false,
                        )?;
                    }
                    if has_local_trait {
                        if let Some(top_w) = self.traits.wanted_stack.last() {
                            for wc in top_w.get(mark.wanted_len..).unwrap_or(&[]) {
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
                                if let Some(sm) = top_sm.get(mark.sm_len..).and_then(|s| s.first())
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
            }
        }

        self.traits.impl_defs.truncate(mark.impls_len);
        self.replay_decl_undo_to(mark.undo_len);
        resolve_res
    }

    pub(in crate::compiler::unify) fn take_trait_plan_sites(&mut self) -> TraitPlanSitesSnapshot {
        let p = &mut self.traits.trait_plan;
        TraitPlanSitesSnapshot {
            method_sites: core::mem::take(&mut p.method_sites),
            field_method_sites: core::mem::take(&mut p.field_method_sites),
            call_sites: core::mem::take(&mut p.call_sites),
            field_call_sites: core::mem::take(&mut p.field_call_sites),
            fn_dict_params: core::mem::take(&mut p.fn_dict_params),
            impl_info: core::mem::take(&mut p.impl_info),
            contract_defs: core::mem::take(&mut p.contract_defs),
            contract_ascribe_sites: core::mem::take(&mut p.contract_ascribe_sites),
            contract_assign_sites: core::mem::take(&mut p.contract_assign_sites),
            contract_ctor_arg_sites: core::mem::take(&mut p.contract_ctor_arg_sites),
            contract_ctor_fn_sites: core::mem::take(&mut p.contract_ctor_fn_sites),
            contract_return_sites: core::mem::take(&mut p.contract_return_sites),
            contract_param_checks: core::mem::take(&mut p.contract_param_checks),
        }
    }

    pub(in crate::compiler::unify) fn restore_trait_plan_sites(
        &mut self,
        snap: TraitPlanSitesSnapshot,
    ) {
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
        p.contract_ctor_arg_sites = snap.contract_ctor_arg_sites;
        p.contract_ctor_fn_sites = snap.contract_ctor_fn_sites;
        p.contract_return_sites = snap.contract_return_sites;
        p.contract_param_checks = snap.contract_param_checks;
    }

    pub(in crate::compiler::unify) fn merge_trait_plan_sites(
        &mut self,
        additions: TraitPlanSitesSnapshot,
    ) {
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
    }

    /// Runs `f` inside a nested lexical declaration scope, rolling back any
    /// local `trait`, `impl`, `type`, `ctor`, or `effect` alias declarations
    /// on both success and error.
    pub(in crate::compiler::unify) fn with_decl_scope<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, Syntax>,
    ) -> Result<T, Syntax> {
        let mark = self.push_decl_scope();
        match f(self) {
            Ok(val) => {
                self.pop_decl_scope(mark, true)?;
                Ok(val)
            }
            Err(err) => {
                let _ = self.pop_decl_scope(mark, false);
                Err(err)
            }
        }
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
                            scheme: self.resolve_scheme(scheme),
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
        let mut unifier = Unifier::new(meta);

        let root_eff = unifier.fresh_effect_row();
        let target = if !global_tys.is_empty()
            || env_schemes.is_some_and(|(_, m, b)| !m.is_empty() || b.is_some())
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
                                        ModuleExports {
                                            schemes: field_schemes,
                                            ..ModuleExports::default()
                                        },
                                    );
                                }
                            }
                            let scheme = unifier.template_ty_to_scheme(template_ty);
                            unifier.scopes.env.insert(sym, scheme);
                        }
                        if let Some((env_param_name, scheme_map, std_bundle)) = env_schemes {
                            if name == env_param_name
                                && (!scheme_map.is_empty() || std_bundle.is_some())
                            {
                                if !unifier.scopes.env.contains_key(&sym) {
                                    let fresh = unifier.fresh_ty_var(VarKind::Any);
                                    unifier.scopes.env.insert(sym, Scheme::mono(fresh));
                                }
                                if !scheme_map.is_empty() {
                                    let mut import_ctx = ModuleImportCtx::default();
                                    let imported: Vec<(String, Scheme)> = scheme_map
                                        .iter()
                                        .map(|(fname, ext_sch)| {
                                            (
                                                fname.clone(),
                                                unifier.import_scheme_with_ctx(
                                                    ext_sch,
                                                    &mut import_ctx,
                                                ),
                                            )
                                        })
                                        .collect();
                                    unifier
                                        .scopes
                                        .modules
                                        .entry(sym)
                                        .or_default()
                                        .schemes
                                        .extend(imported);
                                }
                                if let Some(bundle) = std_bundle {
                                    let mut std_ctx = Self::new_import_ctx(bundle);
                                    let std_exports = unifier.import_module_interface_exports(
                                        bundle,
                                        Some(sym),
                                        &["std".to_string()],
                                        &mut std_ctx,
                                        None,
                                    );
                                    unifier
                                        .scopes
                                        .modules
                                        .entry(sym)
                                        .or_default()
                                        .nested
                                        .insert("std".to_string(), std_exports);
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

        unifier.arena.level += 1;
        let ty = unifier.infer(target, &root_eff)?;
        unifier.arena.level -= 1;

        let (mut top_wanted, top_smartmatches) = unifier.pop_wanted_frame();
        unifier.finalize_top_level_smartmatches(top_smartmatches, &mut top_wanted)?;
        unifier.verify_residual_host_effects(&root_eff, host_effect_sigs)?;
        unifier.improve_wanted_slice(&top_wanted)?;
        let scheme = unifier.generalize_checked(&ty, &target.span)?;
        let _ = unifier.resolve_wanted_for_scope(top_wanted, None, &[], &[], None, true)?;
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
        let float_spans = unifier.collect_decimal_float_spans();
        unifier.traits.trait_plan.field_slots = unifier.collect_field_slots();
        let resolved_eff = unifier.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        Ok((
            InferredType { scheme, effects },
            float_spans,
            unifier.traits.trait_plan,
            unifier.traits.next_synthetic_sym,
        ))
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

    /// Resolves every binding currently in `self.scopes.env` to a clean, display-ready
    /// [`Scheme`] for editor hover and symbol inspection.
    pub(crate) fn resolved_env(&self) -> HashMap<UniqueSymbol, Scheme> {
        self.scopes.env
            .iter()
            .map(|(&sym, sch)| (sym, self.resolve_scheme(sch)))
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
            let (mut top_wanted, top_smartmatches) = unifier.pop_wanted_frame();
            unifier.finalize_top_level_smartmatches(top_smartmatches, &mut top_wanted)?;
            unifier.improve_wanted_slice(&top_wanted)?;
            let scheme = unifier.generalize_checked(&ty, &sst.span)?;
            let _ = unifier.resolve_wanted_for_scope(top_wanted, None, &[], &[], None, true)?;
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
    ) -> Scheme {
        self.arena.level += 1;
        let mut ty_map: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &ext.ty_vars {
            ty_map.insert(id, self.fresh_ty_var(kind));
        }
        let mut field_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let mut eff_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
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
        let imported_bounds: Vec<crate::common::TraitBound> = ext
            .trait_bounds
            .iter()
            .filter_map(|bound| {
                let mut remapped_vars = Vec::with_capacity(bound.ty_vars.len());
                for &v in &bound.ty_vars {
                    let Ty::Var(fresh_v) = ty_map.get(&v).cloned()? else {
                        return None;
                    };
                    remapped_vars.push(fresh_v);
                }
                let remapped_eff = bound.eff_var.map(|ev| {
                    *eff_row_map
                        .entry(ev)
                        .or_insert_with(|| self.fresh_effect_row_var())
                });
                Some(crate::common::TraitBound {
                    trait_name: bound.trait_name.clone(),
                    ty_vars: remapped_vars,
                    eff_var: remapped_eff,
                })
            })
            .collect();
        self.arena.level -= 1;
        let mut scheme = self.generalize_unbounded(&instantiated);
        for bound in &imported_bounds {
            if let Some(ev) = bound.eff_var {
                if !scheme.row_vars.contains(&ev) {
                    scheme.row_vars.push(ev);
                }
            }
        }
        scheme.trait_bounds = imported_bounds;
        scheme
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
        let outer_level = self.arena.level.saturating_sub(1);
        let lacks = ctx.free_lacks_rows.get(&id).cloned().unwrap_or_default();
        let fresh_id = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::UnboundField {
            level: outer_level,
            homogeneous: None,
            lacks: lacks.clone(),
        });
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
        match row {
            FieldRow::Empty => FieldRow::Empty,
            FieldRow::Var(id) => {
                if let Some(&mapped) = field_row_map.get(id) {
                    FieldRow::Var(mapped)
                } else {
                    FieldRow::Var(self.alloc_free_field_row_var(
                        *id,
                        ty_map,
                        field_row_map,
                        eff_row_map,
                        ctx,
                    ))
                }
            }
            FieldRow::Extend { label, ty, tail } => FieldRow::Extend {
                label: label.clone(),
                ty: Box::new(self.refresh_scheme_ty(ty, ty_map, field_row_map, eff_row_map, ctx)),
                tail: Box::new(self.refresh_scheme_field_row(
                    tail,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                    ctx,
                )),
            },
        }
    }

    fn refresh_scheme_effect_row(
        &mut self,
        row: &EffectRow,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
        ctx: &mut ModuleImportCtx,
    ) -> EffectRow {
        match row {
            EffectRow::Empty => EffectRow::Empty,
            EffectRow::Var(id) => {
                if let Some(&mapped) = eff_row_map.get(id) {
                    EffectRow::Var(mapped)
                } else {
                    EffectRow::Var(self.alloc_free_eff_row_var(*id, ctx))
                }
            }
            EffectRow::Extend { tag, tail } => EffectRow::Extend {
                tag: tag.clone(),
                tail: Box::new(self.refresh_scheme_effect_row(tail, eff_row_map, ctx)),
            },
        }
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
        match row {
            FieldRow::Empty => FieldRow::Empty,
            FieldRow::Var(RowVarId(0)) => FieldRow::Var(self.fresh_field_row_var()),
            FieldRow::Var(id) => {
                let fresh = *field_row_map
                    .entry(*id)
                    .or_insert_with(|| self.fresh_field_row_var());
                FieldRow::Var(fresh)
            }
            FieldRow::Extend { label, ty, tail } => FieldRow::Extend {
                label: label.clone(),
                ty: Box::new(self.refresh_template_ty(ty, ty_map, field_row_map, eff_row_map)),
                tail: Box::new(self.refresh_template_field_row(
                    tail,
                    ty_map,
                    field_row_map,
                    eff_row_map,
                )),
            },
        }
    }

    fn refresh_template_effect_row(
        &mut self,
        row: &EffectRow,
        eff_row_map: &mut HashMap<RowVarId, RowVarId>,
    ) -> EffectRow {
        match row {
            EffectRow::Empty => EffectRow::Empty,
            EffectRow::Var(RowVarId(0)) => self.fresh_effect_row(),
            EffectRow::Var(id) => {
                let fresh = *eff_row_map
                    .entry(*id)
                    .or_insert_with(|| match self.fresh_effect_row() {
                        EffectRow::Var(v) => v,
                        _ => unreachable!(),
                    });
                EffectRow::Var(fresh)
            }
            EffectRow::Extend { tag, tail } => EffectRow::Extend {
                tag: tag.clone(),
                tail: Box::new(self.refresh_template_effect_row(tail, eff_row_map)),
            },
        }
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
                if self.scopes.canonical_type_defs.contains_key("Option") {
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
                if self.scopes.canonical_type_defs.contains_key("Result") {
                    Ty::Named(name.clone(), vec![ok, err])
                } else {
                    let mut variants = BTreeMap::new();
                    variants.insert(String::from("Ok"), ok);
                    variants.insert(String::from("Err"), err);
                    Ty::Variant(FieldRow::from_fields(
                        variants,
                        Some(self.fresh_field_row_var()),
                    ))
                }
            }
            Ty::Named(name, args) if name == "Tcp-Read" && args.is_empty() => {
                if self.scopes.canonical_type_defs.contains_key("Tcp-Read") {
                    Ty::Named(name.clone(), Vec::new())
                } else {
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
        self.clamp_record_constraint_at(id, level);
        Ty::Var(id)
    }

    pub(super) fn record_constraint_of(&self, id: TyVarId) -> Option<&RecordConstraint> {
        match &self.arena.ty_vars[id.0] {
            TyVarState::Unbound {
                record: Some(rc), ..
            } => Some(rc.as_ref()),
            _ => None,
        }
    }

    pub(super) fn clamp_record_constraint_at(&mut self, id: TyVarId, max_level: usize) {
        let Some(rc) = self.record_constraint_of(id).cloned() else {
            return;
        };
        let mut visited_ty = HashSet::new();
        visited_ty.insert(id);
        let mut visited_row = HashSet::new();
        let mut budget = MAX_RESOLVE_NODES;
        for fty in rc.fields.values() {
            self.clamp_levels_inner(fty, max_level, &mut visited_ty, &mut visited_row, &mut budget);
        }
        if let Some(ref hom) = rc.homogeneous {
            self.clamp_levels_inner(hom, max_level, &mut visited_ty, &mut visited_row, &mut budget);
        }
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

    /// Returns the name of the first Skolem in `forbidden` reachable from `ty`, if any.
    pub(super) fn find_escaped_skolem(&self, ty: &Ty, forbidden: &HashSet<u64>) -> Option<String> {
        if forbidden.is_empty() {
            return None;
        }
        let mut stack = vec![ty.clone()];
        let mut visited_vars = HashSet::new();
        while let Some(cur) = stack.pop() {
            match self.prune_ty(&cur) {
                Ty::Skolem(id, name) => {
                    if forbidden.contains(&id) {
                        return Some(name);
                    }
                }
                Ty::Var(id) => {
                    if !visited_vars.insert(id) {
                        continue;
                    }
                    if let TyVarState::Unbound {
                        record: Some(rc), ..
                    } = &self.arena.ty_vars[id.0]
                    {
                        stack.extend(rc.fields.values().cloned());
                        if let Some(ref hom) = rc.homogeneous {
                            stack.push(hom.clone());
                        }
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(*e),
                Ty::Map(k, v) => {
                    stack.push(*k);
                    stack.push(*v);
                }
                Ty::Tuple(xs)
                | Ty::Named(_, xs)
                | Ty::Union(xs)
                | Ty::Intersection(xs) => stack.extend(xs),
                Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(*arg);
                    stack.push(*ret);
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, tail) = self.flatten_field_row(&row);
                    stack.extend(fields.into_values());
                    if let Some(rv) = tail {
                        if let Some(hom) = self.field_row_homogeneous(rv) {
                            stack.push(hom);
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn fresh_skolem_field_row(&mut self, name: &str) -> FieldRow {
        let rv = RowVarId(self.arena.row_vars.len());
        self.arena.row_vars.push(RowVarState::SkolemField {
            name: name.to_string(),
        });
        FieldRow::Var(rv)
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

    fn prune_ty(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Var(id) => match &self.arena.ty_vars[id.0] {
                TyVarState::Link(target) => self.prune_ty(target),
                TyVarState::Unbound { .. } => Ty::Var(*id),
            },
            other => other.clone(),
        }
    }

    fn resolve_ty(&self, ty: &Ty) -> Ty {
        let mut budget = MAX_RESOLVE_NODES;
        self.resolve_ty_bounded(ty, &mut budget)
    }

    fn resolve_ty_bounded(&self, ty: &Ty, budget: &mut usize) -> Ty {
        if *budget == 0 {
            return Ty::Named("...".to_string(), Vec::new());
        }
        *budget -= 1;
        match self.prune_ty(ty) {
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
            Ty::Var(id) => Ty::Var(id),
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|e| self.resolve_ty_bounded(e, budget))
                    .collect(),
            ),
            Ty::List(elem) => Ty::List(Box::new(self.resolve_ty_bounded(&elem, budget))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.resolve_ty_bounded(&k, budget)),
                Box::new(self.resolve_ty_bounded(&v, budget)),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(self.resolve_ty_bounded(&elem, budget))),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.resolve_ty_bounded(&arg, budget)),
                ret: Box::new(self.resolve_ty_bounded(&ret, budget)),
                effect: self.resolve_effect_row(&effect),
            },
            Ty::Record(row) => Ty::Record(self.resolve_field_row_bounded(&row, budget)),
            Ty::Variant(row) => Ty::Variant(self.resolve_field_row_bounded(&row, budget)),
            Ty::Named(name, args) => Ty::Named(
                name,
                args.iter()
                    .map(|a| self.resolve_ty_bounded(a, budget))
                    .collect(),
            ),
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag,
                arg: Box::new(self.resolve_ty_bounded(&arg, budget)),
                ret: Box::new(self.resolve_ty_bounded(&ret, budget)),
            },
            Ty::Skolem(id, name) => Ty::Skolem(id, name),
            Ty::Union(members) => Ty::union(
                members
                    .iter()
                    .map(|m| self.resolve_ty_bounded(m, budget))
                    .collect(),
            ),
            Ty::Intersection(members) => Ty::intersection(
                members
                    .iter()
                    .map(|m| self.resolve_ty_bounded(m, budget))
                    .collect(),
            ),
            Ty::Neg(inner) => Ty::neg(self.resolve_ty_bounded(&inner, budget)),
            Ty::Never => Ty::Never,
            Ty::Singleton(s) => Ty::Singleton(s),
            other => other,
        }
    }

    fn resolve_field_row_bounded(&self, row: &FieldRow, budget: &mut usize) -> FieldRow {
        let (fields, tail) = self.flatten_field_row(row);
        let resolved_fields = fields
            .into_iter()
            .map(|(k, v)| (k, self.resolve_ty_bounded(&v, budget)))
            .collect();
        FieldRow::from_fields(resolved_fields, tail)
    }

    fn resolve_effect_row(&self, row: &EffectRow) -> EffectRow {
        let (tags, tail) = self.flatten_effect_row(row);
        EffectRow::from_tags(tags, tail)
    }

    fn resolve_record_constraint_bounded(
        &self,
        rc: &RecordConstraint,
        budget: &mut usize,
    ) -> RecordConstraint {
        let fields = rc
            .fields
            .iter()
            .map(|(k, v)| (k.clone(), self.resolve_ty_bounded(v, budget)))
            .collect();
        let homogeneous = rc
            .homogeneous
            .as_ref()
            .map(|h| self.resolve_ty_bounded(h, budget));
        RecordConstraint {
            fields,
            homogeneous,
        }
    }

    fn resolve_record_constraint(&self, rc: &RecordConstraint) -> RecordConstraint {
        let mut budget = MAX_RESOLVE_NODES;
        self.resolve_record_constraint_bounded(rc, &mut budget)
    }

    fn resolve_scheme_inner(&self, scheme: &Scheme, quantify_free_for_display: bool) -> Scheme {
        let ty = self.resolve_ty(&scheme.ty);
        let mut ty_vars = Vec::new();
        let mut seen_ty = HashSet::new();
        for &(id, kind) in &scheme.ty_vars {
            if let Ty::Var(resolved_id) = self.prune_ty(&Ty::Var(id)) {
                if seen_ty.insert(resolved_id) {
                    let final_kind = match self.arena.ty_vars[resolved_id.0] {
                        TyVarState::Unbound { kind: k, .. } => k,
                        _ => kind,
                    };
                    ty_vars.push((resolved_id, final_kind));
                }
            }
        }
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
            if let Ty::Var(resolved_id) = self.prune_ty(&Ty::Var(*id)) {
                if seen_rc.insert(resolved_id) {
                    let effective_rc = match &self.arena.ty_vars[resolved_id.0] {
                        TyVarState::Unbound {
                            record: Some(live_rc),
                            ..
                        } => self.resolve_record_constraint(live_rc),
                        _ => self.resolve_record_constraint(rc),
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
                    record_constraints.push((id, self.resolve_record_constraint(live_rc)));
                }
            }
        }
        let resolve_row_var = |rv: RowVarId| -> Option<RowVarId> {
            match self.arena.row_vars.get(rv.0)? {
                RowVarState::UnboundField { .. }
                | RowVarState::SkolemField { .. }
                | RowVarState::UnboundEffect { .. } => Some(rv),
                RowVarState::LinkField(_) => self.flatten_field_row(&FieldRow::Var(rv)).1,
                RowVarState::LinkEffect(_) => self.flatten_effect_row(&EffectRow::Var(rv)).1,
            }
        };
        let mut row_vars = Vec::new();
        let mut seen_rows = HashSet::new();
        for &rv in &scheme.row_vars {
            if let Some(resolved_rv) = resolve_row_var(rv) {
                if seen_rows.insert(resolved_rv) {
                    row_vars.push(resolved_rv);
                }
            }
        }
        let homogeneous_rows = scheme
            .homogeneous_rows
            .iter()
            .filter_map(|(rv, ety)| Some((resolve_row_var(*rv)?, self.resolve_ty(ety))))
            .collect();
        let lacks_rows = scheme
            .lacks_rows
            .iter()
            .filter_map(|(rv, lacks)| Some((resolve_row_var(*rv)?, lacks.clone())))
            .collect();
        let trait_bounds = scheme
            .trait_bounds
            .iter()
            .filter_map(|bound| {
                let mut resolved_vars = Vec::with_capacity(bound.ty_vars.len());
                for &tv in &bound.ty_vars {
                    match self.prune_ty(&Ty::Var(tv)) {
                        Ty::Var(resolved_id) => resolved_vars.push(resolved_id),
                        _ => return None,
                    }
                }
                let eff_var = bound.eff_var.and_then(|ev| {
                    let (_, tail) = self.flatten_effect_row(&EffectRow::Var(ev));
                    tail
                });
                Some(crate::common::TraitBound {
                    trait_name: bound.trait_name.clone(),
                    ty_vars: resolved_vars,
                    eff_var,
                })
            })
            .collect();
        Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds,
            ty,
        }
    }

    /// Resolves a scheme for human/LSP display (including free constrained
    /// variables in `ty_vars` so constraints print clearly).
    fn resolve_scheme(&self, scheme: &Scheme) -> Scheme {
        self.resolve_scheme_inner(scheme, true)
    }

    /// Resolves a scheme for portable [`ModuleInterface`] export without
    /// promoting unquantified module-shared free variables (such as `mut`
    /// storage or monomorphic `effect` handle parameters) into `ty_vars`.
    fn resolve_scheme_for_export(&self, scheme: &Scheme) -> Scheme {
        self.resolve_scheme_inner(scheme, false)
    }

    fn flatten_field_row(&self, row: &FieldRow) -> (BTreeMap<String, Ty>, Option<RowVarId>) {
        let mut fields = BTreeMap::new();
        let mut cur = row.clone();
        loop {
            match cur {
                FieldRow::Empty => return (fields, None),
                FieldRow::Var(id) => match &self.arena.row_vars[id.0] {
                    RowVarState::LinkField(next) => cur = next.clone(),
                    RowVarState::UnboundField { .. } | RowVarState::SkolemField { .. } => {
                        return (fields, Some(id))
                    }
                    _ => unreachable!("FieldRow variable linked to non-field row"),
                },
                FieldRow::Extend { label, ty, tail } => {
                    fields.entry(label).or_insert(*ty);
                    cur = *tail;
                }
            }
        }
    }

    fn flatten_effect_row(&self, row: &EffectRow) -> (BTreeSet<EffectTag>, Option<RowVarId>) {
        let mut tags = BTreeSet::new();
        let mut cur = row.clone();
        loop {
            match cur {
                EffectRow::Empty => {
                    EffectTag::normalize_set(&mut tags);
                    return (tags, None);
                }
                EffectRow::Var(id) => match &self.arena.row_vars[id.0] {
                    RowVarState::LinkEffect(next) => cur = next.clone(),
                    RowVarState::UnboundEffect { .. } => {
                        EffectTag::normalize_set(&mut tags);
                        return (tags, Some(id));
                    }
                    _ => unreachable!("EffectRow variable linked to non-effect row"),
                },
                EffectRow::Extend { tag, tail } => {
                    tags.insert(tag);
                    cur = *tail;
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
        if *budget == 0 {
            return;
        }
        *budget -= 1;
        match self.prune_ty(ty) {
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
                    if level > min_level_exclusive && !ty_out.iter().any(|(v, _)| *v == id) {
                        ty_out.push((id, kind));
                        if let Some(rc) = record {
                            for fty in rc.fields.values() {
                                self.collect_unbound_vars(
                                    fty,
                                    min_level_exclusive,
                                    ty_out,
                                    row_out,
                                    budget,
                                );
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                self.collect_unbound_vars(
                                    hom,
                                    min_level_exclusive,
                                    ty_out,
                                    row_out,
                                    budget,
                                );
                            }
                        }
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.collect_unbound_vars(e, min_level_exclusive, ty_out, row_out, budget);
                }
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.collect_unbound_vars(&elem, min_level_exclusive, ty_out, row_out, budget);
            }
            Ty::Map(k, v) => {
                self.collect_unbound_vars(&k, min_level_exclusive, ty_out, row_out, budget);
                self.collect_unbound_vars(&v, min_level_exclusive, ty_out, row_out, budget);
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_unbound_vars(&arg, min_level_exclusive, ty_out, row_out, budget);
                self.collect_unbound_vars(&ret, min_level_exclusive, ty_out, row_out, budget);
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if let RowVarState::UnboundEffect { level } = self.arena.row_vars[rv.0] {
                        if level > min_level_exclusive && !row_out.contains(&rv) {
                            row_out.push(rv);
                        }
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.collect_unbound_vars(v, min_level_exclusive, ty_out, row_out, budget);
                }
                if let Some(rv) = tail {
                    if let RowVarState::UnboundField {
                        level,
                        homogeneous,
                        ..
                    } = &self.arena.row_vars[rv.0]
                    {
                        if *level > min_level_exclusive && !row_out.contains(&rv) {
                            row_out.push(rv);
                        }
                        if let Some(elem_ty) = homogeneous {
                            self.collect_unbound_vars(
                                elem_ty,
                                min_level_exclusive,
                                ty_out,
                                row_out,
                                budget,
                            );
                        }
                    }
                }
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.collect_unbound_vars(a, min_level_exclusive, ty_out, row_out, budget);
                }
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.collect_unbound_vars(&arg, min_level_exclusive, ty_out, row_out, budget);
                self.collect_unbound_vars(&ret, min_level_exclusive, ty_out, row_out, budget);
            }
            Ty::Skolem(_, _) | Ty::Never | Ty::Singleton(_) => {}
            Ty::Neg(inner) => {
                self.collect_unbound_vars(&inner, min_level_exclusive, ty_out, row_out, budget);
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in &members {
                    self.collect_unbound_vars(m, min_level_exclusive, ty_out, row_out, budget);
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
                    homogeneous_rows.push((rv, self.resolve_ty(elem_ty)));
                }
                if !lacks.is_empty() {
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
                record_constraints.push((id, self.resolve_record_constraint(rc)));
            }
        }
        Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds: Vec::new(),
            ty: self.resolve_ty(ty),
        }
    }

    /// Records the previous state onto the WAM undo trail when backtracking is
    /// active (`trail_depth > 0`) and updates `ty_vars[id.0]` in `O(1)`.
    #[inline]
    pub(super) fn set_ty_var(&mut self, id: TyVarId, new_state: TyVarState) {
        if self.arena.trail_depth > 0 {
            let old = core::mem::replace(&mut self.arena.ty_vars[id.0], new_state);
            self.arena.ty_trail.push((id.0, old));
        } else {
            self.arena.ty_vars[id.0] = new_state;
        }
    }

    /// Records the previous state onto the WAM undo trail when backtracking is
    /// active (`trail_depth > 0`) and updates `row_vars[id.0]` in `O(1)`.
    #[inline]
    pub(super) fn set_row_var(&mut self, id: RowVarId, new_state: RowVarState) {
        if self.arena.trail_depth > 0 {
            let old = core::mem::replace(&mut self.arena.row_vars[id.0], new_state);
            self.arena.row_trail.push((id.0, old));
        } else {
            self.arena.row_vars[id.0] = new_state;
        }
    }

    /// Lowers an unbound type variable's level to at most `max_level` while
    /// recording the mutation onto the WAM undo trail if active, and recursively
    /// clamping any variables inside an attached [`RecordConstraint`].
    #[inline]
    pub(super) fn lower_ty_var_level(&mut self, id: TyVarId, max_level: usize) {
        let should_lower = match &self.arena.ty_vars[id.0] {
            TyVarState::Unbound { level, .. } => *level > max_level,
            TyVarState::Link(_) => false,
        };
        if !should_lower {
            return;
        }
        let (kind, record) = match self.arena.ty_vars[id.0].clone() {
            TyVarState::Unbound { kind, record, .. } => (kind, record),
            TyVarState::Link(_) => return,
        };
        let has_record = record.is_some();
        self.set_ty_var(
            id,
            TyVarState::Unbound {
                level: max_level,
                kind,
                record,
            },
        );
        if has_record {
            self.clamp_record_constraint_at(id, max_level);
        }
    }

    /// Lowers an unbound row variable's level to at most `max_level` while
    /// recording the mutation onto the WAM undo trail if active.
    #[inline]
    pub(super) fn lower_row_var_level(&mut self, id: RowVarId, max_level: usize) {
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
    }

    pub(super) fn pop_ann_scope(&mut self) {
        self.scopes.ann_var_scopes.pop();
        self.scopes.ann_eff_scopes.pop();
    }

    pub(super) fn begin_trail(&mut self) -> TrailMark {
        self.arena.trail_depth += 1;
        TrailMark {
            ty_trail_len: self.arena.ty_trail.len(),
            row_trail_len: self.arena.row_trail.len(),
            ty_vars_len: self.arena.ty_vars.len(),
            row_vars_len: self.arena.row_vars.len(),
            decimal_lit_vars_len: self.trackers.decimal_lit_vars.len(),
            field_access_sites_len: self.trackers.field_access_sites.len(),
            wanted_top_len: self.traits.wanted_stack.last().map_or(0, Vec::len),
            smartmatch_top_len: self.traits.smartmatch_stack.last().map_or(0, Vec::len),
            smartmatch_sites_trail_len: self.traits.smartmatch_sites_trail.len(),
            closed_eff_cands_len: self
                .effects
                .closed_eff_candidates
                .as_ref()
                .map_or(0, |(_, v)| v.len()),
            decl_undo_len: self.scopes.decl_undo_stack.len(),
            impls_len: self.traits.impl_defs.len(),
            level: self.arena.level,
        }
    }

    pub(super) fn commit_trail(&mut self, _mark: TrailMark) {
        self.arena.trail_depth -= 1;
        if self.arena.trail_depth == 0 {
            self.arena.ty_trail.clear();
            self.arena.row_trail.clear();
            self.traits.smartmatch_sites_trail.clear();
            if self.scopes.decl_scope_depth == 0 {
                self.scopes.decl_undo_stack.clear();
            }
        }
    }

    pub(super) fn rollback_trail(&mut self, mark: TrailMark) {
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
        self.trackers.decimal_lit_vars.truncate(mark.decimal_lit_vars_len);
        self.trackers.field_access_sites.truncate(mark.field_access_sites_len);
        if let Some(top) = self.traits.wanted_stack.last_mut() {
            top.truncate(mark.wanted_top_len);
        }
        if let Some(top) = self.traits.smartmatch_stack.last_mut() {
            top.truncate(mark.smartmatch_top_len);
        }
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
        if let Some((_, ref mut cands)) = self.effects.closed_eff_candidates {
            cands.truncate(mark.closed_eff_cands_len);
        }
        self.traits.impl_defs.truncate(mark.impls_len);
        self.replay_decl_undo_to(mark.decl_undo_len);
        self.arena.level = mark.level;
        self.arena.trail_depth -= 1;
        if self.arena.trail_depth == 0 {
            self.arena.ty_trail.clear();
            self.arena.row_trail.clear();
            self.traits.smartmatch_sites_trail.clear();
            if self.scopes.decl_scope_depth == 0 {
                self.scopes.decl_undo_stack.clear();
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
                    if out.remove(span_key).is_some() {
                        conflicts.insert(*span_key);
                    }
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
        Ok(Scheme {
            ty_vars,
            row_vars,
            homogeneous_rows,
            lacks_rows,
            record_constraints,
            trait_bounds: Vec::new(),
            ty: resolved_ty,
        })
    }

    /// Lowers every unbound variable in `ty` to at most `max_level` (used for
    /// monomorphic `mut` bindings and ML Value Restriction).
    fn clamp_levels(&mut self, ty: &Ty, max_level: usize) {
        let mut visited_ty = HashSet::new();
        let mut visited_row = HashSet::new();
        let mut budget = MAX_RESOLVE_NODES;
        self.clamp_levels_inner(ty, max_level, &mut visited_ty, &mut visited_row, &mut budget);
    }

    /// Clamps every unquantified (free) type/row variable in `scheme` down to
    /// `max_level`, leaving variables explicitly quantified in `scheme.ty_vars`
    /// and `scheme.row_vars` untouched.
    pub(super) fn clamp_scheme_free_levels(&mut self, scheme: &Scheme, max_level: usize) {
        let mut visited_ty: HashSet<TyVarId> = scheme.ty_vars.iter().map(|(id, _)| *id).collect();
        let mut visited_row: HashSet<RowVarId> = scheme.row_vars.iter().copied().collect();
        let mut budget = MAX_RESOLVE_NODES;
        self.clamp_levels_inner(
            &scheme.ty,
            max_level,
            &mut visited_ty,
            &mut visited_row,
            &mut budget,
        );
        for (_, rc) in &scheme.record_constraints {
            for fty in rc.fields.values() {
                self.clamp_levels_inner(
                    fty,
                    max_level,
                    &mut visited_ty,
                    &mut visited_row,
                    &mut budget,
                );
            }
            if let Some(ref hom) = rc.homogeneous {
                self.clamp_levels_inner(
                    hom,
                    max_level,
                    &mut visited_ty,
                    &mut visited_row,
                    &mut budget,
                );
            }
        }
    }

    fn clamp_levels_inner(
        &mut self,
        ty: &Ty,
        max_level: usize,
        visited_ty: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        budget: &mut usize,
    ) {
        if *budget == 0 {
            return;
        }
        *budget -= 1;
        if let Ty::Var(orig_id) = ty {
            if !visited_ty.insert(*orig_id) {
                return;
            }
        }
        match self.prune_ty(ty) {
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
            | Ty::Skolem(_, _) => {}
            Ty::Var(id) => {
                visited_ty.insert(id);
                let rc_opt = match self.arena.ty_vars[id.0].clone() {
                    TyVarState::Unbound {
                        level,
                        kind,
                        record,
                    } => {
                        if level > max_level {
                            self.set_ty_var(
                                id,
                                TyVarState::Unbound {
                                    level: max_level,
                                    kind,
                                    record: record.clone(),
                                },
                            );
                        }
                        record
                    }
                    TyVarState::Link(_) => None,
                };
                if let Some(rc) = rc_opt {
                    for fty in rc.fields.values() {
                        self.clamp_levels_inner(fty, max_level, visited_ty, visited_row, budget);
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        self.clamp_levels_inner(hom, max_level, visited_ty, visited_row, budget);
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.clamp_levels_inner(e, max_level, visited_ty, visited_row, budget);
                }
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.clamp_levels_inner(&elem, max_level, visited_ty, visited_row, budget);
            }
            Ty::Map(k, v) => {
                self.clamp_levels_inner(&k, max_level, visited_ty, visited_row, budget);
                self.clamp_levels_inner(&v, max_level, visited_ty, visited_row, budget);
            }
            Ty::Function { arg, ret, effect } => {
                self.clamp_levels_inner(&arg, max_level, visited_ty, visited_row, budget);
                self.clamp_levels_inner(&ret, max_level, visited_ty, visited_row, budget);
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if visited_row.insert(rv) {
                        self.lower_row_var_level(rv, max_level);
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.clamp_levels_inner(v, max_level, visited_ty, visited_row, budget);
                }
                if let Some(rv) = tail {
                    if visited_row.insert(rv) {
                        self.lower_row_var_level(rv, max_level);
                        let hom_ty = match &self.arena.row_vars[rv.0] {
                            RowVarState::UnboundField { homogeneous, .. } => homogeneous.clone(),
                            _ => None,
                        };
                        if let Some(elem_ty) = hom_ty {
                            self.clamp_levels_inner(
                                &elem_ty,
                                max_level,
                                visited_ty,
                                visited_row,
                                budget,
                            );
                        }
                    }
                }
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.clamp_levels_inner(a, max_level, visited_ty, visited_row, budget);
                }
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.clamp_levels_inner(&arg, max_level, visited_ty, visited_row, budget);
                self.clamp_levels_inner(&ret, max_level, visited_ty, visited_row, budget);
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in &members {
                    self.clamp_levels_inner(m, max_level, visited_ty, visited_row, budget);
                }
            }
            Ty::Neg(inner) => {
                self.clamp_levels_inner(&inner, max_level, visited_ty, visited_row, budget);
            }
            Ty::Never | Ty::Singleton(_) => {}
            _ => {}
        }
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
                    self.set_ty_var(
                        fresh_id,
                        TyVarState::Unbound {
                            level,
                            kind,
                            record: Some(Box::new(RecordConstraint {
                                fields,
                                homogeneous,
                            })),
                        },
                    );
                }
            }
        }
        Ok(())
    }

    fn instantiate(
        &mut self,
        scheme: &Scheme,
        span: &crate::common::Span,
    ) -> Result<Ty, Syntax> {
        if scheme.ty_vars.is_empty() && scheme.row_vars.is_empty() {
            return Ok(scheme.ty.clone());
        }
        let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &scheme.ty_vars {
            ty_subst.insert(id, self.fresh_ty_var(kind));
        }
        let mut row_subst: HashMap<RowVarId, RowVarId> = HashMap::new();
        for &rv in &scheme.row_vars {
            let fresh = match self.arena.row_vars[rv.0] {
                RowVarState::UnboundField { .. }
                | RowVarState::LinkField(_)
                | RowVarState::SkolemField { .. } => self.fresh_field_row_var(),
                RowVarState::UnboundEffect { .. } | RowVarState::LinkEffect(_) => {
                    self.fresh_effect_row_var()
                }
            };
            row_subst.insert(rv, fresh);
        }
        let mut budget = MAX_RESOLVE_NODES;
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
                    self.set_row_var(
                        fresh_rv,
                        RowVarState::UnboundField {
                            level,
                            homogeneous: Some(inst_elem),
                            lacks,
                        },
                    );
                }
            }
        }
        for (rv, lacks) in &scheme.lacks_rows {
            if let Some(&fresh_rv) = row_subst.get(rv) {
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
    }

    fn apply_subst(
        &self,
        ty: &Ty,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
    ) -> Result<Ty, ()> {
        if *budget == 0 {
            return Err(());
        }
        *budget -= 1;
        Ok(match self.prune_ty(ty) {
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
            Ty::Var(id) => ty_subst.get(&id).cloned().unwrap_or(Ty::Var(id)),
            Ty::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in &elems {
                    out.push(self.apply_subst(e, ty_subst, row_subst, budget)?);
                }
                Ty::Tuple(out)
            }
            Ty::List(elem) => {
                Ty::List(Box::new(self.apply_subst(&elem, ty_subst, row_subst, budget)?))
            }
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.apply_subst(&k, ty_subst, row_subst, budget)?),
                Box::new(self.apply_subst(&v, ty_subst, row_subst, budget)?),
            ),
            Ty::Set(elem) => {
                Ty::Set(Box::new(self.apply_subst(&elem, ty_subst, row_subst, budget)?))
            }
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.apply_subst(&arg, ty_subst, row_subst, budget)?),
                ret: Box::new(self.apply_subst(&ret, ty_subst, row_subst, budget)?),
                effect: self.apply_subst_effect_row(&effect, row_subst),
            },
            Ty::Record(row) => Ty::Record(self.apply_subst_field_row(&row, ty_subst, row_subst, budget)?),
            Ty::Variant(row) => Ty::Variant(self.apply_subst_field_row(&row, ty_subst, row_subst, budget)?),
            Ty::Named(name, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in &args {
                    out.push(self.apply_subst(a, ty_subst, row_subst, budget)?);
                }
                Ty::Named(name, out)
            }
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag,
                arg: Box::new(self.apply_subst(&arg, ty_subst, row_subst, budget)?),
                ret: Box::new(self.apply_subst(&ret, ty_subst, row_subst, budget)?),
            },
            Ty::Skolem(id, name) => Ty::Skolem(id, name),
            Ty::Never => Ty::Never,
            Ty::Singleton(s) => Ty::Singleton(s),
            Ty::Neg(inner) => Ty::neg(self.apply_subst(&inner, ty_subst, row_subst, budget)?),
            Ty::Union(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.apply_subst(m, ty_subst, row_subst, budget)?);
                }
                Ty::union(out)
            }
            Ty::Intersection(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.apply_subst(m, ty_subst, row_subst, budget)?);
                }
                Ty::intersection(out)
            }
            other => other,
        })
    }

    fn apply_subst_field_row(
        &self,
        row: &FieldRow,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
        budget: &mut usize,
    ) -> Result<FieldRow, ()> {
        let (fields, tail) = self.flatten_field_row(row);
        let mut mapped_fields = BTreeMap::new();
        for (k, v) in fields {
            mapped_fields.insert(k, self.apply_subst(&v, ty_subst, row_subst, budget)?);
        }
        let mapped_tail = tail.map(|rv| row_subst.get(&rv).copied().unwrap_or(rv));
        Ok(FieldRow::from_fields(mapped_fields, mapped_tail))
    }

    fn apply_subst_effect_row(
        &self,
        row: &EffectRow,
        row_subst: &HashMap<RowVarId, RowVarId>,
    ) -> EffectRow {
        let (tags, tail) = self.flatten_effect_row(row);
        let mapped_tail = tail.map(|rv| row_subst.get(&rv).copied().unwrap_or(rv));
        EffectRow::from_tags(tags, mapped_tail)
    }

}
