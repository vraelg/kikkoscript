//! Static single-parameter traits (`trait` / `impl`) and compile-time
//! dictionary constraint solving for KikkoScript's Hybrid B type system.
//!
//! At runtime every trait dictionary is a plain immutable KikkoScript record
//! of functions (`{ describe: x -> ... }`) — zero new VM opcodes and zero
//! global mutable dispatch tables.

use crate::{
    common::{
        EffectRow, EffectTag, EqSigFilter, FieldRow, RecordConstraint, RowVarId, Scheme, Span,
        Spanned, TraitBound, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        interface::{ModuleId, PortableTypeExpr},
        syntax::Syntax,
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{ImplDecl, TraitDecl, TypeEffectTail, TypeExpr, SST},
    },
};

use super::{
    hybrid::{RepWalkCtx, Variance},
    Unifier,
};

const MAX_IMPL_SEARCH_DEPTH: usize = 16;
const TRAIT_REP_WALK_BUDGET: usize = 4_096;
const FORBIDDEN_IMPL_WALK_BUDGET: usize = 16_384;
const MAX_SINK_SEARCH_STEPS: usize = 4_096;

struct ReduceCtx<'a> {
    gen_set: &'a HashSet<TyVarId>,
    gen_row_set: &'a HashSet<RowVarId>,
    allow_abstract: bool,
    allow_existing_abstract: bool,
    abstracted: &'a mut Vec<(TraitBound, UniqueSymbol)>,
    used_abstracted: bool,
}

/// Maximum number of structural `Eq` dictionary nodes (`TupleEq` / `RecordEq` /
/// non-canonical `ImplApp` entries) allowed in a single synthesized `Eq` tree
/// before failing closed and recommending an explicit `impl Eq`.
const MAX_EQ_DICT_NODES: usize = 1024;

/// Per-query state threaded through structural `Eq` solving to track recursive
/// visit stacks, per-entry cycle back-edges, cumulative `DictExpr` size, and
/// the symmetric [`EqSigFilter`] discriminating canonical vs non-canonical `Eq`.
#[derive(Default)]
struct EqSolveCtx {
    visiting: HashSet<String>,
    cycle_targets: HashSet<String>,
    dict_nodes: usize,
    dict_limit_exceeded: bool,
    eq_sig_filter: EqSigFilter,
}

impl EqSolveCtx {
    #[inline]
    fn charge_dict_nodes(&mut self, n: usize) -> bool {
        self.dict_nodes = self.dict_nodes.saturating_add(n);
        if self.dict_nodes > MAX_EQ_DICT_NODES {
            self.dict_limit_exceeded = true;
            false
        } else {
            true
        }
    }
}

/// Escape-sink propagation level returned by [`Unifier::solve_constraint`] and
/// [`Unifier::solve_constraint_reducing`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SolveSinkKind {
    /// Conclusively resolved to finalized non-sink `impl`s.
    None,
    /// Resolved through an active in-progress self-`impl` or the innermost
    /// `impl`'s own sub-constraint given dictionary: must mark local call-site
    /// variables via `note_wanted_escape_sink` without spuriously marking a
    /// pure recursive/constrained `impl` itself as `has_escape_sink`.
    LocalOnly,
    /// Resolved through a confirmed escape-sink `impl` or an opaque outer given
    /// dictionary: must both mark local call-site variables and propagate
    /// `has_escape_sink` to any enclosing `impl`.
    Full,
}

impl SolveSinkKind {
    #[inline]
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Full, _) | (_, Self::Full) => Self::Full,
            (Self::LocalOnly, _) | (_, Self::LocalOnly) => Self::LocalOnly,
            (Self::None, Self::None) => Self::None,
        }
    }

    #[inline]
    pub(super) fn triggers_local_note(self) -> bool {
        self != Self::None
    }

    #[inline]
    fn propagates_to_impl(self) -> bool {
        self == Self::Full
    }
}

/// How a resolved `impl` dictionary or boundary contract checker is accessed in
/// lexical scope at runtime.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DictAccess {
    /// Local or top-level `impl` dictionary symbol (`__impl_Describe_0`).
    Local(UniqueSymbol),
    /// Exported dictionary or contract checker accessed through an arbitrary-
    /// depth module projection path (`root.seg_0.seg_1...field`).
    ModulePath(UniqueSymbol, Vec<String>),
}

impl DictAccess {
    /// Constructs an access path under `(root, prefix_segs)` ending at `field`.
    pub fn with_prefix(root: UniqueSymbol, prefix_segs: &[String], field: String) -> Self {
        let mut path = Vec::with_capacity(prefix_segs.len() + 1);
        path.extend(prefix_segs.iter().cloned());
        path.push(field);
        DictAccess::ModulePath(root, path)
    }
}

/// Compile-time recipe for constructing a trait dictionary record at runtime.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DictExpr {
    /// Direct reference to an unconstrained `impl` dictionary record.
    ImplRef(DictAccess),
    /// Application of a constrained `impl` dictionary constructor function to
    /// its sub-dictionaries (curried: `((dict_fn sub_0) sub_1)`).
    ImplApp(DictAccess, Vec<DictExpr>),
    /// Exact synthetic parameter symbol of the enclosing constrained function
    /// or constrained `impl` (globally unique so nested constrained scopes
    /// never shadow each other).
    LocalParam(UniqueSymbol),
    /// Direct local symbol reference to a method inside the currently executing
    /// `impl` block (enables cycle-free O(1) self-recursion and mutual method calls).
    SelfImplMethod(UniqueSymbol),
    /// Deferred constraint ID resolved in `TraitPlan::resolved_constraints` once
    /// its enclosing generalization scope finishes solving.
    Deferred(usize),
    /// Canonical built-in structural `Eq` dispatch matching `Opcode::Equal`.
    /// At `==` / `!=` sites, lowers directly to `Opcode::Equal` / `Opcode::NotEqual`
    /// with zero dictionary overhead; when passed as a first-class dictionary,
    /// synthesizes `{ eq = a b -> a == b }`.
    CanonicalEq,
    /// Element-wise structural `Eq` dispatch for a tuple `(T0, ..., Tn)` when at
    /// least one element uses a custom or polymorphic `Eq` dictionary.
    TupleEq(Vec<DictExpr>),
    /// Field-wise structural `Eq` dispatch for a non-opaque nominal or closed
    /// structural record when at least one field uses a custom or polymorphic
    /// `Eq` dictionary.
    RecordEq(Vec<(String, DictExpr)>),
}

/// Elaboration metadata for a single `impl` declaration.
#[derive(Debug, Clone)]
pub struct ImplElabInfo {
    /// Ordered synthetic dictionary parameter symbols (`impl (A a, B b) => ...` -> 2 syms).
    pub param_syms: Vec<UniqueSymbol>,
    /// Ordered `(method_name, synthetic_local_sym)` pairs inside this impl block.
    pub method_syms: Vec<(String, UniqueSymbol)>,
}

/// Whether a boundary contract (`type Name = Base where pred`) is checked via a
/// predicate function (`Base -> Bool`) or a Raku regex (`rx{...}` on `String`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
    Fn,
    Regex,
}

/// Ground scalar base type of a `where` boundary contract that the VM can
/// verify soundly at runtime before re-checking a `:use-value` restart payload.
/// Non-scalar base types (functions, records, opaque records, ADTs, lists,
/// maps, sets, tuples, generics, unions) map to `None` and emit a direct
/// non-restartable `:std/contract-failed` raise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractScalarKind {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Keyword,
    Bytes,
}

impl ContractScalarKind {
    pub fn predicate_builtin(self) -> crate::common::Builtin {
        match self {
            Self::Unit => crate::common::Builtin::IsUnit,
            Self::Int => crate::common::Builtin::IsInt,
            Self::Float => crate::common::Builtin::IsFloat,
            Self::Rat => crate::common::Builtin::IsRat,
            Self::Bool => crate::common::Builtin::IsBool,
            Self::String => crate::common::Builtin::IsString,
            Self::Keyword => crate::common::Builtin::IsKeyword,
            Self::Bytes => crate::common::Builtin::IsBytes,
        }
    }
}

/// One boundary contract check entry recorded by the typechecker for
/// elaboration into runtime verification code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractCheck {
    pub name: String,
    pub qualified_name: String,
    pub access: DictAccess,
    pub scalar_kind: Option<ContractScalarKind>,
}

/// Normalizes a contract check chain so `:use-value` restart eligibility is
/// uniform across the entire chain: unless every entry agrees on the exact
/// same `Some(kind)`, clears `scalar_kind` to `None` on every entry.
pub(crate) fn normalize_chain_scalar_kinds(checks: &mut [ContractCheck]) {
    let uniform = checks
        .first()
        .and_then(|c| c.scalar_kind)
        .filter(|&k| checks.iter().all(|c| c.scalar_kind == Some(k)));
    if uniform.is_none() {
        for c in checks.iter_mut() {
            c.scalar_kind = None;
        }
    }
}

/// Merges `src` into `dst` preserving prefix order, deduplicating by canonical
/// `qualified_name` (so distinct same-named contracts from different modules
/// never collide), and normalizing `scalar_kind` across the full combined chain.
pub(crate) fn merge_contract_check_chains(
    dst: &mut Vec<ContractCheck>,
    src: &[ContractCheck],
    update_access: bool,
) {
    for c in src {
        if let Some(prev) = dst
            .iter_mut()
            .find(|e| e.qualified_name == c.qualified_name)
        {
            if update_access {
                prev.access = c.access.clone();
            }
            if prev.scalar_kind != c.scalar_kind {
                prev.scalar_kind = None;
            }
        } else {
            dst.push(c.clone());
        }
    }
    normalize_chain_scalar_kinds(dst);
}

/// Full compile-time dictionary and boundary-contract elaboration plan emitted
/// by [`Unifier`] and consumed by [`crate::compiler::elaborate`].
#[derive(Debug, Clone, Default)]
pub struct TraitPlan {
    /// Maps `(span.key(), sym)` of a trait method reference (e.g.
    /// `describe`) to `(method_name, dict_expr)`.
    pub method_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), (String, DictExpr)>,
    /// Maps `span.key()` of a qualified module trait method access
    /// (`m.describe`) to `(method_name, dict_expr)`.
    pub field_method_sites: HashMap<crate::common::SpanKey, (String, DictExpr)>,
    /// Maps `(span.key(), sym)` of a constrained polymorphic binding
    /// reference (e.g. `shout`) to the dictionary arguments to pass at that site.
    pub call_sites: HashMap<(crate::common::SpanKey, UniqueSymbol), Vec<DictExpr>>,
    /// Maps `span.key()` of a qualified module constrained function
    /// access (`m.shout`) to the dictionary arguments to pass at that site.
    pub field_call_sites: HashMap<crate::common::SpanKey, Vec<DictExpr>>,
    /// Maps a constrained polymorphic binding's `UniqueSymbol` to its ordered
    /// synthetic dictionary parameter symbols.
    pub fn_dict_params: HashMap<UniqueSymbol, Vec<UniqueSymbol>>,
    /// Every bound `UniqueSymbol` in `Unifier::env` whose inferred `Scheme`
    /// carries at least one trait bound (including local trait methods,
    /// `use`-imported trait methods, and constrained polymorphic functions).
    pub constrained_syms: HashSet<UniqueSymbol>,
    /// Maps an `ImplDecl`'s `dict_sym` to its elaboration metadata.
    pub impl_info: HashMap<UniqueSymbol, ImplElabInfo>,
    /// Resolved deferred constraints (`constraint_id -> DictExpr`).
    pub resolved_constraints: HashMap<usize, DictExpr>,
    /// Maps a boundary contract declaration's `check_sym` to its [`ContractKind`].
    pub contract_defs: HashMap<UniqueSymbol, ContractKind>,
    /// Maps `span.key()` of a `Base::TypeAscribe` node to its boundary checks.
    pub contract_ascribe_sites: HashMap<crate::common::SpanKey, Vec<ContractCheck>>,
    /// Maps `pat.span.key()` of a `Base::Assign` node to RHS boundary checks.
    pub contract_assign_sites: HashMap<crate::common::SpanKey, Vec<ContractCheck>>,
    /// Maps `pat.span.key()` of a compound-pattern `Base::Assign` node to
    /// per-symbol boundary checks so checks run on temporary bindings before
    /// committing any target cells and never retro-inject into earlier sites.
    pub contract_compound_assign_sites:
        HashMap<crate::common::SpanKey, Vec<(UniqueSymbol, Vec<ContractCheck>)>>,
    /// Maps `span.key()` of a `Base::Call(Label, arg)` ADT constructor site to arg boundary checks.
    pub contract_ctor_arg_sites: HashMap<crate::common::SpanKey, Vec<ContractCheck>>,
    /// Maps `span.key()` of a first-class `Base::Label` ADT constructor value to arg boundary checks.
    pub contract_ctor_fn_sites: HashMap<crate::common::SpanKey, (String, Vec<ContractCheck>)>,
    /// Maps `span.key()` of an `SST::ScopedLambda` node to return-value boundary checks.
    pub contract_return_sites: HashMap<crate::common::SpanKey, Vec<ContractCheck>>,
    /// Maps a bound parameter or pattern `UniqueSymbol` to its entry boundary checks.
    pub contract_param_checks: HashMap<UniqueSymbol, Vec<ContractCheck>>,
    /// Maps `span.key()` of a `lhs ~~ rhs` smartmatch expression dispatched through
    /// the static `Accepts` trait to its resolved dictionary expression.
    pub smartmatch_sites: HashMap<crate::common::SpanKey, DictExpr>,
    /// Maps `span.key()` of a `lhs == rhs` or `lhs != rhs` expression gated on
    /// `trait Eq` to its resolved equality dispatch recipe.
    pub eq_sites: HashMap<crate::common::SpanKey, DictExpr>,
    /// Statically verified alphabetical slot indices (`RecordData::Small`
    /// index) for closed/nominal record field accesses (`Base::Field`) and
    /// `Pattern::Record` subpatterns, used by `Compiler` to emit guarded
    /// `Opcode::FieldAt` / `Opcode::LoadFieldAt`.
    pub field_slots: HashMap<crate::common::SpanKey, u16>,
    /// Spans of `Base::NominalRecord` constructions and `Pattern::Record`
    /// patterns targeting an ADT variant declared with an inline record payload
    /// (e.g. `Parse-Node { alias, rule }`, `Circle { radius = 5.0 }`).
    pub struct_variant_ctors: HashSet<crate::common::SpanKey>,
    /// Maps `span.key()` of a `Base::NominalRecordDefaults` construction site
    /// to the omitted `(field_name, Arc<PortableConst>)` default values to splice
    /// after user-written fields during elaboration.
    pub record_default_sites: HashMap<
        crate::common::SpanKey,
        Vec<(String, Arc<crate::compiler::interface::PortableConst>)>,
    >,
    /// `true` when the module contains at least one `Pattern::Record` so
    /// `elaborate_traits` runs lazy field-projection lowering.
    pub has_record_patterns: bool,
}

impl TraitPlan {
    pub fn is_empty(&self) -> bool {
        self.method_sites.is_empty()
            && self.field_method_sites.is_empty()
            && self.call_sites.is_empty()
            && self.field_call_sites.is_empty()
            && self.fn_dict_params.is_empty()
            && self.impl_info.is_empty()
            && self.resolved_constraints.is_empty()
            && self.contract_defs.is_empty()
            && self.contract_ascribe_sites.is_empty()
            && self.contract_assign_sites.is_empty()
            && self.contract_compound_assign_sites.is_empty()
            && self.contract_ctor_arg_sites.is_empty()
            && self.contract_ctor_fn_sites.is_empty()
            && self.contract_return_sites.is_empty()
            && self.contract_param_checks.is_empty()
            && self.smartmatch_sites.is_empty()
            && self
                .eq_sites
                .values()
                .all(|d| matches!(self.resolve_dict(d), DictExpr::CanonicalEq))
            && self.struct_variant_ctors.is_empty()
            && self.record_default_sites.is_empty()
            && !self.has_record_patterns
    }

    /// Recursively chases `DictExpr::Deferred` indirections into a concrete
    /// dictionary expression.
    pub fn resolve_dict(&self, expr: &DictExpr) -> DictExpr {
        fn go(plan: &TraitPlan, expr: &DictExpr, depth: usize) -> DictExpr {
            if depth > 64 {
                return expr.clone();
            }
            match expr {
                DictExpr::Deferred(id) => match plan.resolved_constraints.get(id) {
                    Some(next) => go(plan, next, depth + 1),
                    None => expr.clone(),
                },
                DictExpr::ImplApp(access, args) => DictExpr::ImplApp(
                    access.clone(),
                    args.iter().map(|a| go(plan, a, depth + 1)).collect(),
                ),
                DictExpr::TupleEq(elems) => {
                    let resolved: Vec<DictExpr> =
                        elems.iter().map(|e| go(plan, e, depth + 1)).collect();
                    if resolved.iter().all(|d| matches!(d, DictExpr::CanonicalEq)) {
                        DictExpr::CanonicalEq
                    } else {
                        DictExpr::TupleEq(resolved)
                    }
                }
                DictExpr::RecordEq(fields) => {
                    let resolved: Vec<(String, DictExpr)> = fields
                        .iter()
                        .map(|(k, v)| (k.clone(), go(plan, v, depth + 1)))
                        .collect();
                    if resolved
                        .iter()
                        .all(|(_, d)| matches!(d, DictExpr::CanonicalEq))
                    {
                        DictExpr::CanonicalEq
                    } else {
                        DictExpr::RecordEq(resolved)
                    }
                }
                other => other.clone(),
            }
        }
        go(self, expr, 0)
    }
}

/// High bit of [`TraitDef::origin_id`] marking a trait definition that entered
/// the REPL session root scope without being persisted across turns (via `use`
/// import or a non-direct `do ... end` declaration).
pub(super) const TRAIT_ORIGIN_UNPERSISTED_BIT: u64 = 1u64 << 63;

/// Static definition of a declared single- or multi-parameter trait, optionally
/// parameterized by an effect row variable (`trait Render a can e = do ... end`
/// or `trait Accepts pat val can e = do ... end`).
///
/// Stored using [`PortableTypeExpr`] (free of parser-local [`SharedSymbol`]s)
/// so definitions travel across separately compiled [`ModuleInterface`](crate::compiler::interface::ModuleInterface)s.
#[derive(Debug, Clone)]
pub(super) struct TraitDef {
    pub name: String,
    pub param_count: usize,
    pub has_effect_param: bool,
    pub methods: Vec<(String, PortableTypeExpr)>,
    /// Monotonic declaration identity (`0` in the low 63 bits when deserialized
    /// without a local ID) used to skip redundant clones on duplicate `use`
    /// imports; the high bit (`TRAIT_ORIGIN_UNPERSISTED_BIT`) tracks whether
    /// this binding entered session root scope without cross-turn persistence.
    pub origin_id: u64,
}

impl TraitDef {
    #[inline]
    pub(super) fn base_origin_id(&self) -> u64 {
        self.origin_id & !TRAIT_ORIGIN_UNPERSISTED_BIT
    }

    #[inline]
    pub(super) fn is_unpersisted_session_trait(&self) -> bool {
        (self.origin_id & TRAIT_ORIGIN_UNPERSISTED_BIT) != 0
    }

    #[inline]
    pub(super) fn set_unpersisted_session_trait(&mut self, unpersisted: bool) {
        if unpersisted {
            self.origin_id |= TRAIT_ORIGIN_UNPERSISTED_BIT;
        } else {
            self.origin_id &= !TRAIT_ORIGIN_UNPERSISTED_BIT;
        }
    }
}

/// How an `impl`'s sub-constraint (`where Render a can e`) specifies its effect row.
#[derive(Debug, Clone)]
pub enum ConstraintEffect {
    /// Non-effect-parameterized trait (`Describe a`).
    None,
    /// Effect-parameterized trait constrained to strictly pure impls (`Render a`).
    Pure,
    /// References the `impl`'s own effect variable index (`0..effect_param_count`).
    Param(usize),
    /// Concrete closed effect tags (`Render a can Ask-Config`).
    Concrete(Vec<EffectTag>),
}

/// Static definition of an in-scope `impl` declaration.
#[derive(Debug, Clone)]
pub(super) struct ImplDef {
    pub trait_name: String,
    /// Number of type parameters quantified in `target_template` (`TyVarId(0..param_count)`).
    pub param_count: usize,
    /// Normalized target type template whose free parameters are `Ty::Var(TyVarId(0..param_count))`.
    pub target_template: Ty,
    /// Concrete effect tags contributed by this `impl` (`impl Render for Remote can Ask-Config`).
    pub effect_tags: Vec<EffectTag>,
    /// Number of effect variables quantified on this `impl` header (`0` or `1`).
    pub effect_param_count: usize,
    /// Optional index (`0..effect_param_count`) of the open effect tail on this `impl`.
    pub effect_tail_var: Option<usize>,
    /// Required sub-constraints `(required_trait_name, ty_param_indices, effect_spec, eq_sig_filter)`.
    pub constraints: Vec<(String, Vec<usize>, ConstraintEffect, EqSigFilter)>,
    /// Runtime lexical dictionary access path.
    pub access: DictAccess,
    /// Stable export field name (`__impl_<Trait>_<n>`) for module re-exporting.
    pub dict_field_name: String,
    /// Canonical defining origin `(ModuleId, dict_field_name)` used for diamond
    /// re-export deduplication vs conflicting cross-module coherence rejection.
    pub origin: (ModuleId, String),
    /// `true` if any method body of this `impl` forwards a type/row/effect
    /// parameter into a dynamically-dispatched escape sink (`raise`, `warn`,
    /// `k.restart`, `k.try-restart`, or a sink helper/trait).
    pub has_escape_sink: bool,
    /// `true` when this `impl` is a canonical built-in `Eq` implementation from
    /// authenticated prelude/stdlib whose runtime semantics match `Opcode::Equal`
    /// whenever all sub-dictionaries are also canonical.
    pub is_canonical_eq: bool,
    /// `true` when this `impl` was defined against a canonical `trait Eq`
    /// (`trait Eq[a] = do eq :: a -> a -> Bool end` with pure arrows).
    pub has_canonical_eq_sig: bool,
}

/// Local given dictionary available inside a constrained `impl` or explicitly
/// constrained function (`Describe a => ...` or `Render a can e => ...`).
#[derive(Debug, Clone)]
pub(super) struct GivenDict {
    pub trait_name: String,
    pub target_ty: Ty,
    pub effect: Option<EffectRow>,
    pub expr: DictExpr,
    /// Monotonic constraint ID watermark when this local given dictionary
    /// entered scope, used to prevent outer deferred constraints from observing
    /// inner constrained-function or `impl` givens.
    pub constraint_start_id: usize,
    /// `true` when this local given dictionary was bound against a canonical
    /// `trait Eq` signature (`eq :: a -> a -> Bool` with pure arrows).
    pub has_canonical_eq_sig: bool,
}

/// Active self-impl context allowing direct zero-allocation recursive calls to
/// the current `impl`'s own methods.
#[derive(Debug, Clone)]
pub(super) struct ActiveSelfImpl {
    pub trait_name: String,
    pub skolem_target: Ty,
    pub effect: Option<EffectRow>,
    pub method_syms: HashMap<String, UniqueSymbol>,
    /// Monotonic constraint ID watermark when this active `impl` entered scope,
    /// used to prevent outer deferred smartmatches from resolving against
    /// inner `DictExpr::SelfImplMethod` shortcuts.
    pub constraint_start_id: usize,
    /// `true` when this active self-`impl` was defined against a canonical
    /// `trait Eq` signature (`eq :: a -> a -> Bool` with pure arrows).
    pub has_canonical_eq_sig: bool,
}

/// Unsolved trait constraint recorded during expression inference.
#[derive(Debug, Clone)]
pub(super) struct WantedConstraint {
    pub id: usize,
    /// Lexical creation watermark (`id` for directly emitted constraints, or the
    /// originating [`DeferredSmartMatch::id`] when materialized from a deferred
    /// smartmatch), used for lexical scope isolation.
    pub origin_id: usize,
    pub trait_name: String,
    pub ty: Ty,
    pub effect: Option<EffectRow>,
    pub span: Span,
    pub method_name: Option<String>,
    /// Instantiated method/call-site type so escape-sink propagation also
    /// covers extra method-level type/effect parameters.
    pub method_ty: Option<Ty>,
    /// Symmetric filter discriminating canonical `trait Eq` (`==` / `!=` / `~~`,
    /// canonical `TraitBound`, canonical `where Eq[a]`) from shadowed/aliased
    /// non-canonical `trait Eq` constraints.
    pub eq_sig_filter: EqSigFilter,
}

/// Deferred `lhs ~~ rhs` smartmatch constraint recorded when `rhs` is an
/// unresolved type variable (or compound type with ambiguous potential
/// `Accepts` impls), solved once enclosing unification or generalization
/// resolves `rhs`.
#[derive(Debug, Clone)]
pub(super) struct DeferredSmartMatch {
    pub id: usize,
    pub lhs_ty: Ty,
    pub rhs_ty: Ty,
    pub eff: EffectRow,
    pub lhs_span: Span,
    pub rhs_span: Span,
    pub span: Span,
}

/// Hard cap on pending deferred tuple-index constraints across active scopes
/// so adversarial programs cannot trigger unbounded constraint queues.
pub(super) const MAX_DEFERRED_TUPLE_INDICES: usize = 4_096;

/// Deferred `target.index` tuple-projection constraint recorded when `target`
/// is an unresolved type variable (such as `.0`, `.0.1`, `.coords.1`, `.0.name`,
/// or `t -> t.0`), solved once unification resolves `target` to a concrete tuple
/// or union of tuples.
#[derive(Debug, Clone)]
pub(super) struct DeferredTupleIndex {
    pub id: usize,
    pub target_ty: Ty,
    pub index: usize,
    pub elem_ty: Ty,
    pub span: Span,
}

/// Trait, impl, type, and boundary-contract exports collected when inferring a `module do ... end` or file module.
#[derive(Debug, Clone, Default)]
pub(super) struct ModuleTraitExports {
    /// Publicly exported traits importable by name via `use mod.{ T }`.
    pub traits: HashMap<String, TraitDef>,
    /// Non-exported backing trait definitions required by exported trait
    /// methods (`method_to_trait`), constrained value schemes, or exported
    /// `impl` declarations; never importable by trait name via `use mod.{ T }`.
    pub backing_traits: HashMap<String, TraitDef>,
    /// Maps exported method name (`"describe"`) -> `(trait_name, method_name)`.
    pub method_to_trait: HashMap<String, (String, String)>,
    pub impls: Vec<Arc<ImplDef>>,
    /// Maps exported contract type name -> `(check_field_name, ContractKind)`.
    pub contracts: HashMap<String, (String, ContractKind)>,
    /// Maps exported nominal type / record / opaque / contract name ->
    /// `(TypeDef, [(ctor_name, adt_name)])`.
    pub types: HashMap<String, (super::TypeDef, Vec<(String, String)>)>,
    /// Maps exported effect alias name (`"App-IO"`) -> expanded effect tags.
    pub effect_aliases: HashMap<String, Vec<EffectTag>>,
}

impl Unifier {
    pub(super) fn alloc_constraint_id(&mut self) -> usize {
        let id = self.traits.next_constraint_id;
        self.traits.next_constraint_id += 1;
        id
    }

    pub(super) fn push_wanted_frame(&mut self) {
        self.traits.wanted_stack.push(Vec::new());
        self.traits.smartmatch_stack.push(Vec::new());
        self.traits.tuple_index_stack.push(Vec::new());
    }

    pub(super) fn pop_wanted_frame(
        &mut self,
    ) -> (
        Vec<WantedConstraint>,
        Vec<DeferredSmartMatch>,
        Vec<DeferredTupleIndex>,
    ) {
        let wanted = self.traits.wanted_stack.pop().unwrap_or_default();
        let smartmatches = self.traits.smartmatch_stack.pop().unwrap_or_default();
        let mut tuple_indices = self.traits.tuple_index_stack.pop().unwrap_or_default();
        if !self.traits.solved_tuple_indices.is_empty() {
            tuple_indices.retain(|ti| self.traits.solved_tuple_indices.remove(&ti.id).is_none());
        }
        (wanted, smartmatches, tuple_indices)
    }

    pub(super) fn push_deferred_smartmatch(&mut self, sm: DeferredSmartMatch) {
        if let Some(frame) = self.traits.smartmatch_stack.last_mut() {
            frame.push(sm);
        } else {
            self.traits.smartmatch_stack.push(vec![sm]);
        }
    }

    #[inline]
    pub(super) fn has_pending_tuple_indices(&self) -> bool {
        let total: usize = self.traits.tuple_index_stack.iter().map(Vec::len).sum();
        debug_assert!(total >= self.traits.solved_tuple_indices.len());
        total > self.traits.solved_tuple_indices.len()
    }

    pub(super) fn push_deferred_tuple_index(
        &mut self,
        target_ty: Ty,
        index: usize,
        elem_ty: Ty,
        span: Span,
    ) -> Result<(), Syntax> {
        let total: usize = self.traits.tuple_index_stack.iter().map(Vec::len).sum();
        if total >= MAX_DEFERRED_TUPLE_INDICES {
            return Err(Syntax::error(
                &format!(
                    "Exceeded maximum pending deferred tuple-index constraints ({})",
                    MAX_DEFERRED_TUPLE_INDICES
                ),
                &span,
            ));
        }
        let id = self.alloc_constraint_id();
        self.push_deferred_tuple_index_entry(DeferredTupleIndex {
            id,
            target_ty,
            index,
            elem_ty,
            span,
        });
        Ok(())
    }

    pub(super) fn push_deferred_tuple_index_entry(&mut self, ti: DeferredTupleIndex) {
        if let Some(frame) = self.traits.tuple_index_stack.last_mut() {
            frame.push(ti);
        } else {
            self.traits.tuple_index_stack.push(vec![ti]);
        }
    }

    pub(super) fn record_smartmatch_site(&mut self, key: crate::common::SpanKey, dict: DictExpr) {
        let prev = self.traits.trait_plan.smartmatch_sites.insert(key, dict);
        if self.arena.trail_depth > 0 {
            self.traits.smartmatch_sites_trail.push((key, prev));
        }
    }

    pub(super) fn clear_smartmatch_site(&mut self, key: crate::common::SpanKey) {
        let prev = self.traits.trait_plan.smartmatch_sites.remove(&key);
        if self.arena.trail_depth > 0 {
            self.traits.smartmatch_sites_trail.push((key, prev));
        }
    }

    pub(super) fn record_eq_site(&mut self, key: crate::common::SpanKey, dict: DictExpr) {
        let prev = self.traits.trait_plan.eq_sites.insert(key, dict);
        if self.arena.trail_depth > 0 {
            self.traits.eq_sites_trail.push((key, prev));
        }
    }

    pub(super) fn record_record_default_site(
        &mut self,
        key: crate::common::SpanKey,
        defaults: Vec<(String, Arc<crate::compiler::interface::PortableConst>)>,
    ) {
        let prev = self
            .traits
            .trait_plan
            .record_default_sites
            .insert(key, defaults);
        if self.arena.trail_depth > 0 {
            self.traits.record_default_sites_trail.push((key, prev));
        }
    }

    /// Computes a canonical dispatch signature for `key` in `smartmatch_sites`:
    /// `None` when handled dynamically by `Opcode::SmartMatch` (`==`, `Regex`,
    /// `Set`, `Map`, or function predicate), or `Some(resolved_accepts_target)`
    /// when elaborated statically to an `Accepts` dictionary call.
    pub(super) fn smartmatch_site_dispatch_key_canon(
        &self,
        key: crate::common::SpanKey,
        param_canon: &HashMap<UniqueSymbol, (UniqueSymbol, usize)>,
    ) -> Option<String> {
        let dict = self.traits.trait_plan.smartmatch_sites.get(&key)?;
        Some(self.dict_expr_dispatch_key_canon(dict, param_canon).0)
    }

    /// Computes `(canonical_key, human_description)` for a static trait
    /// dictionary expression, chasing `DictExpr::Deferred` through both
    /// `resolved_constraints` and active `wanted_stack` frames and
    /// canonicalizing arm-local synthetic dictionary parameters via
    /// `param_canon` so Castagna intersection arms can verify that every shared
    /// AST call site resolves to an identical static dictionary.
    pub(super) fn dict_expr_dispatch_key_canon(
        &self,
        dict: &DictExpr,
        param_canon: &HashMap<UniqueSymbol, (UniqueSymbol, usize)>,
    ) -> (String, String) {
        fn go(
            u: &Unifier,
            expr: &DictExpr,
            param_canon: &HashMap<UniqueSymbol, (UniqueSymbol, usize)>,
            depth: usize,
        ) -> (String, String) {
            if depth > 32 {
                let s = format!("{:?}", expr);
                return (s.clone(), s);
            }
            match expr {
                DictExpr::Deferred(cid) => {
                    if let Some(resolved) = u.traits.trait_plan.resolved_constraints.get(cid) {
                        return go(u, resolved, param_canon, depth + 1);
                    }
                    for frame in u.traits.wanted_stack.iter().rev() {
                        if let Some(wc) = frame.iter().find(|w| w.id == *cid) {
                            const MAX_DEFERRED_KEY_RESOLVE_NODES: usize = 256;
                            const MAX_DEFERRED_KEY_BYTES: usize = 256;
                            let truncate_utf8 = |s: &mut String, max_bytes: usize| -> bool {
                                if s.len() > max_bytes {
                                    let mut end = max_bytes;
                                    while end > 0 && !s.is_char_boundary(end) {
                                        end -= 1;
                                    }
                                    s.truncate(end);
                                    true
                                } else {
                                    false
                                }
                            };
                            let mut ty_budget = MAX_DEFERRED_KEY_RESOLVE_NODES;
                            let resolved_ty = u.resolve_ty_bounded(&wc.ty, &mut ty_budget);
                            let mut truncated = ty_budget == 0;
                            let (mut key, mut desc) = match &wc.effect {
                                Some(e) => {
                                    let mut eff_budget = MAX_DEFERRED_KEY_RESOLVE_NODES;
                                    let resolved_eff =
                                        u.resolve_effect_row_bounded(e, &mut eff_budget);
                                    if eff_budget == 0 {
                                        truncated = true;
                                    }
                                    (
                                        format!(
                                            "{}<{:?} / {:?} / {:?}>",
                                            wc.trait_name,
                                            resolved_ty,
                                            resolved_eff,
                                            wc.eq_sig_filter
                                        ),
                                        format!(
                                            "{}<{} can {:?} / {:?}>",
                                            wc.trait_name,
                                            resolved_ty,
                                            resolved_eff,
                                            wc.eq_sig_filter
                                        ),
                                    )
                                }
                                None => (
                                    format!(
                                        "{}<{:?} / {:?}>",
                                        wc.trait_name, resolved_ty, wc.eq_sig_filter
                                    ),
                                    format!(
                                        "{}<{} / {:?}>",
                                        wc.trait_name, resolved_ty, wc.eq_sig_filter
                                    ),
                                ),
                            };
                            if truncate_utf8(&mut key, MAX_DEFERRED_KEY_BYTES) {
                                truncated = true;
                            }
                            if truncate_utf8(&mut desc, MAX_DEFERRED_KEY_BYTES) {
                                desc.push_str("...");
                            }
                            if truncated {
                                use core::fmt::Write;
                                let _ = write!(&mut key, "#trunc:{}", cid);
                            }
                            return (key, desc);
                        }
                    }
                    let s = format!("Deferred({})", cid);
                    (s.clone(), s)
                }
                DictExpr::ImplRef(access) => {
                    let s = format!("ImplRef({:?})", access);
                    (s.clone(), s)
                }
                DictExpr::LocalParam(sym) => {
                    if let Some((owner, slot)) = param_canon.get(sym) {
                        let k = format!("LocalParamSlot({:?}#{})", owner, slot);
                        let d = format!("dictionary parameter #{}", slot);
                        (k, d)
                    } else {
                        let s = format!("LocalParam({:?})", sym);
                        (s.clone(), s)
                    }
                }
                DictExpr::SelfImplMethod(sym) => {
                    let s = format!("SelfImplMethod({:?})", sym);
                    (s.clone(), s)
                }
                DictExpr::ImplApp(access, args) => {
                    let parts: Vec<(String, String)> = args
                        .iter()
                        .map(|a| go(u, a, param_canon, depth + 1))
                        .collect();
                    let k = format!(
                        "ImplApp({:?}, [{}])",
                        access,
                        parts
                            .iter()
                            .map(|(k, _)| k.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    let d = format!(
                        "ImplApp({:?}, [{}])",
                        access,
                        parts
                            .iter()
                            .map(|(_, d)| d.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    (k, d)
                }
                DictExpr::CanonicalEq => (
                    "CanonicalEq".to_string(),
                    "canonical structural `==`".to_string(),
                ),
                DictExpr::TupleEq(elems) => {
                    let parts: Vec<(String, String)> = elems
                        .iter()
                        .map(|e| go(u, e, param_canon, depth + 1))
                        .collect();
                    let k = format!(
                        "TupleEq([{}])",
                        parts
                            .iter()
                            .map(|(k, _)| k.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    let d = format!(
                        "tuple equality [{}]",
                        parts
                            .iter()
                            .map(|(_, d)| d.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    (k, d)
                }
                DictExpr::RecordEq(fields) => {
                    let parts: Vec<(String, String, String)> = fields
                        .iter()
                        .map(|(fname, fdict)| {
                            let (k, d) = go(u, fdict, param_canon, depth + 1);
                            (fname.clone(), k, d)
                        })
                        .collect();
                    let k = format!(
                        "RecordEq([{}])",
                        parts
                            .iter()
                            .map(|(f, k, _)| format!("{}:{}", f, k))
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    let d = format!(
                        "record equality {{{}}}",
                        parts
                            .iter()
                            .map(|(f, _, d)| format!("{}: {}", f, d))
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    (k, d)
                }
            }
        }
        go(self, dict, param_canon, 0)
    }

    /// Rewrites synthetic `DictExpr::LocalParam(old)` references into their
    /// canonical committed `UniqueSymbol` across a `DictExpr` (and any
    /// `Deferred(cid)` entries it references in `resolved_constraints`).
    pub(super) fn remap_dict_expr_params(
        &mut self,
        expr: &mut DictExpr,
        remap: &HashMap<UniqueSymbol, UniqueSymbol>,
        depth: usize,
    ) {
        if remap.is_empty() || depth > 32 {
            return;
        }
        match expr {
            DictExpr::LocalParam(sym) => {
                if let Some(&canon) = remap.get(sym) {
                    *sym = canon;
                }
            }
            DictExpr::ImplApp(_, args) => {
                for a in args {
                    self.remap_dict_expr_params(a, remap, depth + 1);
                }
            }
            DictExpr::TupleEq(elems) => {
                for e in elems {
                    self.remap_dict_expr_params(e, remap, depth + 1);
                }
            }
            DictExpr::RecordEq(fields) => {
                for (_, fdict) in fields {
                    self.remap_dict_expr_params(fdict, remap, depth + 1);
                }
            }
            DictExpr::Deferred(cid) => {
                let cid_val = *cid;
                if let Some(mut resolved) =
                    self.traits.trait_plan.resolved_constraints.remove(&cid_val)
                {
                    self.remap_dict_expr_params(&mut resolved, remap, depth + 1);
                    self.traits
                        .trait_plan
                        .resolved_constraints
                        .insert(cid_val, resolved);
                }
            }
            DictExpr::ImplRef(_) | DictExpr::SelfImplMethod(_) | DictExpr::CanonicalEq => {}
        }
    }

    /// Charges the cumulative string-weighted cost of all pending
    /// `DeferredSmartMatch` entries across `smartmatch_stack` against
    /// `self.limits.unify_steps`, failing closed at `MAX_UNIFY_STEPS` before
    /// cloning or scanning.
    pub(super) fn charge_pending_smartmatches_cost(&mut self, span: &Span) -> Result<(), Syntax> {
        for frame in &self.traits.smartmatch_stack {
            for sm in frame {
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cost = super::cost::smartmatch_cost_capped(sm, rem.saturating_add(1));
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    "Type inference exceeded unification complexity limit while resolving smartmatches",
                    span,
                )?;
            }
        }
        Ok(())
    }

    /// Charges the cumulative string-weighted cost of all pending
    /// `DeferredTupleIndex` entries across `tuple_index_stack` against
    /// `self.limits.unify_steps`, failing closed at `MAX_UNIFY_STEPS`.
    pub(super) fn charge_pending_tuple_indices_cost(&mut self, span: &Span) -> Result<(), Syntax> {
        for frame in &self.traits.tuple_index_stack {
            for ti in frame {
                if self.traits.solved_tuple_indices.contains_key(&ti.id) {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1,
                        "Type inference exceeded unification complexity limit while resolving tuple indices",
                        span,
                    )?;
                    continue;
                }
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cost = super::cost::tuple_index_cost_capped(ti, rem.saturating_add(1));
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    "Type inference exceeded unification complexity limit while resolving tuple indices",
                    span,
                )?;
            }
        }
        Ok(())
    }

    /// Projects slot `index` from `target_ty` (a tuple or union of tuples)
    /// using borrow-only `prune_ty_ref` so non-projected tuple slots are never
    /// cloned, metering every cloned projected element against
    /// `self.limits.unify_steps`.
    ///
    /// Returns `Ok(Some(projected))` when concrete, `Ok(None)` when `target_ty`
    /// (or any union member) is still an unconstrained `Ty::Var`, or `Err(_)`
    /// on out-of-bounds, non-tuple, or complexity-limit exhaustion.
    pub(super) fn project_tuple_index_ty(
        &mut self,
        target_ty: &Ty,
        index: usize,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while resolving tuple indices";
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, 1, LIMIT_MSG, span)?;
        enum TupleIndexAction {
            Single { elem: Ty, cost: usize },
            Union { members: Vec<Ty>, cost: usize },
            Unresolved { cost: usize },
        }
        let action = match self.prune_ty_ref(target_ty) {
            Ty::Tuple(elems) => {
                if let Some(elem) = elems.get(index) {
                    let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cost = super::cost::ty_cost_capped(elem, rem.saturating_add(1));
                    if cost > rem {
                        TupleIndexAction::Single {
                            elem: Ty::Never,
                            cost,
                        }
                    } else {
                        TupleIndexAction::Single {
                            elem: elem.clone(),
                            cost,
                        }
                    }
                } else {
                    return Err(Syntax::error(
                        &format!(
                            "Tuple index `.{}` is out of bounds for {}-element tuple `{}`",
                            index,
                            elems.len(),
                            self.resolve_ty(target_ty)
                        ),
                        span,
                    ));
                }
            }
            Ty::Union(members) => {
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap = rem.saturating_add(1);
                let mut total_cost = 1usize;
                let mut proj_members = Vec::with_capacity(members.len().min(cap));
                let mut has_unresolved_var = false;
                let mut budget_exceeded = false;
                let mut stack: Vec<&Ty> = Vec::with_capacity(members.len().min(cap));
                if members.len() > rem {
                    total_cost = cap;
                    budget_exceeded = true;
                } else {
                    for m in members.iter().rev() {
                        stack.push(m);
                    }
                }
                while let Some(m) = stack.pop() {
                    if total_cost > rem {
                        budget_exceeded = true;
                        break;
                    }
                    match self.prune_ty_ref(m) {
                        Ty::Never => {
                            total_cost = total_cost.saturating_add(1);
                            if total_cost > rem {
                                budget_exceeded = true;
                                break;
                            }
                        }
                        Ty::Union(nested) => {
                            total_cost = total_cost.saturating_add(1);
                            if total_cost > rem
                                || total_cost
                                    .saturating_add(stack.len())
                                    .saturating_add(nested.len())
                                    > rem
                            {
                                total_cost = cap;
                                budget_exceeded = true;
                                break;
                            }
                            for nm in nested.iter().rev() {
                                stack.push(nm);
                            }
                        }
                        Ty::Tuple(elems) => {
                            if let Some(elem) = elems.get(index) {
                                let c = super::cost::ty_cost_capped(
                                    elem,
                                    cap.saturating_sub(total_cost),
                                );
                                total_cost = total_cost.saturating_add(c);
                                if total_cost > rem {
                                    budget_exceeded = true;
                                    break;
                                }
                                if !has_unresolved_var {
                                    proj_members.push(elem.clone());
                                }
                            } else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Tuple index `.{}` is out of bounds for union member `{}`",
                                        index,
                                        self.resolve_ty(m)
                                    ),
                                    span,
                                ));
                            }
                        }
                        Ty::Var(id) => {
                            total_cost = total_cost.saturating_add(1);
                            if total_cost > rem {
                                budget_exceeded = true;
                                break;
                            }
                            self.check_tuple_index_var_compatible(*id, index, span)?;
                            has_unresolved_var = true;
                        }
                        _ => {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot apply tuple index `.{}` to non-tuple union member `{}`",
                                    index,
                                    self.resolve_ty(m)
                                ),
                                span,
                            ));
                        }
                    }
                }
                if budget_exceeded {
                    TupleIndexAction::Union {
                        members: Vec::new(),
                        cost: total_cost,
                    }
                } else if has_unresolved_var {
                    TupleIndexAction::Unresolved { cost: total_cost }
                } else {
                    TupleIndexAction::Union {
                        members: proj_members,
                        cost: total_cost,
                    }
                }
            }
            Ty::Var(id) => {
                self.check_tuple_index_var_compatible(*id, index, span)?;
                TupleIndexAction::Unresolved { cost: 0 }
            }
            _ => {
                return Err(Syntax::error(
                    &format!(
                        "Cannot apply tuple index `.{}` to non-tuple type `{}`",
                        index,
                        self.resolve_ty(target_ty)
                    ),
                    span,
                ));
            }
        };
        match action {
            TupleIndexAction::Single { elem, cost } => {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    LIMIT_MSG,
                    span,
                )?;
                Ok(Some(elem))
            }
            TupleIndexAction::Union { members, cost } => {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    LIMIT_MSG,
                    span,
                )?;
                Ok(Some(Ty::union(members)))
            }
            TupleIndexAction::Unresolved { cost } => {
                if cost > 0 {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        cost,
                        LIMIT_MSG,
                        span,
                    )?;
                }
                Ok(None)
            }
        }
    }

    /// Attempts to discharge one [`DeferredTupleIndex`] constraint.
    ///
    /// Returns:
    /// - `Ok(true)` when `ti.target_ty` resolved concretely to a tuple (or union
    ///   of tuples) and `ti.elem_ty` was unified with the projected element type.
    /// - `Ok(false)` when `ti.target_ty` (or a member of a union target) is still
    ///   an unconstrained type variable that may unify with a tuple later.
    /// - `Err(_)` when `ti.target_ty` is definitely a non-tuple type, a record /
    ///   numeric / sequence variable, or an out-of-bounds tuple.
    pub(super) fn try_solve_single_tuple_index(
        &mut self,
        ti: &DeferredTupleIndex,
    ) -> Result<bool, Syntax> {
        match self.project_tuple_index_ty(&ti.target_ty, ti.index, &ti.span)? {
            Some(projected) => {
                self.record_session_ty_deps(&projected);
                self.unify(&ti.elem_ty, &projected, &ti.span)?;
                Ok(true)
            }
            None => Ok(false),
        }
    }

    /// Rejects tuple indexing immediately when an unbound `TyVarId` already
    /// carries a constraint incompatible with tuples (`RecordConstraint`,
    /// `VarKind::Seq`, `VarKind::Numeric`, or `VarKind::Fractional`).
    pub(super) fn check_tuple_index_var_compatible(
        &self,
        id: TyVarId,
        tuple_idx: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Some(super::TyVarState::Unbound { kind, record, .. }) =
            self.arena.ty_vars.get(id.0)
        {
            if record.is_some() {
                return Err(Syntax::error(
                    &format!(
                        "Cannot apply tuple index `.{}` to record type `{}`",
                        tuple_idx,
                        self.resolve_ty(&Ty::Var(id))
                    ),
                    span,
                ));
            }
            if matches!(kind, VarKind::Seq | VarKind::Numeric | VarKind::Fractional) {
                return Err(Syntax::error(
                    &format!(
                        "Cannot apply tuple index `.{}` to non-tuple type `{}`",
                        tuple_idx,
                        self.resolve_ty(&Ty::Var(id))
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    /// Runs a fixed-point pass solving any deferred tuple-index constraints
    /// whose target has resolved to a concrete tuple (or union of tuples),
    /// returning any constraints whose target remains an unconstrained variable.
    pub(super) fn drain_resolved_tuple_indices(
        &mut self,
        pending: Vec<DeferredTupleIndex>,
    ) -> Result<Vec<DeferredTupleIndex>, Syntax> {
        self.drain_resolved_tuple_indices_progress(pending)
            .map(|(rem, _)| rem)
    }

    /// Like [`Self::drain_resolved_tuple_indices`], also returning `true` when
    /// at least one deferred tuple-index constraint was resolved. Runs to a
    /// true fixed point strictly metered against `self.limits.unify_steps`.
    pub(super) fn drain_resolved_tuple_indices_progress(
        &mut self,
        mut pending: Vec<DeferredTupleIndex>,
    ) -> Result<(Vec<DeferredTupleIndex>, bool), Syntax> {
        if pending.is_empty() {
            return Ok((pending, false));
        }
        let mut made_progress = false;
        loop {
            let mut any_changed = false;
            let mut next_pending = Vec::with_capacity(pending.len());
            for ti in pending {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    1,
                    "Type inference exceeded unification complexity limit while resolving tuple indices",
                    &ti.span,
                )?;
                if self.traits.solved_tuple_indices.contains_key(&ti.id) {
                    continue;
                }
                if self.try_solve_single_tuple_index(&ti)? {
                    any_changed = true;
                } else {
                    next_pending.push(ti);
                }
            }
            pending = next_pending;
            if any_changed {
                made_progress = true;
            }
            if !any_changed || pending.is_empty() {
                break;
            }
        }
        Ok((pending, made_progress))
    }

    /// Opportunistically drains all concrete deferred tuple-index constraints
    /// across active stack frames.
    ///
    /// When `trail_depth == 0`, solved entries are removed directly from their
    /// frames. When `trail_depth > 0` (speculative backtracking), outer frames
    /// are never mutated; solved IDs are recorded in `solved_tuple_indices`
    /// (`TrailMap`) so `rollback_trail` restores every constraint losslessly.
    pub(super) fn drain_active_tuple_indices(&mut self, span: &Span) -> Result<(), Syntax> {
        self.drain_active_tuple_indices_progress(span).map(|_| ())
    }

    /// Like [`Self::drain_active_tuple_indices`], returning `Ok(true)` when at
    /// least one deferred tuple-index constraint was resolved. Runs to a true
    /// fixed point strictly metered against `self.limits.unify_steps`.
    pub(super) fn drain_active_tuple_indices_progress(
        &mut self,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if !self.has_pending_tuple_indices() {
            return Ok(false);
        }
        let mut made_progress = false;
        if self.arena.trail_depth == 0 {
            self.charge_pending_tuple_indices_cost(span)?;
            loop {
                let mut any_changed = false;
                let frame_count = self.traits.tuple_index_stack.len();
                for idx in (0..frame_count).rev() {
                    let items = core::mem::take(&mut self.traits.tuple_index_stack[idx]);
                    if items.is_empty() {
                        continue;
                    }
                    let mut still_pending = Vec::with_capacity(items.len());
                    let mut res = Ok(());
                    let mut iter = items.into_iter();
                    while let Some(ti) = iter.next() {
                        if let Err(err) = super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1,
                            "Type inference exceeded unification complexity limit while resolving tuple indices",
                            &ti.span,
                        ) {
                            still_pending.push(ti);
                            still_pending.extend(iter);
                            res = Err(err);
                            break;
                        }
                        if self.traits.solved_tuple_indices.contains_key(&ti.id) {
                            continue;
                        }
                        match self.try_solve_single_tuple_index(&ti) {
                            Ok(true) => any_changed = true,
                            Ok(false) => still_pending.push(ti),
                            Err(err) => {
                                still_pending.push(ti);
                                still_pending.extend(iter);
                                res = Err(err);
                                break;
                            }
                        }
                    }
                    self.traits.tuple_index_stack[idx] = still_pending;
                    res?;
                }
                if any_changed {
                    made_progress = true;
                }
                if !any_changed || !self.has_pending_tuple_indices() {
                    break;
                }
            }
        } else {
            loop {
                let mut any_changed = false;
                let frame_count = self.traits.tuple_index_stack.len();
                for idx in (0..frame_count).rev() {
                    let len = self.traits.tuple_index_stack[idx].len();
                    for pos in 0..len {
                        let ti_id = self.traits.tuple_index_stack[idx][pos].id;
                        if self.traits.solved_tuple_indices.contains_key(&ti_id) {
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                1,
                                "Type inference exceeded unification complexity limit while resolving tuple indices",
                                span,
                            )?;
                            continue;
                        }
                        let ti = {
                            let entry = &self.traits.tuple_index_stack[idx][pos];
                            let rem =
                                super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            let cost = super::cost::tuple_index_cost_capped(
                                entry,
                                rem.saturating_add(1),
                            );
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                cost,
                                "Type inference exceeded unification complexity limit while resolving tuple indices",
                                &entry.span,
                            )?;
                            entry.clone()
                        };
                        if self.try_solve_single_tuple_index(&ti)? {
                            self.traits.solved_tuple_indices.insert(ti_id, ());
                            any_changed = true;
                        }
                    }
                }
                if any_changed {
                    made_progress = true;
                }
                if !any_changed || !self.has_pending_tuple_indices() {
                    break;
                }
            }
        }
        Ok(made_progress)
    }

    /// Runs a `unify_steps`-metered fixed-point pass interleaving deferred
    /// tuple-index projections, deferred smartmatches, and multi-parameter
    /// wanted-constraint improvement until none make further progress.
    pub(super) fn drain_deferred_ti_and_sm_fixed_point(
        &mut self,
        mut pending_ti: Vec<DeferredTupleIndex>,
        mut pending_sm: Vec<DeferredSmartMatch>,
        wanted: &mut Vec<WantedConstraint>,
        allow_defer_compound: bool,
    ) -> Result<(Vec<DeferredTupleIndex>, Vec<DeferredSmartMatch>), Syntax> {
        loop {
            let (rem_ti, ti_changed) = self.drain_resolved_tuple_indices_progress(pending_ti)?;
            pending_ti = rem_ti;
            let (rem_sm, sm_changed) = self.drain_resolved_smartmatches_progress(
                pending_sm,
                wanted,
                allow_defer_compound,
            )?;
            pending_sm = rem_sm;
            let wanted_changed = self.improve_wanted_slice_progress(wanted)?;
            let any_changed = ti_changed || sm_changed || wanted_changed;
            if !any_changed {
                break;
            }
            if pending_ti.is_empty() && pending_sm.is_empty() && !wanted_changed {
                break;
            }
            if let Some(step_span) = pending_sm
                .first()
                .map(|s| &s.span)
                .or_else(|| pending_ti.first().map(|t| &t.span))
                .or_else(|| wanted.first().map(|w| &w.span))
            {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    1,
                    "Type inference exceeded unification complexity limit while resolving smartmatches",
                    step_span,
                )?;
            }
        }
        Ok((pending_ti, pending_sm))
    }

    /// Reports a compile-time error if any deferred tuple-index constraint
    /// remains unresolved at a scope boundary (`mod`, `impl`, or top level).
    pub(super) fn finalize_unresolved_tuple_indices(
        &self,
        pending: &[DeferredTupleIndex],
    ) -> Result<(), Syntax> {
        for ti in pending {
            if self.traits.solved_tuple_indices.contains_key(&ti.id) {
                continue;
            }
            return Err(Syntax::error(
                &format!(
                    "Tuple index `.{0}` requires a known tuple type; annotate the tuple parameter (e.g. `t :: (a, b) -> t.{0}`) or destructure with `(a, b)`",
                    ti.index
                ),
                &ti.span,
            ));
        }
        Ok(())
    }

    /// Drains any concrete deferred smartmatches, tuple-index projections, and
    /// multi-parameter wanted-constraint improvements across all active stack
    /// frames in a `unify_steps`-metered fixed-point loop when outside
    /// speculative backtracking (`trail_depth == 0`).
    /// Never call destructively when `trail_depth > 0`; callers inside a
    /// speculative trail must use a non-destructive probe instead.
    pub(super) fn drain_all_concrete_smartmatches(&mut self, span: &Span) -> Result<(), Syntax> {
        debug_assert_eq!(self.arena.trail_depth, 0);
        loop {
            let ti_changed = self.drain_active_tuple_indices_progress(span)?;
            let total_pending: usize = self.traits.smartmatch_stack.iter().map(Vec::len).sum();
            let mut sm_changed = false;
            if total_pending > 0 {
                self.charge_pending_smartmatches_cost(span)?;
                let frame_count = self.traits.smartmatch_stack.len();
                for idx in (0..frame_count).rev() {
                    let items = core::mem::take(&mut self.traits.smartmatch_stack[idx]);
                    if items.is_empty() {
                        continue;
                    }
                    let mut wanted = if idx < self.traits.wanted_stack.len() {
                        core::mem::take(&mut self.traits.wanted_stack[idx])
                    } else {
                        Vec::new()
                    };
                    let remaining =
                        self.drain_resolved_smartmatches_progress(items, &mut wanted, true);
                    if idx < self.traits.wanted_stack.len() {
                        let extra = core::mem::replace(&mut self.traits.wanted_stack[idx], wanted);
                        self.traits.wanted_stack[idx].extend(extra);
                    } else if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                        top_w.extend(wanted);
                    } else if !wanted.is_empty() {
                        self.traits.wanted_stack.push(wanted);
                    }
                    let (still_pending, changed) = remaining?;
                    if changed {
                        sm_changed = true;
                    }
                    self.traits.smartmatch_stack[idx] = still_pending;
                }
            }
            let mut wanted_changed = false;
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
                    wanted_changed = true;
                }
            }
            let any_changed = ti_changed || sm_changed || wanted_changed;
            if !any_changed {
                break;
            }
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                1,
                "Type inference exceeded unification complexity limit while resolving smartmatches",
                span,
            )?;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn is_persisted_session_impl(&self, idx: usize, imp: &ImplDef) -> bool {
        !self.traits.session_use_impl_indices.contains(&idx)
            && self
                .scopes
                .session_impl_deps
                .get(&imp.dict_field_name)
                .is_none_or(|c| !c.overflowed)
    }

    /// Returns `Some((2, has_effect_param))` when the 2-parameter `Accepts`
    /// smartmatch trait (or at least one `impl Accepts` / given `Accepts` dict)
    /// is in lexical scope.
    ///
    /// When a REPL session dependency capture frame is active and `Accepts`
    /// availability succeeds solely via an unpersisted session `TraitDef` or
    /// solely via unpersisted `impl`s (with no persisted `Accepts` `TraitDef`,
    /// persisted `impl Accepts`, or local `GivenDict`), marks the capture frame
    /// overflowed so the dependent declaration retires cleanly instead of
    /// breaking subsequent prompts.
    pub(super) fn accepts_trait_arity_and_eff(&mut self) -> Option<(usize, bool)> {
        let (res, unpersisted_only) = if let Some(td) = self.lookup_trait_def_any("Accepts") {
            if td.param_count == 2 {
                let unpersisted_only = td.is_unpersisted_session_trait();
                (Some((2, td.has_effect_param)), unpersisted_only)
            } else {
                (None, false)
            }
        } else {
            let has_given = self
                .traits
                .given_dicts
                .iter()
                .any(|g| g.trait_name == "Accepts");
            let mut has_persisted_impl = false;
            let mut has_unpersisted_impl = false;
            if let Some(indices) = self.traits.impl_by_trait.get("Accepts") {
                for &idx in indices {
                    let imp = &self.traits.impl_defs[idx];
                    if self.is_persisted_session_impl(idx, imp) {
                        has_persisted_impl = true;
                        break;
                    } else {
                        has_unpersisted_impl = true;
                    }
                }
            }
            if has_given || has_persisted_impl {
                (Some((2, true)), false)
            } else if has_unpersisted_impl {
                (Some((2, true)), true)
            } else {
                (None, false)
            }
        };
        if unpersisted_only && !self.scopes.session_dep_capture_stack.is_empty() {
            self.mark_session_dep_capture_overflow();
        }
        res
    }

    pub(super) fn is_ty_var_above_level(&self, id: TyVarId, outer_level: usize) -> bool {
        matches!(
            self.arena.ty_vars.get(id.0),
            Some(super::TyVarState::Unbound { level, .. }) if *level > outer_level
        )
    }

    pub(super) fn ty_has_var_below_idx(&self, ty: &Ty, idx: usize) -> bool {
        let opts = super::walk::TyDagWalkOpts::default_depth().with_record_constraints(false);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(ev, super::walk::TyDagEvent::UnboundTyVar(id, _) if id.0 < idx)
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_wanted_constraint(
        &mut self,
        trait_name: String,
        ty: Ty,
        effect: Option<EffectRow>,
        span: Span,
        method_name: Option<String>,
        method_ty: Option<Ty>,
        eq_sig_filter: EqSigFilter,
    ) -> usize {
        self.push_wanted_constraint_full(
            trait_name,
            ty,
            effect,
            span,
            method_name,
            method_ty,
            None,
            None,
            eq_sig_filter,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_wanted_constraint_to(
        &mut self,
        trait_name: String,
        ty: Ty,
        effect: Option<EffectRow>,
        span: Span,
        method_name: Option<String>,
        origin_id: Option<usize>,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
        eq_sig_filter: EqSigFilter,
    ) -> usize {
        self.push_wanted_constraint_full(
            trait_name,
            ty,
            effect,
            span,
            method_name,
            None,
            origin_id,
            wanted_out,
            eq_sig_filter,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn push_wanted_constraint_full(
        &mut self,
        trait_name: String,
        ty: Ty,
        effect: Option<EffectRow>,
        span: Span,
        method_name: Option<String>,
        method_ty: Option<Ty>,
        origin_id: Option<usize>,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
        eq_sig_filter: EqSigFilter,
    ) -> usize {
        let id = self.alloc_constraint_id();
        let wc = WantedConstraint {
            id,
            origin_id: origin_id.unwrap_or(id),
            trait_name,
            ty,
            effect,
            span,
            method_name,
            method_ty,
            eq_sig_filter,
        };
        if let Some(out) = wanted_out {
            out.push(wc);
        } else if let Some(frame) = self.traits.wanted_stack.last_mut() {
            frame.push(wc);
        } else {
            self.traits.wanted_stack.push(vec![wc]);
        }
        id
    }

    /// Registers a static single-parameter trait (`trait Describe a { ... }` or
    /// effect-parameterized `trait Render a can e { ... }`).
    pub(super) fn infer_trait(
        &mut self,
        decl: &TraitDecl<UniqueSymbol>,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        if crate::common::is_reserved_builtin_type_name(&decl.name) {
            return Err(Syntax::error(
                &format!("Cannot name a trait after built-in type `{}`", decl.name),
                &decl.sym.span,
            ));
        }

        let mut method_defs = Vec::with_capacity(decl.methods.len());
        let mut bound_schemes = Vec::with_capacity(decl.methods.len());

        for m in &decl.methods {
            self.arena.level += 1;
            let mut param_var_ids = Vec::with_capacity(decl.params.len());
            let mut scope = HashMap::new();
            for (p_sym, _) in &decl.params {
                let param_var = self.fresh_ty_var(VarKind::Any);
                let param_var_id = match param_var {
                    Ty::Var(id) => id,
                    _ => unreachable!(),
                };
                scope.insert(*p_sym, param_var);
                param_var_ids.push(param_var_id);
            }
            let eff_var_id = decl.effect_param.as_ref().map(|_| self.fresh_effect_row_var());
            self.push_ann_scope(scope);
            if let (Some((eff_sym, _)), Some(ev)) = (&decl.effect_param, eff_var_id) {
                self.insert_ann_eff(*eff_sym, ev);
            }
            let resolved = self.resolve_type_expr(&m.ty);
            self.pop_ann_scope();
            let resolved = match resolved {
                Ok(ty) => ty,
                Err(err) => {
                    self.arena.level -= 1;
                    return Err(err);
                }
            };
            self.arena.level -= 1;

            for ((_, pname), &pvid) in decl.params.iter().zip(param_var_ids.iter()) {
                if !self.ty_mentions_var(&resolved, pvid) {
                    return Err(Syntax::error(
                        &format!(
                            "Trait method `{}.{}` must reference trait type parameter `{}`",
                            decl.name, m.name, pname
                        ),
                        &m.ty.span,
                    ));
                }
            }

            let mut scheme = self.generalize_checked(&resolved, &m.ty.span)?;
            if let Some(ev) = eff_var_id {
                if !scheme.row_vars.contains(&ev) {
                    scheme.row_vars.push(ev);
                }
            }
            // Any trait method whose signature explicitly mentions `Condition`
            // (`raise`) or `Warning` (`warn`) may forward any type or row
            // parameter into that dynamic escape channel.
            if self.ty_mentions_condition_or_warning(&resolved) {
                scheme.escape_sink_ty_vars = scheme.ty_vars.iter().map(|(id, _)| *id).collect();
                scheme.escape_sink_row_vars = scheme.row_vars.clone();
            }
            let param_syms: Vec<SharedSymbol> = decl.params.iter().map(|(s, _)| *s).collect();
            let eff_sym = decl.effect_param.as_ref().map(|(s, _)| *s);
            let portable_sig = self.qualify_portable_type_expr(
                PortableTypeExpr::from_type_expr(&m.ty.item, &param_syms, eff_sym),
                ("", ""),
                &m.ty.span,
            )?;
            bound_schemes.push((
                m.sym.item,
                m.name.clone(),
                scheme,
                param_var_ids,
                eff_var_id,
            ));
            method_defs.push((m.name.clone(), portable_sig));
        }

        if self.local_decl_scope_depth() == 0 {
            if let Some(frame) = self.scopes.local_declared_traits_stack.last_mut() {
                frame.insert(decl.name.clone());
            }
        }
        let unpersisted_session_trait = self.is_session_root_decl_scope()
            && (!self.is_session_root_level() || !is_direct_root_stmt);
        if unpersisted_session_trait && !self.scopes.session_dep_capture_stack.is_empty() {
            self.mark_session_dep_capture_overflow();
        }
        let origin_id = self.traits.next_trait_origin_id;
        self.traits.next_trait_origin_id = self
            .traits
            .next_trait_origin_id
            .saturating_add(1)
            .min(TRAIT_ORIGIN_UNPERSISTED_BIT - 1);
        let mut tdef = TraitDef {
            name: decl.name.clone(),
            param_count: decl.params.len(),
            has_effect_param: decl.effect_param.is_some(),
            methods: method_defs,
            origin_id,
        };
        tdef.set_unpersisted_session_trait(unpersisted_session_trait);
        let trait_eq_sig_filter = if decl.name == "Eq" {
            if Self::is_canonical_eq_trait_def(&tdef) {
                EqSigFilter::CanonicalOnly
            } else {
                EqSigFilter::NonCanonicalOnly
            }
        } else {
            EqSigFilter::Any
        };
        self.insert_scoped_trait_def(decl.name.clone(), tdef);
        // Bind the trait name marker as `()` so `mod { trait Describe a = ... }`
        // exports `"Describe"` cleanly for `use m.{ Describe, describe }`.
        self.note_non_module_binding(decl.sym.item);
        self.scopes.env.insert(decl.sym.item, Scheme::mono(Ty::Unit));
        for (m_sym, m_name, mut scheme, param_var_ids, eff_var_id) in bound_schemes {
            if !scheme.trait_bounds.iter().any(|b| {
                b.trait_name == decl.name
                    && b.ty_vars == param_var_ids
                    && b.eq_sig_filter == trait_eq_sig_filter
            }) {
                scheme.trait_bounds.push(TraitBound {
                    trait_name: decl.name.clone(),
                    ty_vars: param_var_ids,
                    eff_var: eff_var_id,
                    eq_sig_filter: trait_eq_sig_filter,
                });
            }
            self.note_non_module_binding(m_sym);
            self.scopes.env.insert(m_sym, scheme);
            self.traits.trait_method_syms
                .insert(m_sym, (decl.name.clone(), m_name));
        }

        Ok(())
    }

    /// Type-checks a static trait implementation (`impl [C =>] Trait Target = { ... }`),
    /// enforcing coherence (no duplicate/overlapping impls), rigid Skolem
    /// soundness on generic parameters, exhaustiveness, and full constraint
    /// resolution for all method bodies.
    pub(super) fn infer_impl(
        &mut self,
        decl: &ImplDecl<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
        span: &Span,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        let capture_impl = is_direct_root_stmt && self.is_session_root_level();
        let pre_impl_len = self.traits.impl_defs.len();
        if capture_impl {
            self.push_session_dep_capture(None, None);
        }
        let res = self.infer_impl_inner(decl, eff, span, is_direct_root_stmt);
        if capture_impl {
            if let Some(frame) = self.pop_session_dep_capture() {
                if res.is_ok() {
                    if frame.overflowed {
                        for idx in pre_impl_len..self.traits.impl_defs.len() {
                            self.traits.session_use_impl_indices.insert(idx);
                        }
                    }
                    self.scopes
                        .session_impl_deps
                        .insert(decl.dict_field_name.clone(), frame.into_captured());
                }
            }
        }
        res
    }

    fn infer_impl_inner(
        &mut self,
        decl: &ImplDecl<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
        span: &Span,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        if !self.scopes.session_dep_capture_stack.is_empty()
            && (self
                .traits
                .trait_defs
                .get(&decl.trait_name)
                .is_some_and(TraitDef::is_unpersisted_session_trait)
                || decl.constraints.iter().any(|c| {
                    self.traits
                        .trait_defs
                        .get(&c.trait_name)
                        .is_some_and(TraitDef::is_unpersisted_session_trait)
                }))
        {
            self.mark_session_dep_capture_overflow();
        }
        // Validate method names match the trait definition 1-to-1 while
        // borrowing `self.traits.trait_defs`, and debit the clone cost before
        // copying `TraitDef`.
        let trait_clone_cost = {
            let td = self.traits.trait_defs.get(&decl.trait_name).ok_or_else(|| {
                Syntax::error(
                    &format!(
                        "Unknown trait `{}` in `impl` (declare `trait {}[a] = do ... end` or import it with `use` first)",
                        decl.trait_name, decl.trait_name
                    ),
                    &decl.trait_span,
                )
            })?;

            let sig_names: HashSet<&str> = td.methods.iter().map(|(n, _)| n.as_str()).collect();
            let mut provided: HashSet<&str> = HashSet::new();
            for (m_name, m_span, _) in &decl.methods {
                if !sig_names.contains(m_name.as_str()) {
                    let mut err = Syntax::error(
                        &format!("Trait `{}` has no method `{}`", td.name, m_name),
                        m_span,
                    );
                    if let Some(best) = crate::compiler::syntax::closest_ident_suggestion(
                        m_name,
                        sig_names.iter().copied(),
                    ) {
                        err = err.with_hint(format!("did you mean `{}`?", best));
                    }
                    return Err(err);
                }
                provided.insert(m_name.as_str());
            }
            let missing: Vec<String> = td
                .methods
                .iter()
                .filter(|(req_name, _)| !provided.contains(req_name.as_str()))
                .map(|(req_name, _)| format!("`{}`", req_name))
                .collect();
            if !missing.is_empty() {
                let msg = if missing.len() == 1 {
                    format!(
                        "Missing implementation of method {} in `impl {}`",
                        missing[0], td.name
                    )
                } else {
                    format!(
                        "Missing implementation of methods {} in `impl {}`",
                        missing.join(", "),
                        td.name
                    )
                };
                return Err(Syntax::error(&msg, span));
            }
            Self::trait_def_clone_cost_capped(td, self.limits.resolve_type_budget.saturating_add(1))
        };
        Self::debit_resolve_type_budget(
            &mut self.limits.resolve_type_budget,
            trait_clone_cost,
            span,
        )?;
        let trait_def = self.traits.trait_defs.get(&decl.trait_name).cloned().ok_or_else(|| {
            Syntax::error(
                &format!(
                    "Unknown trait `{}` in `impl` (declare `trait {}[a] = do ... end` or import it with `use` first)",
                    decl.trait_name, decl.trait_name
                ),
                &decl.trait_span,
            )
        })?;
        let sig_map: HashMap<&str, &PortableTypeExpr> = trait_def
            .methods
            .iter()
            .map(|(n, te)| (n.as_str(), te))
            .collect();

        // Recursively reject set-theoretic unions, intersections, negations,
        // `Never`, and singleton literals anywhere inside an `impl` target so
        // `impl_targets_overlap` stays complete and sound.
        fn contains_forbidden_impl_type(te: &TypeExpr) -> bool {
            match te {
                TypeExpr::Union(_)
                | TypeExpr::Intersection(_)
                | TypeExpr::InferIntersection
                | TypeExpr::Neg(_)
                | TypeExpr::Never
                | TypeExpr::LitBool(_)
                | TypeExpr::LitInt(_)
                | TypeExpr::LitString(_)
                | TypeExpr::LitKeyword(_) => true,
                TypeExpr::Tuple(xs) | TypeExpr::Named(_, xs) => {
                    xs.iter().any(|x| contains_forbidden_impl_type(&x.item))
                }
                TypeExpr::List(inner) => contains_forbidden_impl_type(&inner.item),
                TypeExpr::Record { fields, .. } => fields
                    .iter()
                    .any(|(_, v)| contains_forbidden_impl_type(&v.item)),
                TypeExpr::Function { arg, ret, .. } => {
                    contains_forbidden_impl_type(&arg.item)
                        || contains_forbidden_impl_type(&ret.item)
                }
                TypeExpr::Constrained { has_fields, ty, .. } => {
                    contains_forbidden_impl_type(&ty.item)
                        || has_fields.iter().any(|hf| {
                            hf.fields
                                .iter()
                                .any(|(_, v)| contains_forbidden_impl_type(&v.item))
                        })
                }
                _ => false,
            }
        }

        // Reject bare type-variable target (`impl Describe for a`) and enforce
        // exact single-param (`for T`) vs multi-param (`for [T1, T2, ...]`) arity.
        if trait_def.param_count > 1 {
            if !decl.target_is_multi {
                return Err(Syntax::error(
                    &format!(
                        "Trait `{}` takes {} type parameters; write `impl {} for [T1, T2, ...]`",
                        decl.trait_name,
                        trait_def.param_count,
                        decl.trait_name
                    ),
                    &decl.target.span,
                ));
            }
            match &decl.target.item {
                TypeExpr::Tuple(elems) if elems.len() == trait_def.param_count => {
                    if elems
                        .iter()
                        .all(|e| matches!(e.item, TypeExpr::Var(_) | TypeExpr::Wildcard))
                    {
                        return Err(Syntax::error(
                            &format!(
                                "Blanket `impl {}` over unconstrained type variables is not permitted; specify at least one concrete or parametric target type",
                                decl.trait_name
                            ),
                            &decl.target.span,
                        ));
                    }
                    for elem in elems {
                        if contains_forbidden_impl_type(&elem.item) {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot implement trait `{}` for a set-theoretic union, intersection, negation, or singleton type; implement `{}` for concrete base types instead",
                                    decl.trait_name, decl.trait_name
                                ),
                                &elem.span,
                            ));
                        }
                    }
                }
                _ => {
                    return Err(Syntax::error(
                        &format!(
                            "Trait `{}` takes {} type parameters; write `impl {} for [T1, T2, ...]`",
                            decl.trait_name,
                            trait_def.param_count,
                            decl.trait_name
                        ),
                        &decl.target.span,
                    ));
                }
            }
        } else {
            if decl.target_is_multi {
                return Err(Syntax::error(
                    &format!(
                        "Trait `{}` takes 1 type parameter; write `impl {} for T`",
                        decl.trait_name, decl.trait_name
                    ),
                    &decl.target.span,
                ));
            }
            if matches!(decl.target.item, TypeExpr::Var(_) | TypeExpr::Wildcard) {
                return Err(Syntax::error(
                    &format!(
                        "Blanket `impl {}` over an unconstrained type variable is not permitted; implement for a concrete or parametric type (e.g. `Int`, `List[a]`, `Tree[a]`)",
                        decl.trait_name
                    ),
                    &decl.target.span,
                ));
            }
            if contains_forbidden_impl_type(&decl.target.item) {
                return Err(Syntax::error(
                    &format!(
                        "Cannot implement trait `{}` for a set-theoretic union, intersection, negation, or singleton type; implement `{}` for concrete base types instead",
                        decl.trait_name, decl.trait_name
                    ),
                    &decl.target.span,
                ));
            }
        }

        // Validate optional `can ...` effect clause on `impl` header against trait definition.
        let (impl_eff_tags, mut eff_param_syms, effect_tail_var): (
            Vec<EffectTag>,
            Vec<SharedSymbol>,
            Option<usize>,
        ) = match (trait_def.has_effect_param, &decl.effect) {
            (false, Some(_)) => {
                return Err(Syntax::error(
                    &format!(
                        "Trait `{}` is not effect-parameterized; remove `can ...` from `impl` or declare `trait {}[a] can e`",
                        decl.trait_name, decl.trait_name
                    ),
                    &decl.target.span,
                ));
            }
            (false, None) | (true, None) => (Vec::new(), Vec::new(), None),
            (true, Some(eff_row)) => {
                self.debit_effect_tag_names_cost(&eff_row.tags, &decl.target.span)?;
                let tags: Vec<EffectTag> = self
                    .resolve_effect_tag_names(&eff_row.tags, &decl.target.span)?
                    .into_iter()
                    .collect();
                match eff_row.tail {
                    TypeEffectTail::Closed => (tags, Vec::new(), None),
                    TypeEffectTail::OpenVar(sym) => (tags, vec![sym], Some(0)),
                }
            }
        };

        // Collect free lowercase type variables and target-only effect variables
        // appearing anywhere inside `decl.target` in deterministic order.
        let mut param_syms: Vec<SharedSymbol> = Vec::new();
        collect_type_expr_vars(&decl.target.item, &mut param_syms);
        collect_type_expr_eff_vars(&decl.target.item, &mut eff_param_syms);

        if decl.constraints.len() > super::MAX_CONSTRAINTS_PER_DECL {
            return Err(Syntax::error(
                &format!(
                    "Too many trait constraints on `impl {}` ({}, maximum is {})",
                    decl.trait_name,
                    decl.constraints.len(),
                    super::MAX_CONSTRAINTS_PER_DECL
                ),
                &decl.trait_span,
            ));
        }

        // Validate every `impl` constraint (`TraitC v1 [v2 ...] [can ...]`).
        let mut template_constraints: Vec<(String, Vec<usize>, ConstraintEffect, EqSigFilter)> =
            Vec::with_capacity(decl.constraints.len());
        for c in &decl.constraints {
            let Some((
                c_param_count,
                c_has_effect_param,
                c_trait_canonical_name,
                c_has_canonical_eq_sig,
            )) = self.traits.trait_defs.get(&c.trait_name).map(|td| {
                (
                    td.param_count,
                    td.has_effect_param,
                    td.name.clone(),
                    td.name == "Eq" && Self::is_canonical_eq_trait_def(td),
                )
            }) else {
                return Err(Syntax::error(
                    &format!("Unknown trait `{}` in `impl` constraint", c.trait_name),
                    &c.span,
                ));
            };
            if c.type_vars.len() != c_param_count {
                return Err(Syntax::error(
                    &format!(
                        "Trait `{}` in `impl` constraint takes {} type parameter(s), found {}",
                        c.trait_name,
                        c_param_count,
                        c.type_vars.len()
                    ),
                    &c.span,
                ));
            }
            let mut p_idxs = Vec::with_capacity(c.type_vars.len());
            for &tv in &c.type_vars {
                let Some(p_idx) = param_syms.iter().position(|&s| s == tv) else {
                    return Err(Syntax::error(
                        &format!(
                            "Constraint `{}` references a type variable not present in the `impl` target type",
                            c.trait_name
                        ),
                        &c.span,
                    ));
                };
                p_idxs.push(p_idx);
            }
            let c_eff = match (c_has_effect_param, &c.effect) {
                (false, Some(_)) => {
                    return Err(Syntax::error(
                        &format!(
                            "Trait `{}` in `impl` constraint is not effect-parameterized",
                            c.trait_name
                        ),
                        &c.span,
                    ));
                }
                (false, None) => ConstraintEffect::None,
                (true, None) => ConstraintEffect::Pure,
                (true, Some(eff_row)) => match eff_row.tail {
                    TypeEffectTail::Closed => {
                        self.debit_effect_tag_names_cost(&eff_row.tags, &c.span)?;
                        let tags: Vec<EffectTag> = self
                            .resolve_effect_tag_names(&eff_row.tags, &c.span)?
                            .into_iter()
                            .collect();
                        if tags.is_empty() {
                            ConstraintEffect::Pure
                        } else {
                            ConstraintEffect::Concrete(tags)
                        }
                    }
                    TypeEffectTail::OpenVar(ev_sym) if eff_row.tags.is_empty() => {
                        let Some(e_idx) = eff_param_syms.iter().position(|&s| s == ev_sym) else {
                            return Err(Syntax::error(
                                &format!(
                                    "Effect variable in constraint `{}` must appear in the `impl {}` header's `can ...` clause",
                                    c.trait_name, decl.trait_name
                                ),
                                &c.span,
                            ));
                        };
                        ConstraintEffect::Param(e_idx)
                    }
                    _ => {
                        return Err(Syntax::error(
                            &format!(
                                "Constraint `{}` must specify a pure, concrete, or named effect variable (e.g. `{}[a] can e`)",
                                c.trait_name, c.trait_name
                            ),
                            &c.span,
                        ));
                    }
                },
            };
            let c_eq_sig_filter = if c_trait_canonical_name == "Eq" {
                if c_has_canonical_eq_sig {
                    EqSigFilter::CanonicalOnly
                } else {
                    EqSigFilter::NonCanonicalOnly
                }
            } else {
                EqSigFilter::Any
            };
            template_constraints.push((c_trait_canonical_name, p_idxs, c_eff, c_eq_sig_filter));
        }

        // Build normalized template target type (with `Ty::Var(TyVarId(i))` for each param
        // and `RowVarId(j)` for each `impl` effect parameter referenced in function targets).
        let mut tmpl_scope = HashMap::new();
        for (idx, &p_sym) in param_syms.iter().enumerate() {
            tmpl_scope.insert(p_sym, Ty::Var(TyVarId(idx)));
        }
        let mut tmpl_eff_rv_to_idx: HashMap<RowVarId, usize> = HashMap::new();
        self.push_ann_scope(tmpl_scope);
        for (idx, &ev_sym) in eff_param_syms.iter().enumerate() {
            let rv = self.fresh_effect_row_var();
            tmpl_eff_rv_to_idx.insert(rv, idx);
            self.insert_ann_eff(ev_sym, rv);
        }
        let prev_open_as_row = self.limits.resolve_open_record_as_row;
        self.limits.resolve_open_record_as_row = true;
        let target_template_raw = self.resolve_type_expr(&decl.target);
        self.limits.resolve_open_record_as_row = prev_open_as_row;
        self.pop_ann_scope();
        let target_template =
            self.normalize_template_ty(&target_template_raw?, param_syms.len(), &tmpl_eff_rv_to_idx);

        if trait_def.param_count > 1 {
            match &target_template {
                Ty::Tuple(elems) if elems.len() == trait_def.param_count => {
                    if elems.iter().all(|e| matches!(e, Ty::Var(_))) {
                        return Err(Syntax::error(
                            &format!(
                                "Blanket `impl {}` over unconstrained type variables is not permitted; specify at least one concrete or parametric target type",
                                decl.trait_name
                            ),
                            &decl.target.span,
                        ));
                    }
                }
                _ => {
                    return Err(Syntax::error(
                        &format!(
                            "Trait `{}` takes {} type parameters; write `impl {} for [T1, T2, ...]`",
                            decl.trait_name, trait_def.param_count, decl.trait_name
                        ),
                        &decl.target.span,
                    ));
                }
            }
        } else if matches!(target_template, Ty::Var(_)) {
            return Err(Syntax::error(
                &format!(
                    "Blanket `impl {}` over an unconstrained type variable is not permitted; implement for a concrete or parametric type (e.g. `Int`, `List[a]`, `Tree[a]`)",
                    decl.trait_name
                ),
                &decl.target.span,
            ));
        }

        // Post-expansion validation: transparent `type` aliases and contract
        // types have now been expanded into `target_template`, so re-check
        // forbidden set-theoretic/singleton types under a single shared
        // `RepWalkCtx` and propagate consumed work into `unify_steps`.
        let mut forbidden_ctx = RepWalkCtx::with_budget(FORBIDDEN_IMPL_WALK_BUDGET);
        let has_forbidden =
            self.ty_contains_forbidden_impl_type(&target_template, &mut forbidden_ctx, 0);
        let forbidden_steps = forbidden_ctx.consumed_steps(FORBIDDEN_IMPL_WALK_BUDGET);
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            forbidden_steps,
            "Type inference exceeded unification complexity limit while validating trait `impl` target",
            &decl.target.span,
        )?;
        if has_forbidden {
            return Err(Syntax::error(
                &format!(
                    "Cannot implement trait `{}` for a set-theoretic union, intersection, negation, or singleton type; implement `{}` for concrete base types instead",
                    decl.trait_name, decl.trait_name
                ),
                &decl.target.span,
            ));
        }

        let has_canonical_eq_sig =
            trait_def.name == "Eq" && Self::is_canonical_eq_trait_def(&trait_def);

        // Static coherence check: reject duplicate or overlapping impls in scope,
        // isolating canonical `trait Eq` from shadowed non-canonical `trait Eq`
        // families and using set-theoretic linear overlap for canonical `Eq`.
        let is_eq_trait = trait_def.name == "Eq";
        let is_canon_eq = is_eq_trait && has_canonical_eq_sig;
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            super::cost::str_cost(&trait_def.name),
            "Type inference exceeded unification complexity limit while checking trait `impl` coherence",
            &decl.target.span,
        )?;
        if is_canon_eq {
            let bucket_len = self.traits.impl_by_trait.get("Eq").map_or(0, Vec::len);
            for pos in 0..bucket_len {
                let idx = self.traits.impl_by_trait.get("Eq").unwrap()[pos];
                if !self.traits.impl_defs[idx].has_canonical_eq_sig {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1,
                        "Type inference exceeded unification complexity limit while checking trait `impl` coherence",
                        &decl.target.span,
                    )?;
                    continue;
                }
                let existing = Arc::clone(&self.traits.impl_defs[idx]);
                let scan_cost =
                    Self::eq_head_scan_cost(&existing.target_template, &target_template);
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    scan_cost,
                    "Type inference exceeded unification complexity limit while checking trait `impl` coherence",
                    &decl.target.span,
                )?;
                if self.canonical_eq_impl_overlaps_target(
                    &existing.target_template,
                    &target_template,
                    &decl.target.span,
                )? {
                    return Err(Syntax::error(
                        &format!(
                            "Duplicate or overlapping `impl` of trait `{}` for `{}`",
                            trait_def.name,
                            self.format_impl_target_for_trait(&trait_def.name, &target_template)
                        ),
                        &decl.target.span,
                    ));
                }
            }
        } else {
            let mut target_cost_cache: Option<usize> = None;
            if let Some(bucket) = self.traits.impl_by_trait.get(&trait_def.name) {
                for &idx in bucket.as_slice() {
                    let existing = &self.traits.impl_defs[idx];
                    if is_eq_trait && existing.has_canonical_eq_sig {
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1,
                            "Type inference exceeded unification complexity limit while checking trait `impl` coherence",
                            &decl.target.span,
                        )?;
                        continue;
                    }
                    let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cap = rem.saturating_add(1);
                    let target_cost = *target_cost_cache
                        .get_or_insert_with(|| super::cost::ty_cost_capped(&target_template, cap));
                    let existing_cost =
                        super::cost::ty_cost_capped(&existing.target_template, cap);
                    let overlap_cost = existing_cost.saturating_add(target_cost).max(1);
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        overlap_cost,
                        "Type inference exceeded unification complexity limit while checking trait `impl` coherence",
                        &decl.target.span,
                    )?;
                    if self.impl_targets_overlap(
                        &existing.target_template,
                        existing.param_count,
                        &target_template,
                        param_syms.len(),
                    ) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate or overlapping `impl` of trait `{}` for `{}`",
                                trait_def.name,
                                self.format_impl_target_for_trait(
                                    &trait_def.name,
                                    &target_template
                                )
                            ),
                            &decl.target.span,
                        ));
                    }
                }
            }
        }

        // Enter a fresh skolem lexical level BEFORE allocating rigid type, row,
        // and effect skolems so outer-level unification variables and `mut`
        // bindings can never capture or leak any `impl`-scoped rigid parameter.
        let pre_mut_len = self.scopes.live_mut_syms.len();
        let outer_level = self.arena.level;
        self.arena.level += 1;

        let impl_body_res = (|| -> Result<_, Syntax> {
            let pre_impl_skolem_id = self.arena.next_skolem_id;
            let pre_impl_row_vars = self.arena.row_vars.len();
            // Create rigid Skolem effect tags for any quantified effect parameter in the
            // `impl` header BEFORE resolving `skolem_target` so function-typed targets
            // referencing `can e` share the exact same rigid Skolem effect row.
            let mut skolem_eff_rows: Vec<EffectRow> = Vec::with_capacity(eff_param_syms.len());
            let mut skolem_eff_tags: Vec<EffectTag> = Vec::with_capacity(eff_param_syms.len());
            for idx in 0..eff_param_syms.len() {
                let sk_tag = self.fresh_effect_tag(format!("e{}", idx));
                self.effects
                    .skolem_effect_levels
                    .insert(sk_tag.id, self.arena.level);
                skolem_eff_rows.push(EffectRow::from_tags(
                    core::iter::once(sk_tag.clone()).collect(),
                    None,
                ));
                skolem_eff_tags.push(sk_tag);
            }

            // Create rigid Skolems for every generic parameter in the target type so
            // method bodies cannot unsoundly assume `a = Int` or arbitrary fields.
            let mut skolem_scope = HashMap::new();
            let mut skolem_tys = Vec::with_capacity(param_syms.len());
            for (idx, &p_sym) in param_syms.iter().enumerate() {
                let sk = self.fresh_skolem(&format!("t{}", idx));
                skolem_scope.insert(p_sym, sk.clone());
                skolem_tys.push(sk);
            }
            self.push_ann_scope(skolem_scope);
            for (idx, &ev_sym) in eff_param_syms.iter().enumerate() {
                let bound_rv = self.fresh_effect_row_var();
                self.set_row_var_checked(
                    bound_rv,
                    super::RowVarState::LinkEffect(skolem_eff_rows[idx].clone()),
                    &decl.target.span,
                )?;
                self.insert_ann_eff(ev_sym, bound_rv);
            }
            let pre_target_ty_vars = self.arena.ty_vars.len();
            let pre_target_row_vars = self.arena.row_vars.len();
            let prev_open_as_row = self.limits.resolve_open_record_as_row;
            self.limits.resolve_open_record_as_row = true;
            let skolem_target_res = self.resolve_type_expr(&decl.target);
            self.limits.resolve_open_record_as_row = prev_open_as_row;
            self.pop_ann_scope();
            let skolem_target_raw = skolem_target_res?;
            self.skolemize_fresh_vars_in_ty(
                &skolem_target_raw,
                pre_target_ty_vars,
                pre_target_row_vars,
                "tr",
                &mut skolem_eff_tags,
                &decl.target.span,
            )?;
            let skolem_target = self.resolve_ty(&skolem_target_raw);

            // Allocate synthetic local method symbols inside this impl block so
            // direct recursive/mutual calls resolve cleanly without extra allocations.
            let mut method_syms_vec = Vec::with_capacity(decl.methods.len());
            let mut method_syms_map = HashMap::new();
            for (m_name, _, _) in &decl.methods {
                let sym = UniqueSymbol(self.traits.next_synthetic_sym);
                self.traits.next_synthetic_sym += 1;
                method_syms_vec.push((m_name.clone(), sym));
                method_syms_map.insert(m_name.clone(), sym);
            }

            let impl_skolem_eff: Option<EffectRow> = trait_def.has_effect_param.then(|| {
                let mut all_tags: BTreeSet<EffectTag> = impl_eff_tags.iter().cloned().collect();
                if let Some(e_idx) = effect_tail_var {
                    all_tags.insert(skolem_eff_tags[e_idx].clone());
                }
                EffectRow::from_tags(all_tags, None)
            });

            // Register the new `ImplDef` BEFORE checking bodies (enabling polymorphic
            // recursion on nested types like `Tree (Tree a)`).
            let origin_mod = self.effects.module_id.unwrap_or(ModuleId::LOCAL);
            let pre_impl_len = self.traits.impl_defs.len();
            let is_canonical_eq = has_canonical_eq_sig
                && span.source().is_builtin_std()
                && Self::is_canonical_prelude_eq_target(&target_template);
            let new_impl = ImplDef {
                trait_name: trait_def.name.clone(),
                param_count: param_syms.len(),
                target_template,
                effect_tags: impl_eff_tags,
                effect_param_count: eff_param_syms.len(),
                effect_tail_var,
                constraints: template_constraints.clone(),
                access: DictAccess::Local(decl.dict_sym),
                dict_field_name: decl.dict_field_name.clone(),
                origin: (origin_mod, decl.dict_field_name.clone()),
                has_escape_sink: false,
                is_canonical_eq,
                has_canonical_eq_sig,
            };
            self.push_impl_def(Arc::new(new_impl));
            if self.is_session_root_decl_scope()
                && (!self.is_session_root_level() || !is_direct_root_stmt)
            {
                self.traits.session_use_impl_indices.insert(pre_impl_len);
                if !self.scopes.session_dep_capture_stack.is_empty() {
                    self.mark_session_dep_capture_overflow();
                }
            }

            // Push local given dictionaries (for each `impl` constraint) and active self-impl.
            let mut impl_param_syms = Vec::with_capacity(template_constraints.len());
            let prev_givens_len = self.traits.given_dicts.len();
            let given_constraint_start_id = self.traits.next_constraint_id;
            for (c_trait, p_idxs, c_eff, c_eq_sig_filter) in &template_constraints {
                let p_sym = UniqueSymbol(self.traits.next_synthetic_sym);
                self.traits.next_synthetic_sym += 1;
                impl_param_syms.push(p_sym);
                let given_eff = match c_eff {
                    ConstraintEffect::None => None,
                    ConstraintEffect::Pure => Some(EffectRow::Empty),
                    ConstraintEffect::Param(e_idx) => Some(skolem_eff_rows[*e_idx].clone()),
                    ConstraintEffect::Concrete(tags) => {
                        Some(EffectRow::from_tags(tags.iter().cloned().collect(), None))
                    }
                };
                let target_ty = if p_idxs.len() == 1 {
                    skolem_tys[p_idxs[0]].clone()
                } else {
                    Ty::Tuple(p_idxs.iter().map(|&i| skolem_tys[i].clone()).collect())
                };
                self.traits.given_dicts.push(GivenDict {
                    trait_name: c_trait.clone(),
                    target_ty,
                    effect: given_eff,
                    expr: DictExpr::LocalParam(p_sym),
                    constraint_start_id: given_constraint_start_id,
                    has_canonical_eq_sig: *c_eq_sig_filter == EqSigFilter::CanonicalOnly,
                });
            }
            self.traits.active_self_impls.push(ActiveSelfImpl {
                trait_name: trait_def.name.clone(),
                skolem_target: skolem_target.clone(),
                effect: impl_skolem_eff.clone(),
                method_syms: method_syms_map,
                constraint_start_id: given_constraint_start_id,
                has_canonical_eq_sig,
            });
            self.traits.active_impl_indices.push(pre_impl_len);
            self.traits.active_impl_given_start.push(prev_givens_len);
            let wanted_depth_before = self.traits.wanted_stack.len();
            let ty_vars_before = self.arena.ty_vars.len();
            self.push_wanted_frame();

            let check_res: Result<(), Syntax> = (|| {
                let mut impl_has_escape_sink = false;
                for (m_name, m_span, m_expr) in &decl.methods {
                    let sig_pte = sig_map[m_name.as_str()];
                    let param_tys: Vec<Ty> = if trait_def.param_count == 1 {
                        vec![skolem_target.clone()]
                    } else if let Ty::Tuple(ref elems) = skolem_target {
                        elems.clone()
                    } else {
                        Vec::new()
                    };
                    let eff_rv = match impl_skolem_eff.as_ref() {
                        Some(sk_eff) => {
                            let bound_eff_rv = self.fresh_effect_row_var();
                            self.set_row_var_checked(
                                bound_eff_rv,
                                super::RowVarState::LinkEffect(sk_eff.clone()),
                                m_span,
                            )?;
                            Some(bound_eff_rv)
                        }
                        None => None,
                    };
                    let pre_method_ty_vars = self.arena.ty_vars.len();
                    let pre_method_row_vars = self.arena.row_vars.len();
                    let prev_open_as_row = self.limits.resolve_open_record_as_row;
                    self.limits.resolve_open_record_as_row = true;
                    let expected_ty_res =
                        self.resolve_portable_type_expr(sig_pte, &param_tys, eff_rv, m_span);
                    self.limits.resolve_open_record_as_row = prev_open_as_row;
                    let expected_ty_raw = expected_ty_res?;
                    self.skolemize_fresh_vars_in_ty(
                        &expected_ty_raw,
                        pre_method_ty_vars,
                        pre_method_row_vars,
                        "m",
                        &mut skolem_eff_tags,
                        m_span,
                    )?;
                    let expected_ty = self.resolve_ty(&expected_ty_raw);

                    // Isolate every method expression in its own lexical
                    // declaration + effect scope so nested `impl`,
                    // `trait`, `type`, and `effect` declarations inside a
                    // method body can never leak across methods or out of the
                    // enclosing `impl` declaration.
                    let mut method_has_sink = false;
                    self.with_decl_scope_and_effects_unit(&Ty::Unit, eff, &m_expr.span, |u| {
                        let pre_payloads_len = u.effects.escape_payloads.len();
                        let res = u.infer_or_check_against(m_expr, &expected_ty, eff, &m_expr.span);
                        if res.is_ok()
                            && u.escape_payloads_mention_impl_skolems(
                                pre_payloads_len,
                                pre_impl_skolem_id,
                                pre_impl_row_vars,
                                &skolem_eff_tags,
                            )
                        {
                            method_has_sink = true;
                        }
                        res
                    })?;
                    if method_has_sink {
                        impl_has_escape_sink = true;
                        if let Some(imp) = self.traits.impl_defs.get_mut(pre_impl_len) {
                            Arc::make_mut(imp).has_escape_sink = true;
                        }
                    }
                }

                // Solve every wanted constraint, deferred smartmatch, and deferred tuple index emitted inside the impl body.
                let (mut wanted, smartmatches, tuple_indices) = self.pop_wanted_frame();
                self.default_fractional_vars_above(outer_level);
                let (mut pending_ti, pending_sm) = self.drain_deferred_ti_and_sm_fixed_point(
                    tuple_indices,
                    smartmatches,
                    &mut wanted,
                    false,
                )?;
                for sm in pending_sm {
                    let has_outer_var = self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before)
                        || self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before);
                    if has_outer_var && !self.traits.smartmatch_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                        self.push_deferred_smartmatch(sm);
                    } else {
                        self.clear_smartmatch_site(sm.span.key());
                        self.check_eq_binop_into_wanted(
                            &sm.lhs_ty,
                            &sm.rhs_ty,
                            &sm.span,
                            false,
                            Some(sm.id),
                            Some(&mut wanted),
                        )?;
                    }
                }
                let (rem_ti, _) = self.drain_deferred_ti_and_sm_fixed_point(
                    pending_ti,
                    Vec::new(),
                    &mut wanted,
                    false,
                )?;
                pending_ti = rem_ti;
                let mut unresolved_local_ti = Vec::new();
                for ti in pending_ti {
                    let has_outer_var = self.ty_has_var_below_idx(&ti.target_ty, ty_vars_before)
                        || self.ty_has_var_below_idx(&ti.elem_ty, ty_vars_before);
                    if has_outer_var && !self.traits.tuple_index_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                        self.push_deferred_tuple_index_entry(ti);
                    } else {
                        unresolved_local_ti.push(ti);
                    }
                }
                self.finalize_unresolved_tuple_indices(&unresolved_local_ti)?;
                for wc in wanted {
                    let target = self.resolve_ty_metered(&wc.ty, &wc.span)?;
                    if let Some((dict, uses_sink)) = self.solve_constraint(
                        &wc.trait_name,
                        &target,
                        wc.effect.as_ref(),
                        wc.method_name.as_deref(),
                        wc.eq_sig_filter,
                        &wc.span,
                        0,
                    )? {
                        if uses_sink.triggers_local_note() {
                            self.note_wanted_escape_sink(&wc, &target)?;
                        }
                        if uses_sink.propagates_to_impl()
                            && self.wanted_mentions_impl_skolems(
                                &target,
                                wc.method_ty.as_ref(),
                                wc.effect.as_ref(),
                                pre_impl_skolem_id,
                                pre_impl_row_vars,
                                &skolem_eff_tags,
                            )
                        {
                            impl_has_escape_sink = true;
                            if let Some(imp) = self.traits.impl_defs.get_mut(pre_impl_len) {
                                Arc::make_mut(imp).has_escape_sink = true;
                            }
                        }
                        self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
                    } else if self.ty_has_unbound_var(&target) {
                        if self.wanted_may_hit_escape_sink_impl(&wc)
                            && self.wanted_mentions_impl_skolems(
                                &target,
                                wc.method_ty.as_ref(),
                                wc.effect.as_ref(),
                                pre_impl_skolem_id,
                                pre_impl_row_vars,
                                &skolem_eff_tags,
                            )
                        {
                            impl_has_escape_sink = true;
                        }
                        // Defer constraints referencing outer-scope type variables upward.
                        if let Some(parent) = self.traits.wanted_stack.last_mut() {
                            parent.push(wc);
                            self.mark_session_dep_capture_overflow();
                        } else if self.has_potential_impl_for(
                            &wc.trait_name,
                            &target,
                            0,
                            wc.eq_sig_filter,
                        ) {
                            return Err(Syntax::error(
                                &format!(
                                    "Ambiguous type `{}` for trait `{}` inside `impl {}`",
                                    target, wc.trait_name, decl.trait_name
                                ),
                                &wc.span,
                            ));
                        } else {
                            return Err(Syntax::error(
                                &format!(
                                    "No `impl` of trait `{}` for `{}`",
                                    wc.trait_name, target
                                ),
                                &wc.span,
                            ));
                        }
                    } else {
                        return Err(Syntax::error(
                            &format!(
                                "No `impl` of trait `{}` for `{}`",
                                wc.trait_name, target
                            ),
                            &wc.span,
                        ));
                    }
                }
                if impl_has_escape_sink {
                    if let Some(imp) = self.traits.impl_defs.get_mut(pre_impl_len) {
                        Arc::make_mut(imp).has_escape_sink = true;
                    }
                }
                self.check_no_escaping_impl_effect_skolems(
                    &skolem_eff_tags,
                    eff,
                    pre_mut_len,
                    &decl.target.span,
                )?;
                Ok(())
            })();

            self.traits.active_impl_given_start.pop();
            self.traits.active_impl_indices.pop();
            self.traits.active_self_impls.pop();
            self.traits.given_dicts.truncate(prev_givens_len);
            if let Err(err) = check_res {
                self.truncate_impl_defs(pre_impl_len);
                // Ensure wanted_stack and smartmatch_stack are balanced on early error.
                while self.traits.wanted_stack.len() > wanted_depth_before {
                    self.pop_wanted_frame();
                }
                return Err(err);
            }
            Ok((impl_param_syms, method_syms_vec))
        })();

        self.arena.level -= 1;
        if impl_body_res.is_ok() {
            self.prune_closed_mut_syms_from(pre_mut_len);
        } else {
            self.scopes.live_mut_syms.truncate(pre_mut_len);
        }
        let (impl_param_syms, method_syms_vec) = impl_body_res?;

        self.traits.trait_plan.impl_info.insert(
            decl.dict_sym,
            ImplElabInfo {
                param_syms: impl_param_syms,
                method_syms: method_syms_vec,
            },
        );
        // Bind `dict_sym` as a unit-typed internal marker so module records include it.
        self.note_non_module_binding(decl.dict_sym);
        self.scopes.env.insert(decl.dict_sym, Scheme::mono(Ty::Unit));
        Ok(())
    }

    fn refresh_gen_sets(
        &mut self,
        gen_ty_ids: &mut Vec<TyVarId>,
        gen_row_ids: &mut Vec<RowVarId>,
        outer_level: usize,
        span: &Span,
    ) -> Result<(HashSet<TyVarId>, HashSet<RowVarId>), Syntax> {
        let cost = 1usize
            .saturating_add(gen_ty_ids.len())
            .saturating_add(gen_row_ids.len());
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(cost);
        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while refreshing generalized variables",
                span,
            ));
        }
        let mut new_ty_ids = Vec::with_capacity(gen_ty_ids.len());
        let mut gen_set = HashSet::new();
        let mut extra_row_ids: Vec<RowVarId> = Vec::new();
        for &id in gen_ty_ids.iter() {
            if let Some(root) = self.prune_ty_var_id(id) {
                if matches!(
                    self.arena.ty_vars.get(root.0),
                    Some(super::TyVarState::Unbound { level, .. }) if *level > outer_level
                ) && gen_set.insert(root)
                {
                    new_ty_ids.push(root);
                }
            } else {
                // `id` was linked to a compound type (e.g. `List[c]` during
                // unique-impl improvement); retain any freshly exposed unbound
                // variables strictly above `outer_level`.
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                if rem == 0 {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while refreshing generalized variables",
                        span,
                    ));
                }
                let start_budget = super::MAX_RESOLVE_NODES.min(rem);
                let mut budget = start_budget;
                let mut extra_ty = Vec::new();
                let mut extra_row = Vec::new();
                self.collect_unbound_vars(
                    &Ty::Var(id),
                    outer_level,
                    &mut extra_ty,
                    &mut extra_row,
                    &mut budget,
                );
                let spent = start_budget.saturating_sub(budget);
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(spent);
                if budget == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while refreshing generalized variables",
                        span,
                    ));
                }
                for (eid, _) in extra_ty {
                    if gen_set.insert(eid) {
                        new_ty_ids.push(eid);
                    }
                }
                extra_row_ids.extend(extra_row);
            }
        }

        let mut new_row_ids =
            Vec::with_capacity(gen_row_ids.len().saturating_add(extra_row_ids.len()));
        let mut gen_row_set = HashSet::new();
        for &rv in gen_row_ids.iter().chain(extra_row_ids.iter()) {
            if matches!(
                self.arena.row_vars.get(rv.0),
                Some(super::RowVarState::LinkField(_))
            ) {
                // `rv` was linked to a concrete or extended field row (e.g.
                // `{ x: c_fresh }` during unique-impl improvement); retain any
                // freshly exposed unbound type or row variables above `outer_level`.
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                if rem == 0 {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while refreshing generalized variables",
                        span,
                    ));
                }
                let start_budget = super::MAX_RESOLVE_NODES.min(rem);
                let mut budget = start_budget;
                let mut extra_ty = Vec::new();
                let mut extra_row = Vec::new();
                self.collect_unbound_vars(
                    &Ty::Record(FieldRow::Var(rv)),
                    outer_level,
                    &mut extra_ty,
                    &mut extra_row,
                    &mut budget,
                );
                let spent = start_budget.saturating_sub(budget);
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(spent);
                if budget == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while refreshing generalized variables",
                        span,
                    ));
                }
                for (eid, _) in extra_ty {
                    if gen_set.insert(eid) {
                        new_ty_ids.push(eid);
                    }
                }
                for erv in extra_row {
                    if !self.effects.dynamic_record_rows.contains(&erv)
                        && self.row_level(erv) > outer_level
                        && gen_row_set.insert(erv)
                    {
                        new_row_ids.push(erv);
                    }
                }
            } else if let Some(root) = self.resolve_row_var_id(rv) {
                if !self.effects.dynamic_record_rows.contains(&root)
                    && self.row_level(root) > outer_level
                    && gen_row_set.insert(root)
                {
                    new_row_ids.push(root);
                }
            }
        }
        *gen_ty_ids = new_ty_ids;
        *gen_row_ids = new_row_ids;
        Ok((gen_set, gen_row_set))
    }

    pub(super) fn sync_scheme_after_resolve(
        &mut self,
        scheme: &mut Scheme,
        gen_ty_ids: &[TyVarId],
        gen_set: &HashSet<TyVarId>,
        gen_row_ids: &[RowVarId],
        gen_row_set: &HashSet<RowVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let base_cost = 1usize
            .saturating_add(gen_ty_ids.len())
            .saturating_add(gen_row_ids.len());
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(base_cost);
        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while synchronizing scheme constraints",
                span,
            ));
        }
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        if rem == 0 {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while synchronizing scheme constraints",
                span,
            ));
        }
        let start_budget = super::MAX_RESOLVE_NODES.min(rem);
        let mut budget = start_budget;
        let sync_res: Result<(), Syntax> = (|| {
            let mut new_ty_vars = Vec::with_capacity(gen_ty_ids.len());
            let mut new_rc = Vec::new();
            for &id in gen_ty_ids {
                let kind = match self.arena.ty_vars.get(id.0) {
                    Some(super::TyVarState::Unbound { kind, record, .. }) => {
                        if let Some(rc) = record {
                            let resolved_rc =
                                self.resolve_record_constraint_bounded(rc, &mut budget);
                            if budget == 0 {
                                return Err(Syntax::error(
                                    "Type inference exceeded complexity limit while synchronizing scheme constraints",
                                    span,
                                ));
                            }
                            new_rc.push((id, resolved_rc));
                        }
                        *kind
                    }
                    _ => VarKind::Any,
                };
                new_ty_vars.push((id, kind));
            }

            let mut new_hom = Vec::new();
            let mut new_lacks = Vec::new();
            for &rv in gen_row_ids {
                if let Some(super::RowVarState::UnboundField {
                    homogeneous,
                    lacks,
                    ..
                }) = self.arena.row_vars.get(rv.0)
                {
                    if let Some(elem_ty) = homogeneous {
                        let resolved_elem = self.resolve_ty_bounded(elem_ty, &mut budget);
                        if budget == 0 {
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit while synchronizing scheme constraints",
                                span,
                            ));
                        }
                        new_hom.push((rv, resolved_elem));
                    }
                    if !lacks.is_empty() {
                        let mut lacks_cost = 1usize;
                        for name in lacks {
                            lacks_cost = lacks_cost.saturating_add(Self::ty_str_cost(name));
                            if lacks_cost > budget {
                                break;
                            }
                        }
                        if lacks_cost > budget {
                            budget = 0;
                            return Err(Syntax::error(
                                "Type inference exceeded complexity limit while synchronizing scheme constraints",
                                span,
                            ));
                        }
                        budget -= lacks_cost;
                        new_lacks.push((rv, lacks.clone()));
                    }
                }
            }

            let new_dyn = self
                .collect_dynamic_record_rows_bounded(
                    &scheme.ty,
                    &new_hom,
                    &new_rc,
                    &scheme.dynamic_record_rows,
                    &mut budget,
                )
                .map_err(|()| {
                    Syntax::error(
                        "Type inference exceeded complexity limit while synchronizing scheme constraints",
                        span,
                    )
                })?;

            scheme.ty_vars = new_ty_vars;
            scheme.row_vars = gen_row_ids.to_vec();
            scheme.record_constraints = new_rc;
            scheme.homogeneous_rows = new_hom;
            scheme.lacks_rows = new_lacks;
            scheme.dynamic_record_rows = new_dyn;
            let (escape_sink_ty_vars, escape_sink_row_vars) = self.project_escape_sink_vars(
                &scheme.escape_sink_ty_vars,
                &scheme.escape_sink_row_vars,
                &scheme.ty_vars,
                &scheme.row_vars,
                Some(gen_set),
                Some(gen_row_set),
            );
            scheme.escape_sink_ty_vars = escape_sink_ty_vars;
            scheme.escape_sink_row_vars = escape_sink_row_vars;
            Ok(())
        })();
        let spent = start_budget.saturating_sub(budget);
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(spent);
        sync_res?;
        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while synchronizing scheme constraints",
                span,
            ));
        }
        Ok(())
    }

    /// Solves or generalizes the wanted constraints popped for a `let`-binding
    /// (or final top-level check when `binding_sym` is `None`).
    pub(super) fn resolve_wanted_for_scope(
        &mut self,
        wanted: Vec<WantedConstraint>,
        binding_sym: Option<UniqueSymbol>,
        gen_scheme: Option<&mut Scheme>,
        explicit_bounds: Option<&[(TraitBound, UniqueSymbol)]>,
        is_top_level: bool,
    ) -> Result<Vec<TraitBound>, Syntax> {
        let outer_level = self.arena.level;
        let first_wanted_span = wanted.first().map(|w| w.span.clone());
        let fallback_span = || {
            first_wanted_span
                .clone()
                .unwrap_or_else(|| Span::point(&crate::common::Source::source(""), 0))
        };

        let mut gen_ty_ids: Vec<TyVarId> = gen_scheme
            .as_ref()
            .map(|s| s.ty_vars.iter().map(|(id, _)| *id).collect())
            .unwrap_or_default();
        let mut gen_row_ids: Vec<RowVarId> = gen_scheme
            .as_ref()
            .map(|s| s.row_vars.clone())
            .unwrap_or_default();
        let (mut gen_set, mut gen_row_set) =
            self.refresh_gen_sets(&mut gen_ty_ids, &mut gen_row_ids, outer_level, &fallback_span())?;

        let mut initial_abstracted: Vec<(TraitBound, UniqueSymbol)> = Vec::new();
        if let Some(explicit) = explicit_bounds {
            for (bound, psym) in explicit {
                let mut resolved_ids = Vec::with_capacity(bound.ty_vars.len());
                for &tv in &bound.ty_vars {
                    match self.prune_ty(&Ty::Var(tv)) {
                        Ty::Var(id) if gen_set.contains(&id) => resolved_ids.push(id),
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Constrained type variable in `{}` was specialized to `{}`",
                                    bound.trait_name, other
                                ),
                                &fallback_span(),
                            ));
                        }
                    }
                }
                let resolved_eff = if let Some(ev) = bound.eff_var {
                    let (tags, tail) = self.flatten_effect_row(&EffectRow::Var(ev));
                    match tail {
                        Some(r_ev) if tags.is_empty() && gen_row_set.contains(&r_ev) => Some(r_ev),
                        _ => {
                            return Err(Syntax::error(
                                &format!(
                                    "Constrained effect variable in `{}` was specialized; include `can e` on the function signature",
                                    bound.trait_name
                                ),
                                &fallback_span(),
                            ));
                        }
                    }
                } else {
                    None
                };
                initial_abstracted.push((
                    TraitBound {
                        trait_name: bound.trait_name.clone(),
                        ty_vars: resolved_ids,
                        eff_var: resolved_eff,
                        eq_sig_filter: bound.eq_sig_filter,
                    },
                    *psym,
                ));
            }
        }

        let allow_abstract = !is_top_level && binding_sym.is_some() && explicit_bounds.is_none();

        if gen_scheme.is_some() {
            self.arena.level += 1;
            let improve_res = self.improve_wanted_slice(&wanted);
            self.arena.level = outer_level;
            improve_res?;
        } else {
            self.improve_wanted_slice(&wanted)?;
        }
        if !gen_ty_ids.is_empty() || !gen_row_ids.is_empty() {
            let (refreshed_ty, refreshed_row) = self.refresh_gen_sets(
                &mut gen_ty_ids,
                &mut gen_row_ids,
                outer_level,
                &fallback_span(),
            )?;
            gen_set = refreshed_ty;
            gen_row_set = refreshed_row;
        }

        // Fixpoint reduction: every restart reflects a permanent reduction in
        // `pending` or a monotonic change in generalized variables/rows, bounded
        // by `max_passes` so `TraitBound.ty_vars ⊆ scheme.ty_vars` and
        // `TraitBound.eff_var ∈ scheme.row_vars` always hold upon exit.
        let mut pending: Vec<WantedConstraint> = wanted;
        let mut deferred: Vec<WantedConstraint> = Vec::new();
        let mut abstracted: Vec<(TraitBound, UniqueSymbol)>;
        let mut abstracted_solved: Vec<(WantedConstraint, Ty, DictExpr, SolveSinkKind)> =
            Vec::new();
        let max_passes = pending.len().saturating_mul(2).saturating_add(4);
        let mut passes = 0usize;

        loop {
            passes = passes.saturating_add(1);
            if passes > max_passes {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while resolving trait constraints",
                    &fallback_span(),
                ));
            }
            abstracted = initial_abstracted.clone();
            abstracted_solved.clear();
            let mut restart = false;
            let mut next_pending: Vec<WantedConstraint> = Vec::new();
            let mut iter = pending.into_iter();
            while let Some(wc) = iter.next() {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
                if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while resolving trait constraints",
                        &wc.span,
                    ));
                }
                let target = self.resolve_ty_metered(&wc.ty, &wc.span)?;
                if wc.trait_name == "Eq" {
                    self.traits.last_eq_rejection_hint = None;
                }
                let (solved, used_abstracted) = self.solve_constraint_reducing(
                    &wc.trait_name,
                    &target,
                    wc.effect.as_ref(),
                    wc.method_name.as_deref(),
                    wc.eq_sig_filter,
                    &gen_set,
                    &gen_row_set,
                    allow_abstract,
                    !is_top_level,
                    &mut abstracted,
                    &wc.span,
                    0,
                )?;
                if let Some((dict, uses_sink)) = solved {
                    if used_abstracted {
                        abstracted_solved.push((wc, target, dict, uses_sink));
                    } else {
                        if uses_sink.triggers_local_note() {
                            self.note_wanted_escape_sink(&wc, &target)?;
                        }
                        self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
                    }
                    continue;
                }

                let eff_mentions_gen = match &wc.effect {
                    Some(er) if !gen_row_set.is_empty() => self
                        .effect_row_unbound_tail_metered(er, &wc.span)?
                        .is_some_and(|rv| gen_row_set.contains(&rv)),
                    _ => false,
                };
                let mentions_gen = eff_mentions_gen
                    || self.ty_mentions_any_gen_var(&target, &gen_set, &gen_row_set, &wc.span)?;
                if !is_top_level && explicit_bounds.is_some() && mentions_gen {
                    if wc.trait_name == "Eq"
                        && wc.eq_sig_filter == EqSigFilter::CanonicalOnly
                        && (!self.has_canonical_eq_trait()
                            || initial_abstracted.iter().any(|(b, _)| {
                                b.trait_name == "Eq"
                                    && b.eq_sig_filter != EqSigFilter::CanonicalOnly
                            }))
                    {
                        return Err(Syntax::error(
                            "Cannot satisfy canonical `Eq` constraint for `==` / `!=` because `trait Eq` in this scope does not have the canonical signature `eq :: a -> a -> Bool`",
                            &wc.span,
                        ));
                    }
                    if wc.trait_name == "Eq"
                        && wc.eq_sig_filter == EqSigFilter::NonCanonicalOnly
                        && initial_abstracted.iter().any(|(b, _)| {
                            b.trait_name == "Eq" && b.eq_sig_filter == EqSigFilter::CanonicalOnly
                        })
                    {
                        return Err(Syntax::error(
                            "Cannot satisfy non-canonical `Eq` constraint with the canonical `Eq` bound from this type annotation",
                            &wc.span,
                        ));
                    }
                    if wc.trait_name == "Eq"
                        && wc.eq_sig_filter == EqSigFilter::CanonicalOnly
                        && self.traits.last_eq_rejection_hint.is_some()
                    {
                        return Err(self.make_eq_rejection_error(&target, &wc.span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Missing trait constraint `{}` in explicit type annotation",
                            wc.trait_name
                        ),
                        &wc.span,
                    )
                    .with_hint(format!(
                        "add `{}[...] =>` before the type signature, or omit the annotation to infer constraints",
                        wc.trait_name
                    )));
                }

                let has_deferrable_var = self.ty_has_unbound_var(&target)
                    || (wc.trait_name == "Eq"
                        && self.ty_has_unbound_field_row_at_or_below(&target, outer_level));
                if !is_top_level && has_deferrable_var && !self.traits.wanted_stack.is_empty() {
                    // Clamp any unbound type/effect variables in the deferred
                    // constraint down to the enclosing scope's level so neither
                    // this binding's scheme nor any later sibling binding can
                    // generalize them away without carrying this constraint.
                    self.clamp_levels(&wc.ty, outer_level, &wc.span)?;
                    if let Some(ref er) = wc.effect {
                        self.clamp_effect_row_levels(er, outer_level, &wc.span)?;
                    }
                    let wc_span = wc.span.clone();
                    deferred.push(wc);
                    if !gen_ty_ids.is_empty() || !gen_row_ids.is_empty() {
                        let (new_gen_set, new_gen_row_set) = self.refresh_gen_sets(
                            &mut gen_ty_ids,
                            &mut gen_row_ids,
                            outer_level,
                            &wc_span,
                        )?;
                        let gen_changed =
                            new_gen_set != gen_set || new_gen_row_set != gen_row_set;
                        gen_set = new_gen_set;
                        gen_row_set = new_gen_row_set;
                        if gen_changed && !abstracted_solved.is_empty() {
                            next_pending.extend(
                                abstracted_solved.drain(..).map(|(old_wc, _, _, _)| old_wc),
                            );
                            next_pending.extend(iter);
                            restart = true;
                            break;
                        }
                    }
                    continue;
                }

                if self.ty_has_unbound_var(&target)
                    && self.has_potential_impl_for(
                        &wc.trait_name,
                        &target,
                        0,
                        wc.eq_sig_filter,
                    )
                {
                    return Err(Syntax::error(
                        &format!(
                            "Ambiguous type `{}` for trait `{}` (add a type annotation to select an `impl`)",
                            target, wc.trait_name
                        ),
                        &wc.span,
                    ));
                }
                if wc.trait_name == "Eq" && wc.eq_sig_filter == EqSigFilter::CanonicalOnly {
                    return Err(self.make_eq_rejection_error(&target, &wc.span));
                }
                let mut err = Syntax::error(
                    &format!(
                        "No `impl` of trait `{}` for `{}`",
                        wc.trait_name,
                        self.format_impl_target_for_trait(&wc.trait_name, &target)
                    ),
                    &wc.span,
                );
                if wc.trait_name == "To-String"
                    && matches!(target, Ty::Function { .. } | Ty::Record(_))
                {
                    err = err.with_hint(
                        "use `inspect` for universal debug formatting, or define `impl To-String for ...`",
                    );
                } else if wc.trait_name == "Arith" {
                    err = err.with_hint(
                        "built-in `Arith` impls exist for `Int`, `Rat`, and `Float`; define `impl Arith for ...` for custom numeric types",
                    );
                }
                return Err(err);
            }

            if restart {
                pending = next_pending;
                continue;
            }

            if !gen_ty_ids.is_empty() || !gen_row_ids.is_empty() {
                let (new_gen_set, new_gen_row_set) = self.refresh_gen_sets(
                    &mut gen_ty_ids,
                    &mut gen_row_ids,
                    outer_level,
                    &fallback_span(),
                )?;
                let gen_changed = new_gen_set != gen_set || new_gen_row_set != gen_row_set;
                gen_set = new_gen_set;
                gen_row_set = new_gen_row_set;
                if gen_changed && !abstracted_solved.is_empty() {
                    pending = abstracted_solved
                        .drain(..)
                        .map(|(old_wc, _, _, _)| old_wc)
                        .collect();
                    continue;
                }
            }

            break;
        }

        // Canonicalize and verify every abstracted/explicit bound satisfies
        // `bound.ty_vars ⊆ gen_set` and `bound.eff_var ⊆ gen_row_set`.
        for (bound, _) in &mut abstracted {
            let mut canonical_vars = Vec::with_capacity(bound.ty_vars.len());
            for &tv in &bound.ty_vars {
                match self.prune_ty(&Ty::Var(tv)) {
                    Ty::Var(id) if gen_set.contains(&id) => canonical_vars.push(id),
                    other => {
                        if explicit_bounds.is_some() {
                            return Err(Syntax::error(
                                &format!(
                                    "Constrained type variable in `{}` was specialized to `{}`",
                                    bound.trait_name, other
                                ),
                                &fallback_span(),
                            ));
                        }
                        return Err(Syntax::error(
                            "Internal type error: unquantified trait bound variable after constraint reduction",
                            &fallback_span(),
                        ));
                    }
                }
            }
            bound.ty_vars = canonical_vars;
            if let Some(ev) = bound.eff_var {
                let (tags, tail) = self.flatten_effect_row(&EffectRow::Var(ev));
                match tail {
                    Some(r_ev)
                        if gen_row_set.contains(&r_ev)
                            && (explicit_bounds.is_none() || tags.is_empty()) =>
                    {
                        bound.eff_var = Some(r_ev);
                    }
                    _ if explicit_bounds.is_some() => {
                        return Err(Syntax::error(
                            &format!(
                                "Constrained effect variable in `{}` was specialized; include `can e` on the function signature",
                                bound.trait_name
                            ),
                            &fallback_span(),
                        ));
                    }
                    _ => {
                        bound.eff_var = None;
                    }
                }
            }
        }

        if abstracted.len() > super::MAX_CONSTRAINTS_PER_DECL {
            let err_span = fallback_span();
            return Err(Syntax::error(
                &format!(
                    "Too many trait constraints in type signature ({}, maximum is {})",
                    abstracted.len(),
                    super::MAX_CONSTRAINTS_PER_DECL
                ),
                &err_span,
            ));
        }

        for (wc, target, dict, uses_sink) in abstracted_solved {
            if uses_sink.triggers_local_note() {
                self.note_wanted_escape_sink(&wc, &target)?;
            }
            self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
        }

        if !deferred.is_empty() {
            if self.traits.wanted_stack.len() == 1
                && !self.scopes.session_dep_capture_stack.is_empty()
            {
                self.mark_session_dep_capture_overflow();
            }
            for wc in deferred {
                if (!gen_set.is_empty() || !gen_row_set.is_empty())
                    && self.wanted_may_hit_escape_sink_impl(&wc)
                {
                    self.note_deferred_wanted_gen_escape_sinks(
                        &wc,
                        &wc.ty,
                        &gen_set,
                        &gen_row_set,
                    )?;
                }
                if let Some(parent) = self.traits.wanted_stack.last_mut() {
                    parent.push(wc);
                }
            }
        }

        if let Some(scheme) = gen_scheme {
            self.sync_scheme_after_resolve(
                scheme,
                &gen_ty_ids,
                &gen_set,
                &gen_row_ids,
                &gen_row_set,
                &fallback_span(),
            )?;
        }

        if let Some(sym) = binding_sym {
            if !abstracted.is_empty() {
                let param_syms: Vec<UniqueSymbol> = abstracted.iter().map(|(_, s)| *s).collect();
                self.traits.trait_plan.fn_dict_params.insert(sym, param_syms);
            }
        }
        Ok(abstracted.into_iter().map(|(b, _)| b).collect())
    }

    /// Context-reducing constraint solver used during let-generalization: solves
    /// concrete targets via `impl`s, reuses existing abstracted bounds, and
    /// (when `allow_abstract` is `true`) abstracts bare generalized `Ty::Var`s
    /// into new dictionary parameters (even underneath `impl Describe a => Describe [a]`).
    #[allow(clippy::too_many_arguments)]
    fn solve_constraint_inner(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        mut reduce: Option<&mut ReduceCtx<'_>>,
        span: &Span,
        depth: usize,
        eq_ctx: &mut EqSolveCtx,
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        if eq_ctx.dict_limit_exceeded {
            return Ok(None);
        }
        let max_depth = if trait_name == "Eq" {
            32
        } else {
            MAX_IMPL_SEARCH_DEPTH
        };
        if depth > max_depth {
            return Ok(None);
        }
        let resolved_owned;
        let target: &Ty = if depth == 0 {
            ty
        } else {
            resolved_owned = self.resolve_ty_metered(ty, span)?;
            &resolved_owned
        };

        // 1. Direct zero-allocation self-impl shortcut (recursive / mutual methods).
        if let Some(m_name) = method_name {
            let active_len = self.traits.active_self_impls.len();
            let mut found = None;
            for (pos, active) in self.traits.active_self_impls.iter().enumerate().rev() {
                if active.trait_name == trait_name
                    && active.skolem_target == *target
                    && (trait_name != "Eq"
                        || eq_ctx
                            .eq_sig_filter
                            .matches_candidate(active.has_canonical_eq_sig))
                {
                    if let Some(&local_sym) = active.method_syms.get(m_name) {
                        let sink_kind = if pos + 1 == active_len {
                            SolveSinkKind::LocalOnly
                        } else {
                            SolveSinkKind::Full
                        };
                        found = Some((local_sym, active.effect.clone(), sink_kind));
                        break;
                    }
                }
            }
            if let Some((local_sym, active_eff, sink_kind)) = found {
                if let Some(a_eff) = &active_eff {
                    let empty_eff = EffectRow::Empty;
                    let w_eff = wanted_eff.unwrap_or(&empty_eff);
                    self.check_effect_subtype(a_eff, w_eff, span)?;
                }
                return Ok(Some((DictExpr::SelfImplMethod(local_sym), sink_kind)));
            }
        }

        // 2. Local given dictionaries (constrained `impl` or `Trait a => ...`).
        let mut found_given = None;
        for g_idx in (0..self.traits.given_dicts.len()).rev() {
            let given = &self.traits.given_dicts[g_idx];
            if given.trait_name != trait_name {
                continue;
            }
            if trait_name == "Eq"
                && !eq_ctx
                    .eq_sig_filter
                    .matches_candidate(given.has_canonical_eq_sig)
            {
                continue;
            }
            let given_ty = given.target_ty.clone();
            if self.resolve_ty_metered(&given_ty, span)? == *target {
                let given = &self.traits.given_dicts[g_idx];
                found_given = Some((g_idx, given.expr.clone(), given.effect.clone()));
                break;
            }
        }
        if let Some((g_idx, expr, given_eff)) = found_given {
            if let Some(g_eff) = &given_eff {
                let empty_eff = EffectRow::Empty;
                let w_eff = wanted_eff.unwrap_or(&empty_eff);
                self.check_effect_subtype(g_eff, w_eff, span)?;
            }
            let own_impl_given = self
                .traits
                .active_impl_given_start
                .last()
                .is_some_and(|&start| g_idx >= start);
            let sink_kind = if own_impl_given {
                SolveSinkKind::LocalOnly
            } else {
                SolveSinkKind::Full
            };
            return Ok(Some((expr, sink_kind)));
        }

        // 3. Bare type variable(s): reuse/abstract generalized params when
        // reducing, or refuse eager `impl` selection on bare variables.
        if let Some(ref mut r) = reduce {
            let abstractable_vars: Option<Vec<TyVarId>> = match target {
                Ty::Var(v_id) if r.gen_set.contains(v_id) => Some(vec![*v_id]),
                Ty::Tuple(elems)
                    if elems.len() > 1
                        && !(trait_name == "Eq"
                            && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly)
                        && (self
                            .traits
                            .trait_defs
                            .get(trait_name)
                            .is_some_and(|td| {
                                td.name == trait_name && td.param_count == elems.len()
                            })
                            || self
                                .traits
                                .backing_trait_defs
                                .get(trait_name)
                                .is_some_and(|td| td.param_count == elems.len())
                            || (trait_name == "Accepts"
                                && self
                                    .accepts_trait_arity_and_eff()
                                    .is_some_and(|(arity, _)| arity == elems.len())))
                        && elems
                            .iter()
                            .all(|e| matches!(e, Ty::Var(v_id) if r.gen_set.contains(v_id))) =>
                {
                    Some(
                        elems
                            .iter()
                            .map(|e| match e {
                                Ty::Var(v) => *v,
                                _ => unreachable!(),
                            })
                            .collect(),
                    )
                }
                _ => None,
            };
            if let Some(v_ids) = abstractable_vars {
                let eff_tail_in_gen = match wanted_eff {
                    Some(w_eff) if !r.gen_row_set.is_empty() => self
                        .effect_row_unbound_tail_metered(w_eff, span)?
                        .filter(|rv| r.gen_row_set.contains(rv)),
                    _ => None,
                };
                if r.allow_existing_abstract {
                    if let Some((bound, p_sym)) = r
                        .abstracted
                        .iter()
                        .find(|(b, _)| {
                            b.trait_name == trait_name
                                && b.ty_vars == v_ids
                                && b.eq_sig_filter == eq_ctx.eq_sig_filter
                        })
                        .cloned()
                    {
                        if let Some(ev) = bound.eff_var {
                            let empty_eff = EffectRow::Empty;
                            let w_eff = wanted_eff.unwrap_or(&empty_eff);
                            self.check_effect_subtype(&EffectRow::Var(ev), w_eff, span)?;
                        }
                        r.used_abstracted = true;
                        return Ok(Some((DictExpr::LocalParam(p_sym), SolveSinkKind::None)));
                    }
                    let can_abstract = if trait_name == "Eq"
                        && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly
                    {
                        self.has_canonical_eq_trait()
                    } else {
                        true
                    };
                    if r.allow_abstract && can_abstract {
                        if r.abstracted.len() >= super::MAX_CONSTRAINTS_PER_DECL {
                            return Err(Syntax::error(
                                &format!(
                                    "Too many inferred trait constraints on a single binding (maximum is {})",
                                    super::MAX_CONSTRAINTS_PER_DECL
                                ),
                                span,
                            ));
                        }
                        let eff_var = eff_tail_in_gen;
                        let p_sym = UniqueSymbol(self.traits.next_synthetic_sym);
                        self.traits.next_synthetic_sym += 1;
                        let bound_eq_sig_filter = if trait_name == "Eq" {
                            eq_ctx.eq_sig_filter
                        } else {
                            EqSigFilter::Any
                        };
                        r.abstracted.push((
                            TraitBound {
                                trait_name: trait_name.to_string(),
                                ty_vars: v_ids,
                                eff_var,
                                eq_sig_filter: bound_eq_sig_filter,
                            },
                            p_sym,
                        ));
                        r.used_abstracted = true;
                        return Ok(Some((DictExpr::LocalParam(p_sym), SolveSinkKind::None)));
                    }
                }
                return Ok(None);
            }
            if matches!(target, Ty::Var(_)) {
                return Ok(None);
            }
        } else if matches!(target, Ty::Var(_)) {
            return Ok(None);
        }

        // 4. In-scope `impl` declarations (search most-recent lexical scope first,
        //    indexed directly by `trait_name` via `impl_by_trait`).
        let mut matched_canonical_eq_impl_head = false;
        let mut saw_non_prelude_canonical_eq_later = false;
        let bucket_len = self
            .traits
            .impl_by_trait
            .get(trait_name)
            .map_or(0, Vec::len);
        for pos in (0..bucket_len).rev() {
            let idx = self.traits.impl_by_trait.get(trait_name).unwrap()[pos];
            if trait_name == "Eq"
                && !eq_ctx
                    .eq_sig_filter
                    .matches_candidate(self.traits.impl_defs[idx].has_canonical_eq_sig)
            {
                continue;
            }
            let is_non_prelude_canon_eq = trait_name == "Eq"
                && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly
                && !self.traits.impl_defs[idx].is_canonical_eq;
            let mut matched_canon_deps = Vec::new();
            let capture_deps = !self.scopes.session_dep_capture_stack.is_empty();
            let matched = self.match_impl_target_inner(
                &self.traits.impl_defs[idx].target_template,
                self.traits.impl_defs[idx].param_count,
                self.traits.impl_defs[idx].effect_param_count,
                target,
                capture_deps.then_some(&mut matched_canon_deps),
            );
            if let Some((bindings, matched_effs)) = matched {
                if trait_name == "Eq" && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly {
                    if saw_non_prelude_canonical_eq_later {
                        if let Some(overlapping_imp) = self
                            .find_overlapping_canonical_eq_impl_from(target, pos + 1, span)?
                        {
                            if self.traits.last_eq_rejection_hint.is_none() {
                                self.traits.last_eq_rejection_hint = Some(format!(
                                    "`Eq` for `{}` is blocked by overlapping specialized `impl Eq for {}` in scope; write an explicit `impl Eq` or add a concrete type annotation",
                                    target, overlapping_imp.target_template
                                ));
                            }
                            return Ok(None);
                        }
                    }
                    matched_canonical_eq_impl_head = true;
                }
                let imp_arc = Arc::clone(&self.traits.impl_defs[idx]);
                let is_local_origin =
                    imp_arc.origin.0 == crate::compiler::interface::ModuleId::LOCAL;
                let mut uses_sink = if imp_arc.has_escape_sink {
                    SolveSinkKind::Full
                } else if self.traits.active_impl_indices.last() == Some(&idx) {
                    SolveSinkKind::LocalOnly
                } else if self.traits.active_impl_indices.contains(&idx) {
                    SolveSinkKind::Full
                } else {
                    SolveSinkKind::None
                };

                let mut eff_rows = Vec::with_capacity(imp_arc.effect_param_count);
                for slot in matched_effs {
                    eff_rows
                        .push(slot.unwrap_or_else(|| EffectRow::Var(self.fresh_effect_row_var())));
                }

                let saved_abs_state = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let saved_dict_nodes = eq_ctx.dict_nodes;
                let saved_cycles = if eq_ctx.cycle_targets.is_empty() {
                    None
                } else {
                    Some(eq_ctx.cycle_targets.clone())
                };
                let mut sub_dicts = Vec::with_capacity(imp_arc.constraints.len());
                let mut all_ok = true;
                for (sub_trait, p_idxs, sub_eff_spec, sub_eq_sig_filter) in &imp_arc.constraints {
                    let sub_eff = match sub_eff_spec {
                        ConstraintEffect::None => None,
                        ConstraintEffect::Pure => Some(EffectRow::Empty),
                        ConstraintEffect::Param(e_idx) => Some(eff_rows[*e_idx].clone()),
                        ConstraintEffect::Concrete(tags) => {
                            Some(EffectRow::from_tags(tags.iter().cloned().collect(), None))
                        }
                    };
                    let sub_target = if p_idxs.len() == 1 {
                        bindings[p_idxs[0]].clone()
                    } else {
                        Ty::Tuple(p_idxs.iter().map(|&i| bindings[i].clone()).collect())
                    };
                    let prev_filter = eq_ctx.eq_sig_filter;
                    eq_ctx.eq_sig_filter = *sub_eq_sig_filter;
                    let sub_res = self.solve_constraint_inner(
                        sub_trait,
                        &sub_target,
                        sub_eff.as_ref(),
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    );
                    eq_ctx.eq_sig_filter = prev_filter;
                    if let Some((sub_dict, sub_sink)) = sub_res? {
                        uses_sink = uses_sink.join(sub_sink);
                        sub_dicts.push(sub_dict);
                    } else {
                        if trait_name == "Eq"
                            && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly
                            && self.traits.last_eq_rejection_hint.is_none()
                        {
                            let formatted_sub = if sub_trait == "Eq"
                                && *sub_eq_sig_filter == EqSigFilter::CanonicalOnly
                            {
                                format!("{}", sub_target)
                            } else {
                                self.format_impl_target_for_trait(sub_trait, &sub_target)
                            };
                            self.traits.last_eq_rejection_hint = Some(format!(
                                "required by `impl Eq` sub-constraint: No `impl` of trait `{}` for `{}`",
                                sub_trait, formatted_sub
                            ));
                        }
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    let is_canonical_collapse = eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly
                        && imp_arc.is_canonical_eq
                        && sub_dicts.iter().all(|d| matches!(d, DictExpr::CanonicalEq));
                    if is_canonical_collapse {
                        eq_ctx.dict_nodes = saved_dict_nodes;
                    } else if trait_name == "Eq"
                        && !sub_dicts.is_empty()
                        && !eq_ctx.charge_dict_nodes(1usize.saturating_add(sub_dicts.len()))
                    {
                        if let (Some(r), Some((saved_len, saved_used))) =
                            (reduce.as_deref_mut(), saved_abs_state)
                        {
                            r.abstracted.truncate(saved_len);
                            r.used_abstracted = saved_used;
                        }
                        self.traits.last_eq_rejection_hint = Some(format!(
                            "structural `Eq` expansion exceeded maximum dictionary size ({} nodes); write an explicit `impl Eq` for the enclosing type",
                            MAX_EQ_DICT_NODES
                        ));
                        return Ok(None);
                    }
                    if capture_deps {
                        if self.traits.session_use_impl_indices.contains(&idx) {
                            self.mark_session_dep_capture_overflow();
                        }
                        for (qname, is_sealed) in &matched_canon_deps {
                            Self::record_session_canonical_dep_qname_on(
                                &mut self.scopes.session_dep_capture_stack,
                                qname,
                                *is_sealed,
                            );
                        }
                        self.record_session_ty_deps(target);
                        for tag in &imp_arc.effect_tags {
                            self.record_session_effect_tag_lookup(tag);
                        }
                        if is_local_origin {
                            if let Some(captured) = self
                                .scopes
                                .session_impl_deps
                                .get(&imp_arc.dict_field_name)
                            {
                                Self::record_session_captured_deps_on(
                                    &mut self.scopes.session_dep_capture_stack,
                                    captured,
                                );
                            }
                        }
                    }
                    if let Some(w_eff) = wanted_eff {
                        let impl_eff = combine_impl_effect_row(
                            imp_arc.effect_tags.clone(),
                            imp_arc.effect_tail_var.map(|i| &eff_rows[i]),
                            self,
                        );
                        self.check_effect_subtype(&impl_eff, w_eff, span)?;
                    } else if !imp_arc.effect_tags.is_empty() || imp_arc.effect_tail_var.is_some() {
                        let impl_eff = combine_impl_effect_row(
                            imp_arc.effect_tags.clone(),
                            imp_arc.effect_tail_var.map(|i| &eff_rows[i]),
                            self,
                        );
                        self.check_effect_subtype(&impl_eff, &EffectRow::Empty, span)?;
                    }
                    let expr = if is_canonical_collapse {
                        DictExpr::CanonicalEq
                    } else if sub_dicts.is_empty() {
                        DictExpr::ImplRef(imp_arc.access.clone())
                    } else {
                        DictExpr::ImplApp(imp_arc.access.clone(), sub_dicts)
                    };
                    return Ok(Some((expr, uses_sink)));
                }
                if let (Some(r), Some((saved_len, saved_used))) =
                    (reduce.as_deref_mut(), saved_abs_state)
                {
                    r.abstracted.truncate(saved_len);
                    r.used_abstracted = saved_used;
                }
                if eq_ctx.dict_limit_exceeded {
                    return Ok(None);
                }
                eq_ctx.dict_nodes = saved_dict_nodes;
                match saved_cycles {
                    Some(prev) => eq_ctx.cycle_targets = prev,
                    None => eq_ctx.cycle_targets.clear(),
                }
            }
            if is_non_prelude_canon_eq {
                saw_non_prelude_canonical_eq_later = true;
            }
        }

        // 5. Priority 2 structural fallback for canonical `trait Eq` (ONLY when
        //    no explicit in-scope canonical `impl Eq` head matched above and no
        //    in-scope non-prelude canonical `impl Eq` overlaps `target`,
        //    preserving lexically scoped non-orphan coherence).
        if trait_name == "Eq"
            && eq_ctx.eq_sig_filter == EqSigFilter::CanonicalOnly
            && !matched_canonical_eq_impl_head
        {
            if !matches!(
                target,
                Ty::Function { .. }
                    | Ty::EffectHandle { .. }
                    | Ty::Regex
                    | Ty::FloatArray
                    | Ty::Skolem(_, _)
                    | Ty::Var(_)
                    | Ty::Never
            ) {
                if let Some(overlapping_imp) =
                    self.find_overlapping_canonical_eq_impl_from(target, 0, span)?
                {
                    if self.traits.last_eq_rejection_hint.is_none() {
                        self.traits.last_eq_rejection_hint = Some(format!(
                            "structural `Eq` for `{}` is blocked by overlapping specialized `impl Eq for {}` in scope; write an explicit `impl Eq` or add a concrete type annotation",
                            target, overlapping_imp.target_template
                        ));
                    }
                    return Ok(None);
                }
            }
            return self.solve_eq_structural(target, reduce, span, depth, eq_ctx);
        }

        Ok(None)
    }

    /// Post-expansion check rejecting forbidden set-theoretic and singleton
    /// target types inside `impl` headers, sharing a single bounded
    /// [`RepWalkCtx`] across all recursive alias and contract expansions.
    fn ty_contains_forbidden_impl_type(
        &self,
        ty: &Ty,
        ctx: &mut RepWalkCtx,
        depth: usize,
    ) -> bool {
        if depth > 64 || !ctx.tick() {
            return true;
        }
        match ty {
            Ty::Union(_)
            | Ty::Intersection(_)
            | Ty::Neg(_)
            | Ty::Never
            | Ty::Singleton(_) => true,
            Ty::Tuple(xs) => xs
                .iter()
                .any(|x| self.ty_contains_forbidden_impl_type(x, ctx, depth + 1)),
            Ty::List(inner) | Ty::Set(inner) => {
                self.ty_contains_forbidden_impl_type(inner, ctx, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_contains_forbidden_impl_type(k, ctx, depth + 1)
                    || self.ty_contains_forbidden_impl_type(v, ctx, depth + 1)
            }
            Ty::Named(name, args) => {
                if super::cost::debit_budget(&mut ctx.budget, super::cost::str_cost(name)).is_err()
                {
                    return true;
                }
                if args
                    .iter()
                    .any(|a| self.ty_contains_forbidden_impl_type(a, ctx, depth + 1))
                {
                    return true;
                }
                if let Some(
                    super::TypeDef::Alias {
                        qualified_name,
                        param_count,
                        target: pte,
                        ..
                    }
                    | super::TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base: pte,
                        ..
                    },
                ) = self.lookup_canonical_type_def(name)
                {
                    if *param_count == args.len() {
                        let qname: &str = qualified_name.as_str();
                        if super::cost::debit_budget(&mut ctx.budget, super::cost::str_cost(qname))
                            .is_err()
                        {
                            return true;
                        }
                        if !ctx.visited.insert(qname.to_string()) {
                            return true;
                        }
                        let forbidden = match self.resolve_portable_ty_pure(pte, args, 0, ctx) {
                            Some(exp) => self.ty_contains_forbidden_impl_type(&exp, ctx, depth + 1),
                            None => true,
                        };
                        ctx.visited.remove(qname);
                        return forbidden;
                    }
                }
                false
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur = row;
                while let FieldRow::Extend { ty: fty, tail, .. } = cur {
                    if !ctx.tick() {
                        return true;
                    }
                    if self.ty_contains_forbidden_impl_type(fty, ctx, depth + 1) {
                        return true;
                    }
                    cur = tail;
                }
                false
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_contains_forbidden_impl_type(arg, ctx, depth + 1)
                    || self.ty_contains_forbidden_impl_type(ret, ctx, depth + 1)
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
            | Ty::Var(_)
            | Ty::Skolem(_, _) => false,
            _ => true,
        }
    }

    /// Computes the string-weighted scan cost of examining the top-level heads
    /// `(a, b)`, charging `1` plus [`super::cost::str_cost`] for any
    /// `Ty::Named` head or `Ty::EffectHandle` tag on either side.
    pub(super) fn eq_head_scan_cost(a: &Ty, b: &Ty) -> usize {
        #[inline]
        fn head_str_cost(ty: &Ty) -> usize {
            match ty {
                Ty::Named(n, _) => super::cost::str_cost(n),
                Ty::EffectHandle { tag, .. } => super::cost::str_cost(&tag.name),
                _ => 0,
            }
        }
        1usize
            .saturating_add(head_str_cost(a))
            .saturating_add(head_str_cost(b))
    }

    #[inline]
    fn is_transparent_named(&self, name: &str) -> bool {
        matches!(
            self.lookup_canonical_type_def(name),
            Some(super::TypeDef::Alias { .. } | super::TypeDef::Contract { .. })
        )
    }

    /// Cheap `O(1)` top-level head-compatibility pre-check for canonical `Eq`
    /// overlap testing so disjoint concrete `impl Eq` targets fail without
    /// allocating substitution tables or cloning target subtrees.
    fn eq_overlap_heads_may_match(&self, a: &Ty, b: &Ty) -> bool {
        let a_base;
        let a = match a {
            Ty::Singleton(s) => {
                a_base = s.base_ty();
                &a_base
            }
            other => other,
        };
        let b_base;
        let b = match b {
            Ty::Singleton(s) => {
                b_base = s.base_ty();
                &b_base
            }
            other => other,
        };
        match (a, b) {
            (
                Ty::Var(_)
                | Ty::Skolem(_, _)
                | Ty::Never
                | Ty::Union(_)
                | Ty::Intersection(_)
                | Ty::Neg(_),
                _,
            )
            | (
                _,
                Ty::Var(_)
                | Ty::Skolem(_, _)
                | Ty::Never
                | Ty::Union(_)
                | Ty::Intersection(_)
                | Ty::Neg(_),
            ) => true,
            (Ty::Named(n, _), _) if self.is_transparent_named(n) => true,
            (_, Ty::Named(n, _)) if self.is_transparent_named(n) => true,
            (Ty::Unit, Ty::Unit)
            | (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Rat, Ty::Rat)
            | (Ty::Bool, Ty::Bool)
            | (Ty::String, Ty::String)
            | (Ty::Keyword, Ty::Keyword)
            | (Ty::Bytes, Ty::Bytes)
            | (Ty::FloatArray, Ty::FloatArray)
            | (Ty::Regex, Ty::Regex)
            | (Ty::List(_), Ty::List(_))
            | (Ty::Set(_), Ty::Set(_))
            | (Ty::Map(_, _), Ty::Map(_, _))
            | (Ty::Record(_), Ty::Record(_))
            | (Ty::Variant(_), Ty::Variant(_))
            | (Ty::Function { .. }, Ty::Function { .. })
            | (
                Ty::Function { .. },
                Ty::Set(_) | Ty::Keyword | Ty::Regex | Ty::EffectHandle { .. } | Ty::Variant(_),
            )
            | (
                Ty::Set(_) | Ty::Keyword | Ty::Regex | Ty::EffectHandle { .. } | Ty::Variant(_),
                Ty::Function { .. },
            ) => true,
            (Ty::Tuple(xs), Ty::Tuple(ys)) => xs.len() == ys.len(),
            (Ty::Named(n1, a1), Ty::Named(n2, a2)) => {
                a1.len() == a2.len() && self.named_types_match(n1, n2)
            }
            (Ty::Record(_), Ty::Named(n, _)) | (Ty::Named(n, _), Ty::Record(_)) => {
                matches!(
                    self.lookup_canonical_type_def(n),
                    Some(super::TypeDef::Record(rdef)) if !(rdef.is_opaque && rdef.sealed)
                )
            }
            (Ty::Variant(_), Ty::Named(n, _)) | (Ty::Named(n, _), Ty::Variant(_)) => {
                match self.lookup_canonical_type_def(n) {
                    Some(super::TypeDef::Adt(adt)) => !(adt.is_opaque && adt.sealed),
                    Some(_) => false,
                    None => true,
                }
            }
            (Ty::Function { .. }, Ty::Named(n, _))
            | (Ty::Named(n, _), Ty::Function { .. }) => match self.lookup_canonical_type_def(n) {
                Some(super::TypeDef::Adt(_)) => true,
                Some(_) => false,
                None => !matches!(
                    crate::common::nominal_display_name(n),
                    "Secret-Bytes" | "UserData"
                ),
            },
            (Ty::EffectHandle { tag: t1, .. }, Ty::EffectHandle { tag: t2, .. }) => t1 == t2,
            _ => false,
        }
    }

    /// Checks whether any in-scope non-prelude canonical `impl Eq` at bucket
    /// index `>= min_pos` overlaps `target` (treating unbound `Ty::Var`, rigid
    /// `Ty::Skolem`, and `Ty::Never` conservatively, widening singletons,
    /// peeling aliases, and checking union members soundly). Returns the first
    /// overlapping `impl` (`Arc<ImplDef>`) if found so older generic `impl Eq`
    /// matches (Step 4) and structural `Eq` fallback (Step 5) are blocked
    /// without cloning `target_template`.
    fn find_overlapping_canonical_eq_impl_from(
        &mut self,
        target: &Ty,
        min_pos: usize,
        span: &Span,
    ) -> Result<Option<Arc<ImplDef>>, Syntax> {
        if self.traits.custom_canonical_eq_count == 0 {
            return Ok(None);
        }
        let bucket_len = self
            .traits
            .impl_by_trait
            .get("Eq")
            .map_or(0, Vec::len);
        if min_pos >= bucket_len {
            return Ok(None);
        }

        let (norm_target, _) = self.normalize_target_for_eq_overlap(target, span)?;
        for pos in (min_pos..bucket_len).rev() {
            let idx = self.traits.impl_by_trait.get("Eq").unwrap()[pos];
            let (check_imp, scan_cost) = {
                let imp = &self.traits.impl_defs[idx];
                if !imp.has_canonical_eq_sig || imp.is_canonical_eq {
                    (false, 1usize)
                } else {
                    (
                        true,
                        Self::eq_head_scan_cost(&imp.target_template, &norm_target),
                    )
                }
            };
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                scan_cost,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if !check_imp {
                continue;
            }
            let may_overlap = {
                let imp = &self.traits.impl_defs[idx];
                self.eq_overlap_heads_may_match(&imp.target_template, &norm_target)
            };
            if !may_overlap {
                continue;
            }
            let imp_arc = Arc::clone(&self.traits.impl_defs[idx]);
            if self.canonical_eq_impl_overlaps_target(
                &imp_arc.target_template,
                &norm_target,
                span,
            )? {
                return Ok(Some(imp_arc));
            }
        }
        Ok(None)
    }

    /// Normalizes `target` into `(norm_ty, param_count)` for canonical `Eq`
    /// overlap checking: maps each distinct unbound `Ty::Var` and rigid
    /// `Ty::Skolem` to a distinct contiguous `Ty::Var(0..param_count)`, widens
    /// singletons to their base types, peels double negations, and expands
    /// aliases/contracts with cycle and budget guards (failing closed to a
    /// fresh wildcard on cycles or budget exhaustion).
    fn normalize_target_for_eq_overlap(
        &mut self,
        target: &Ty,
        span: &Span,
    ) -> Result<(Ty, usize), Syntax> {
        struct NormState {
            var_map: HashMap<TyVarId, usize>,
            skolem_map: HashMap<u64, usize>,
            next_param: usize,
            visiting_aliases: HashSet<String>,
            rep_budget: usize,
        }
        impl NormState {
            fn fresh_wildcard(&mut self) -> Ty {
                let id = self.next_param;
                self.next_param += 1;
                Ty::Var(TyVarId(id))
            }
        }
        type FlatFieldRowRefs<'a> = (BTreeMap<&'a str, &'a Ty>, Option<RowVarId>);
        fn flatten_field_row_refs_live<'a>(
            u: &'a Unifier,
            row: &'a FieldRow,
            st: &mut NormState,
            unify_steps: &mut usize,
            span: &Span,
        ) -> Result<Option<FlatFieldRowRefs<'a>>, Syntax> {
            let mut fields: BTreeMap<&'a str, &'a Ty> = BTreeMap::new();
            let mut seen_vars: HashSet<RowVarId> = HashSet::new();
            let mut cur = row;
            loop {
                match cur {
                    FieldRow::Empty => return Ok(Some((fields, None))),
                    FieldRow::Var(id) => match u.arena.row_vars.get(id.0) {
                        Some(super::RowVarState::LinkField(next)) => {
                            super::cost::charge_unify_steps(
                                unify_steps,
                                1,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut st.rep_budget, 1).is_err() {
                                return Ok(None);
                            }
                            if !seen_vars.insert(*id) {
                                return Ok(None);
                            }
                            cur = next;
                        }
                        Some(
                            super::RowVarState::UnboundField { .. }
                            | super::RowVarState::SkolemField { .. },
                        )
                        | None => return Ok(Some((fields, Some(*id)))),
                        _ => return Ok(None),
                    },
                    FieldRow::Extend { label, ty, tail } => {
                        let step = super::cost::str_cost(label);
                        super::cost::charge_unify_steps(
                            unify_steps,
                            step,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut st.rep_budget, step).is_err() {
                            return Ok(None);
                        }
                        fields.entry(label.as_str()).or_insert(ty.as_ref());
                        cur = tail;
                    }
                }
            }
        }
        fn go(
            u: &Unifier,
            ty: &Ty,
            st: &mut NormState,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<Ty, Syntax> {
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 32 || st.rep_budget == 0 {
                return Ok(st.fresh_wildcard());
            }
            st.rep_budget -= 1;
            match u.prune_ty_ref(ty) {
                Ty::Var(id) => {
                    let mapped = *st.var_map.entry(*id).or_insert_with(|| {
                        let k = st.next_param;
                        st.next_param += 1;
                        k
                    });
                    Ok(Ty::Var(TyVarId(mapped)))
                }
                Ty::Skolem(id, _) => {
                    let mapped = *st.skolem_map.entry(*id).or_insert_with(|| {
                        let k = st.next_param;
                        st.next_param += 1;
                        k
                    });
                    Ok(Ty::Var(TyVarId(mapped)))
                }
                Ty::Singleton(s) => Ok(s.base_ty()),
                Ty::Neg(inner) => {
                    if let Ty::Neg(pos) = u.prune_ty_ref(inner) {
                        go(u, pos, st, unify_steps, span, depth + 1)
                    } else {
                        Ok(Ty::Neg(Box::new(go(
                            u,
                            inner,
                            st,
                            unify_steps,
                            span,
                            depth + 1,
                        )?)))
                    }
                }
                Ty::List(e) => Ok(Ty::List(Box::new(go(
                    u,
                    e,
                    st,
                    unify_steps,
                    span,
                    depth + 1,
                )?))),
                Ty::Set(e) => Ok(Ty::Set(Box::new(go(
                    u,
                    e,
                    st,
                    unify_steps,
                    span,
                    depth + 1,
                )?))),
                Ty::Map(k, v) => Ok(Ty::Map(
                    Box::new(go(u, k, st, unify_steps, span, depth + 1)?),
                    Box::new(go(u, v, st, unify_steps, span, depth + 1)?),
                )),
                Ty::Tuple(xs) => {
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(go(u, x, st, unify_steps, span, depth + 1)?);
                    }
                    Ok(Ty::Tuple(out))
                }
                Ty::Union(xs) => {
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(go(u, x, st, unify_steps, span, depth + 1)?);
                    }
                    Ok(Ty::Union(out))
                }
                Ty::Intersection(xs) => {
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(go(u, x, st, unify_steps, span, depth + 1)?);
                    }
                    Ok(Ty::Intersection(out))
                }
                Ty::Record(row) => {
                    let Some((fields, tail)) =
                        flatten_field_row_refs_live(u, row, st, unify_steps, span)?
                    else {
                        return Ok(st.fresh_wildcard());
                    };
                    let mut mapped = BTreeMap::new();
                    for (k, v) in fields {
                        let norm_v = go(u, v, st, unify_steps, span, depth + 1)?;
                        mapped.insert(k.to_string(), norm_v);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(mapped, tail)))
                }
                Ty::Variant(row) => {
                    let Some((fields, tail)) =
                        flatten_field_row_refs_live(u, row, st, unify_steps, span)?
                    else {
                        return Ok(st.fresh_wildcard());
                    };
                    let mut mapped = BTreeMap::new();
                    for (k, v) in fields {
                        let norm_v = go(u, v, st, unify_steps, span, depth + 1)?;
                        mapped.insert(k.to_string(), norm_v);
                    }
                    Ok(Ty::Variant(FieldRow::from_fields(mapped, tail)))
                }
                Ty::Function { arg, ret, .. } => Ok(Ty::Function {
                    arg: Box::new(go(u, arg, st, unify_steps, span, depth + 1)?),
                    ret: Box::new(go(u, ret, st, unify_steps, span, depth + 1)?),
                    effect: EffectRow::Empty,
                }),
                Ty::EffectHandle { tag, arg, ret } => {
                    let tag_cost = super::cost::str_cost(&tag.name);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        tag_cost,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut st.rep_budget, tag_cost).is_err() {
                        return Ok(st.fresh_wildcard());
                    }
                    Ok(Ty::EffectHandle {
                        tag: tag.clone(),
                        arg: Box::new(go(u, arg, st, unify_steps, span, depth + 1)?),
                        ret: Box::new(go(u, ret, st, unify_steps, span, depth + 1)?),
                    })
                }
                Ty::Named(name, args) => {
                    let name_cost = super::cost::str_cost(name);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        name_cost,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut st.rep_budget, name_cost).is_err() {
                        return Ok(st.fresh_wildcard());
                    }
                    if let Some(
                        super::TypeDef::Alias {
                            qualified_name,
                            param_count,
                            target: pte,
                            ..
                        }
                        | super::TypeDef::Contract {
                            qualified_name,
                            param_count,
                            base: pte,
                            ..
                        },
                    ) = u.lookup_canonical_type_def(name)
                    {
                        if *param_count == args.len() {
                            let qname: &str = qualified_name.as_str();
                            let qcost = super::cost::str_cost(qname);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                qcost,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut st.rep_budget, qcost).is_err() {
                                return Ok(st.fresh_wildcard());
                            }
                            if !st.visiting_aliases.insert(qname.to_string()) {
                                return Ok(st.fresh_wildcard());
                            }
                            let before_budget = st.rep_budget;
                            let mut rep_ctx = RepWalkCtx::with_budget(before_budget);
                            let expanded = u.resolve_portable_ty_pure(pte, args, 0, &mut rep_ctx);
                            let rep_consumed = rep_ctx.consumed_steps(before_budget);
                            st.rep_budget = rep_ctx.budget;
                            let charge_res = super::cost::charge_unify_steps(
                                unify_steps,
                                rep_consumed,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            );
                            let res = match charge_res {
                                Err(err) => Err(err),
                                Ok(()) => match expanded {
                                    Some(exp_ty) => {
                                        go(u, &exp_ty, st, unify_steps, span, depth + 1)
                                    }
                                    None => Ok(st.fresh_wildcard()),
                                },
                            };
                            st.visiting_aliases.remove(qname);
                            return res;
                        }
                    }
                    let mut out_args = Vec::with_capacity(args.len());
                    for a in args {
                        out_args.push(go(u, a, st, unify_steps, span, depth + 1)?);
                    }
                    Ok(Ty::Named(name.clone(), out_args))
                }
                other => Ok(other.clone()),
            }
        }
        let mut st = NormState {
            var_map: HashMap::new(),
            skolem_map: HashMap::new(),
            next_param: 0,
            visiting_aliases: HashSet::new(),
            rep_budget: TRAIT_REP_WALK_BUDGET,
        };
        let mut steps = self.limits.unify_steps;
        let res = go(self, target, &mut st, &mut steps, span, 0);
        self.limits.unify_steps = steps;
        Ok((res?, st.next_param))
    }

    /// Returns `true` when canonical `impl Eq` target `lhs` and target/query
    /// `rhs` may overlap under KikkoScript's set-theoretic union subtyping.
    /// Every `Ty::Var` is treated as an independent wildcard (stateless linear
    /// overlap), preventing both Direction A union-upcast escapes and Direction
    /// B polymorphic bypasses across repeated type variables. Bounded by
    /// `TRAIT_REP_WALK_BUDGET`, `depth <= 32`, and `self.limits.unify_steps`;
    /// fails closed (`Ok(true)`) on depth or representation-walk exhaustion.
    pub(super) fn canonical_eq_impl_overlaps_target(
        &mut self,
        lhs: &Ty,
        rhs: &Ty,
        span: &Span,
    ) -> Result<bool, Syntax> {
        type FlatFieldRowRefs<'a> = (BTreeMap<&'a str, &'a Ty>, Option<RowVarId>);
        fn flatten_field_row_refs<'a>(
            row: &'a FieldRow,
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
        ) -> Result<Option<FlatFieldRowRefs<'a>>, Syntax> {
            let mut fields: BTreeMap<&'a str, &'a Ty> = BTreeMap::new();
            let mut cur = row;
            loop {
                match cur {
                    FieldRow::Empty => return Ok(Some((fields, None))),
                    FieldRow::Var(rv) => return Ok(Some((fields, Some(*rv)))),
                    FieldRow::Extend { label, ty, tail } => {
                        let step = super::cost::str_cost(label);
                        super::cost::charge_unify_steps(
                            unify_steps,
                            step,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, step).is_err() {
                            return Ok(None);
                        }
                        fields.entry(label.as_str()).or_insert(ty.as_ref());
                        cur = tail;
                    }
                }
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn unify_record_named(
            u: &Unifier,
            r1: &FieldRow,
            n2: &str,
            a2: &[Ty],
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            let Some((f1, t1)) = flatten_field_row_refs(r1, ctx, unify_steps, span)? else {
                return Ok(true);
            };
            let name_step = super::cost::str_cost(n2);
            super::cost::charge_unify_steps(
                unify_steps,
                name_step,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                return Ok(true);
            }
            let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                return Ok(false);
            };
            if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                return Ok(false);
            }
            if t1.is_none() {
                if rdef.is_opaque || rdef.contract.is_some() || rdef.fields.len() != f1.len() {
                    return Ok(false);
                }
            } else if rdef.fields.len() < f1.len() {
                return Ok(false);
            }
            if f1.len() <= 1 {
                for (&k, &v1) in &f1 {
                    let mut found_fte: Option<&PortableTypeExpr> = None;
                    for (fk, fte) in &rdef.fields {
                        super::cost::charge_unify_steps(
                            unify_steps,
                            1,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if !ctx.tick() {
                            return Ok(true);
                        }
                        if fk.len() == k.len() {
                            let extra = fk.len() / 64;
                            if extra > 0 {
                                super::cost::charge_unify_steps(
                                    unify_steps,
                                    extra,
                                    "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                    span,
                                )?;
                                if super::cost::debit_budget(&mut ctx.budget, extra).is_err() {
                                    return Ok(true);
                                }
                            }
                        }
                        if ctx.str_eq(fk.as_str(), k) {
                            found_fte = Some(fte);
                            break;
                        }
                    }
                    let Some(fte) = found_fte else {
                        return Ok(false);
                    };
                    let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                        return Ok(true);
                    };
                    if !types_overlap_eq(u, v1, &v2, ctx, unify_steps, span, depth + 1)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            let mut index_cost = 0usize;
            for (fk, _) in &rdef.fields {
                let step = super::cost::str_cost(fk);
                super::cost::charge_unify_steps(
                    unify_steps,
                    step,
                    "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                    span,
                )?;
                index_cost = index_cost.saturating_add(step);
                if index_cost > ctx.budget {
                    ctx.budget = 0;
                    return Ok(true);
                }
            }
            ctx.budget -= index_cost;
            let mut field_index: HashMap<&str, &PortableTypeExpr> = HashMap::new();
            for (fk, fte) in &rdef.fields {
                field_index.entry(fk.as_str()).or_insert(fte);
            }
            for (&k, &v1) in &f1 {
                let lookup_step = super::cost::str_cost(k);
                super::cost::charge_unify_steps(
                    unify_steps,
                    lookup_step,
                    "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                    span,
                )?;
                if super::cost::debit_budget(&mut ctx.budget, lookup_step).is_err() {
                    return Ok(true);
                }
                let Some(&fte) = field_index.get(k) else {
                    return Ok(false);
                };
                let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                    return Ok(true);
                };
                if !types_overlap_eq(u, v1, &v2, ctx, unify_steps, span, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }

        #[allow(clippy::too_many_arguments)]
        fn unify_variant_named(
            u: &Unifier,
            row: &FieldRow,
            n2: &str,
            a2: &[Ty],
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            let name_step = super::cost::str_cost(n2);
            super::cost::charge_unify_steps(
                unify_steps,
                name_step,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                return Ok(true);
            }
            let adt = match u.lookup_canonical_type_def(n2) {
                Some(super::TypeDef::Adt(adt)) => adt,
                Some(_) => return Ok(false),
                None => return Ok(true),
            };
            if (adt.is_opaque && adt.sealed) || adt.param_count != a2.len() {
                return Ok(false);
            }
            let Some((fields, tail)) = flatten_field_row_refs(row, ctx, unify_steps, span)? else {
                return Ok(true);
            };
            if fields.is_empty() && tail.is_none() {
                return Ok(true);
            }
            for (ctor_name, payload_opt) in &adt.constructors {
                let step = super::cost::str_cost(ctor_name);
                super::cost::charge_unify_steps(
                    unify_steps,
                    step,
                    "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                    span,
                )?;
                if super::cost::debit_budget(&mut ctx.budget, step).is_err() {
                    return Ok(true);
                }
                if let Some(&v_payload) = fields.get(ctor_name.as_str()) {
                    let ctor_payload = match payload_opt {
                        None => Ty::Unit,
                        Some(pte) => {
                            let Some(resolved) = u.resolve_portable_ty_pure(pte, a2, 0, ctx) else {
                                return Ok(true);
                            };
                            resolved
                        }
                    };
                    if types_overlap_eq(
                        u,
                        v_payload,
                        &ctor_payload,
                        ctx,
                        unify_steps,
                        span,
                        depth + 1,
                    )? {
                        return Ok(true);
                    }
                } else if tail.is_some() {
                    return Ok(true);
                }
            }
            Ok(false)
        }

        #[allow(clippy::too_many_arguments)]
        fn ty_overlaps_open_singleton_variant(
            u: &Unifier,
            tag: &str,
            fa: &Ty,
            fr: &Ty,
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 32 || !ctx.tick() {
                return Ok(true);
            }
            match fr {
                Ty::Var(_) | Ty::Skolem(_, _) | Ty::Never => Ok(true),
                Ty::Neg(inner) => {
                    if let Ty::Neg(pos) = inner.as_ref() {
                        ty_overlaps_open_singleton_variant(
                            u,
                            tag,
                            fa,
                            pos,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )
                    } else {
                        Ok(true)
                    }
                }
                Ty::Union(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if ty_overlaps_open_singleton_variant(
                            u,
                            tag,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Intersection(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if !ty_overlaps_open_singleton_variant(
                            u,
                            tag,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Variant(r2) => {
                    let Some((f2, t2)) = flatten_field_row_refs(r2, ctx, unify_steps, span)? else {
                        return Ok(true);
                    };
                    if f2.is_empty() && t2.is_none() {
                        return Ok(true);
                    }
                    let tag_step = super::cost::str_cost(tag);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        tag_step,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut ctx.budget, tag_step).is_err() {
                        return Ok(true);
                    }
                    if let Some(&v2) = f2.get(tag) {
                        types_overlap_eq(u, fa, v2, ctx, unify_steps, span, depth + 1)
                    } else {
                        Ok(t2.is_some())
                    }
                }
                Ty::Named(n2, a2) => {
                    let name_step = super::cost::str_cost(n2);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        name_step,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                        return Ok(true);
                    }
                    match u.lookup_canonical_type_def(n2) {
                        Some(
                            super::TypeDef::Alias {
                                qualified_name,
                                param_count,
                                target: pte,
                                ..
                            }
                            | super::TypeDef::Contract {
                                qualified_name,
                                param_count,
                                base: pte,
                                ..
                            },
                        ) if *param_count == a2.len() => {
                            let qname: &str = qualified_name.as_str();
                            let qstep = super::cost::str_cost(qname);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                qstep,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                                return Ok(true);
                            }
                            if !ctx.visited.insert(qname.to_string()) {
                                return Ok(true);
                            }
                            let res = match u.resolve_portable_ty_pure(pte, a2, 0, ctx) {
                                Some(exp) => ty_overlaps_open_singleton_variant(
                                    u,
                                    tag,
                                    fa,
                                    &exp,
                                    ctx,
                                    unify_steps,
                                    span,
                                    depth + 1,
                                ),
                                None => Ok(true),
                            };
                            ctx.visited.remove(qname);
                            res
                        }
                        Some(super::TypeDef::Adt(adt)) => {
                            if (adt.is_opaque && adt.sealed) || adt.param_count != a2.len() {
                                return Ok(false);
                            }
                            let tag_step = super::cost::str_cost(tag);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                tag_step,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, tag_step).is_err() {
                                return Ok(true);
                            }
                            match adt.constructors.get(tag) {
                                None => Ok(false),
                                Some(None) => types_overlap_eq(
                                    u,
                                    fa,
                                    &Ty::Unit,
                                    ctx,
                                    unify_steps,
                                    span,
                                    depth + 1,
                                ),
                                Some(Some(pte)) => {
                                    let Some(ctor_payload) =
                                        u.resolve_portable_ty_pure(pte, a2, 0, ctx)
                                    else {
                                        return Ok(true);
                                    };
                                    types_overlap_eq(
                                        u,
                                        fa,
                                        &ctor_payload,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )
                                }
                            }
                        }
                        Some(_) => Ok(false),
                        None => Ok(!matches!(
                            crate::common::nominal_display_name(n2),
                            "Secret-Bytes" | "UserData"
                        )),
                    }
                }
                Ty::Function {
                    arg: fa2, ret: fr2, ..
                } => Ok(types_overlap_eq(
                    u,
                    fa,
                    &Ty::Unit,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )? && ty_overlaps_open_singleton_variant(
                    u,
                    tag,
                    fa2,
                    fr2,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )?),
                _ => Ok(false),
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn ty_overlaps_any_unseen_open_variant(
            u: &Unifier,
            seen_tags: &BTreeMap<&str, &Ty>,
            fa: &Ty,
            fr: &Ty,
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 32 || !ctx.tick() {
                return Ok(true);
            }
            match fr {
                Ty::Var(_) | Ty::Skolem(_, _) | Ty::Never => Ok(true),
                Ty::Neg(inner) => {
                    if let Ty::Neg(pos) = inner.as_ref() {
                        ty_overlaps_any_unseen_open_variant(
                            u,
                            seen_tags,
                            fa,
                            pos,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )
                    } else {
                        Ok(true)
                    }
                }
                Ty::Union(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if ty_overlaps_any_unseen_open_variant(
                            u,
                            seen_tags,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Intersection(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if !ty_overlaps_any_unseen_open_variant(
                            u,
                            seen_tags,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Singleton(s) => {
                    let base = s.base_ty();
                    ty_overlaps_any_unseen_open_variant(
                        u,
                        seen_tags,
                        fa,
                        &base,
                        ctx,
                        unify_steps,
                        span,
                        depth + 1,
                    )
                }
                Ty::Variant(r2) => {
                    let Some((f2, t2)) = flatten_field_row_refs(r2, ctx, unify_steps, span)? else {
                        return Ok(true);
                    };
                    if (f2.is_empty() && t2.is_none()) || t2.is_some() {
                        return Ok(true);
                    }
                    for (&k2, &v2) in &f2 {
                        let tag_step = 1usize.saturating_add(super::cost::str_cost(k2));
                        super::cost::charge_unify_steps(
                            unify_steps,
                            tag_step,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, tag_step).is_err() {
                            return Ok(true);
                        }
                        if !seen_tags.contains_key(k2)
                            && types_overlap_eq(u, v2, fa, ctx, unify_steps, span, depth + 1)?
                        {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Named(n2, a2) => {
                    let name_step = super::cost::str_cost(n2);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        name_step,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                        return Ok(true);
                    }
                    match u.lookup_canonical_type_def(n2) {
                        Some(
                            super::TypeDef::Alias {
                                qualified_name,
                                param_count,
                                target: pte,
                                ..
                            }
                            | super::TypeDef::Contract {
                                qualified_name,
                                param_count,
                                base: pte,
                                ..
                            },
                        ) if *param_count == a2.len() => {
                            let qname: &str = qualified_name.as_str();
                            let qstep = super::cost::str_cost(qname);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                qstep,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                                return Ok(true);
                            }
                            if !ctx.visited.insert(qname.to_string()) {
                                return Ok(true);
                            }
                            let res = match u.resolve_portable_ty_pure(pte, a2, 0, ctx) {
                                Some(exp) => ty_overlaps_any_unseen_open_variant(
                                    u,
                                    seen_tags,
                                    fa,
                                    &exp,
                                    ctx,
                                    unify_steps,
                                    span,
                                    depth + 1,
                                ),
                                None => Ok(true),
                            };
                            ctx.visited.remove(qname);
                            res
                        }
                        Some(super::TypeDef::Adt(adt)) => {
                            if (adt.is_opaque && adt.sealed) || adt.param_count != a2.len() {
                                return Ok(false);
                            }
                            for (ctor_name, payload_opt) in &adt.constructors {
                                let ctor_step =
                                    1usize.saturating_add(super::cost::str_cost(ctor_name));
                                super::cost::charge_unify_steps(
                                    unify_steps,
                                    ctor_step,
                                    "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                    span,
                                )?;
                                if super::cost::debit_budget(&mut ctx.budget, ctor_step).is_err() {
                                    return Ok(true);
                                }
                                if !seen_tags.contains_key(ctor_name.as_str()) {
                                    let ctor_payload = match payload_opt {
                                        None => Ty::Unit,
                                        Some(pte) => {
                                            let Some(resolved) =
                                                u.resolve_portable_ty_pure(pte, a2, 0, ctx)
                                            else {
                                                return Ok(true);
                                            };
                                            resolved
                                        }
                                    };
                                    if types_overlap_eq(
                                        u,
                                        &ctor_payload,
                                        fa,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )? {
                                        return Ok(true);
                                    }
                                }
                            }
                            Ok(false)
                        }
                        Some(_) => Ok(false),
                        None => Ok(!matches!(
                            crate::common::nominal_display_name(n2),
                            "Secret-Bytes" | "UserData"
                        )),
                    }
                }
                Ty::Function {
                    arg: fa2, ret: fr2, ..
                } => Ok(types_overlap_eq(
                    u,
                    fa,
                    &Ty::Unit,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )? && ty_overlaps_any_unseen_open_variant(
                    u,
                    seen_tags,
                    fa2,
                    fr2,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )?),
                _ => Ok(false),
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn ty_overlaps_sealed_adt_ctor(
            u: &Unifier,
            owner_name: &str,
            ctor_name: Option<&str>,
            fa: &Ty,
            fr: &Ty,
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 32 || !ctx.tick() {
                return Ok(true);
            }
            match fr {
                Ty::Var(_) | Ty::Skolem(_, _) | Ty::Never => Ok(true),
                Ty::Neg(inner) => {
                    if let Ty::Neg(pos) = inner.as_ref() {
                        ty_overlaps_sealed_adt_ctor(
                            u,
                            owner_name,
                            ctor_name,
                            fa,
                            pos,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )
                    } else {
                        Ok(true)
                    }
                }
                Ty::Union(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if ty_overlaps_sealed_adt_ctor(
                            u,
                            owner_name,
                            ctor_name,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Intersection(ms) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if !ty_overlaps_sealed_adt_ctor(
                            u,
                            owner_name,
                            ctor_name,
                            fa,
                            m,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Singleton(_) => Ok(false),
                Ty::Function {
                    arg: fa2, ret: fr2, ..
                } => Ok(types_overlap_eq(
                    u,
                    fa,
                    &Ty::Unit,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )? && ty_overlaps_sealed_adt_ctor(
                    u,
                    owner_name,
                    ctor_name,
                    fa2,
                    fr2,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                )?),
                Ty::Named(n2, a2) => {
                    let name_step = super::cost::str_cost(n2);
                    super::cost::charge_unify_steps(
                        unify_steps,
                        name_step,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                        return Ok(true);
                    }
                    match u.lookup_canonical_type_def(n2) {
                        Some(
                            super::TypeDef::Alias {
                                qualified_name,
                                param_count,
                                target: pte,
                                ..
                            }
                            | super::TypeDef::Contract {
                                qualified_name,
                                param_count,
                                base: pte,
                                ..
                            },
                        ) if *param_count == a2.len() => {
                            let qname: &str = qualified_name.as_str();
                            let qstep = super::cost::str_cost(qname);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                qstep,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                                return Ok(true);
                            }
                            if !ctx.visited.insert(qname.to_string()) {
                                return Ok(true);
                            }
                            let res = match u.resolve_portable_ty_pure(pte, a2, 0, ctx) {
                                Some(exp) => ty_overlaps_sealed_adt_ctor(
                                    u,
                                    owner_name,
                                    ctor_name,
                                    fa,
                                    &exp,
                                    ctx,
                                    unify_steps,
                                    span,
                                    depth + 1,
                                ),
                                None => Ok(true),
                            };
                            ctx.visited.remove(qname);
                            res
                        }
                        Some(super::TypeDef::Adt(adt)) if adt.param_count == a2.len() => {
                            let owner_step = super::cost::str_cost(owner_name);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                owner_step,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, owner_step).is_err() {
                                return Ok(true);
                            }
                            if !u.named_types_match(owner_name, n2) {
                                return Ok(false);
                            }
                            let Some(tag) = ctor_name else {
                                return Ok(true);
                            };
                            if adt.constructors.is_empty() {
                                return Ok(true);
                            }
                            let tag_step = super::cost::str_cost(tag);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                tag_step,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, tag_step).is_err() {
                                return Ok(true);
                            }
                            match adt.constructors.get(tag) {
                                Some(Some(pte)) => {
                                    let Some(ctor_payload) =
                                        u.resolve_portable_ty_pure(pte, a2, 0, ctx)
                                    else {
                                        return Ok(true);
                                    };
                                    types_overlap_eq(
                                        u,
                                        fa,
                                        &ctor_payload,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )
                                }
                                _ => Ok(false),
                            }
                        }
                        None => {
                            let owner_step = super::cost::str_cost(owner_name);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                owner_step,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, owner_step).is_err() {
                                return Ok(true);
                            }
                            Ok(u.named_types_match(owner_name, n2))
                        }
                        Some(_) => Ok(false),
                    }
                }
                _ => Ok(false),
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn pte_is_provably_uninhabited(
            u: &Unifier,
            pte: &PortableTypeExpr,
            never_mask: u64,
            never_overflow: &[usize],
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 16 || !ctx.tick() {
                return Ok(false);
            }
            match pte {
                PortableTypeExpr::Never => Ok(true),
                PortableTypeExpr::Var(idx) => {
                    let j = *idx as usize;
                    Ok(if j < 64 {
                        (never_mask & (1u64 << j)) != 0
                    } else {
                        never_overflow.binary_search(&j).is_ok()
                    })
                }
                PortableTypeExpr::Tuple(xs) => {
                    for x in xs {
                        if pte_is_provably_uninhabited(
                            u,
                            x,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                PortableTypeExpr::Record { fields, .. } => {
                    for (_, ft) in fields {
                        if pte_is_provably_uninhabited(
                            u,
                            ft,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                PortableTypeExpr::Union(ms) => {
                    if ms.is_empty() {
                        return Ok(false);
                    }
                    for m in ms {
                        if !pte_is_provably_uninhabited(
                            u,
                            m,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                PortableTypeExpr::Intersection(ms) => {
                    for m in ms {
                        if pte_is_provably_uninhabited(
                            u,
                            m,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                PortableTypeExpr::Constrained { ty, .. } => pte_is_provably_uninhabited(
                    u,
                    ty,
                    never_mask,
                    never_overflow,
                    ctx,
                    unify_steps,
                    span,
                    depth + 1,
                ),
                PortableTypeExpr::Named(inner_name, inner_args) => {
                    if crate::common::builtin_type_arity(inner_name).is_some() {
                        return Ok(false);
                    }
                    let mut child_mask: u64 = 0;
                    let mut child_overflow: Vec<usize> = Vec::new();
                    for (k, arg) in inner_args.iter().enumerate() {
                        if pte_is_provably_uninhabited(
                            u,
                            arg,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            if k < 64 {
                                child_mask |= 1u64 << k;
                            } else {
                                child_overflow.push(k);
                            }
                        }
                    }
                    named_is_provably_uninhabited(
                        u,
                        inner_name,
                        inner_args.len(),
                        child_mask,
                        &child_overflow,
                        ctx,
                        unify_steps,
                        span,
                        depth + 1,
                    )
                }
                PortableTypeExpr::Unit
                | PortableTypeExpr::Int
                | PortableTypeExpr::Float
                | PortableTypeExpr::Bool
                | PortableTypeExpr::String
                | PortableTypeExpr::Wildcard
                | PortableTypeExpr::List(_)
                | PortableTypeExpr::Function { .. }
                | PortableTypeExpr::LitBool(_)
                | PortableTypeExpr::LitInt(_)
                | PortableTypeExpr::LitString(_)
                | PortableTypeExpr::LitKeyword(_)
                | PortableTypeExpr::Neg(_) => Ok(false),
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn named_is_provably_uninhabited(
            u: &Unifier,
            name: &str,
            arg_count: usize,
            never_mask: u64,
            never_overflow: &[usize],
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            let name_step = super::cost::str_cost(name);
            super::cost::charge_unify_steps(
                unify_steps,
                name_step,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 16 || super::cost::debit_budget(&mut ctx.budget, name_step).is_err() {
                return Ok(false);
            }
            let Some(def) = u.lookup_canonical_type_def(name) else {
                return Ok(false);
            };
            let qname: &str = def.qualified_name();
            let qstep = super::cost::str_cost(qname);
            super::cost::charge_unify_steps(
                unify_steps,
                qstep,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                return Ok(false);
            }
            if !ctx.visited.insert(qname.to_string()) {
                return Ok(false);
            }
            let res = match def {
                super::TypeDef::Alias {
                    param_count,
                    target,
                    ..
                }
                | super::TypeDef::Contract {
                    param_count,
                    base: target,
                    ..
                } => {
                    if *param_count != arg_count {
                        Ok(false)
                    } else {
                        pte_is_provably_uninhabited(
                            u,
                            target,
                            never_mask,
                            never_overflow,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )
                    }
                }
                super::TypeDef::Record(rdef) => {
                    if rdef.param_count != arg_count {
                        Ok(false)
                    } else {
                        let mut uninhabited = false;
                        for (_, ft) in &rdef.fields {
                            if pte_is_provably_uninhabited(
                                u,
                                ft,
                                never_mask,
                                never_overflow,
                                ctx,
                                unify_steps,
                                span,
                                depth + 1,
                            )? {
                                uninhabited = true;
                                break;
                            }
                        }
                        Ok(uninhabited)
                    }
                }
                super::TypeDef::Adt(adt) => {
                    if adt.param_count != arg_count || adt.constructors.is_empty() {
                        Ok(false)
                    } else {
                        let mut all_uninhabited = true;
                        for payload_opt in adt.constructors.values() {
                            match payload_opt {
                                None => {
                                    all_uninhabited = false;
                                    break;
                                }
                                Some(pte) => {
                                    if !pte_is_provably_uninhabited(
                                        u,
                                        pte,
                                        never_mask,
                                        never_overflow,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )? {
                                        all_uninhabited = false;
                                        break;
                                    }
                                }
                            }
                        }
                        Ok(all_uninhabited)
                    }
                }
            };
            ctx.visited.remove(qname);
            res
        }

        fn types_overlap_eq(
            u: &Unifier,
            t1: &Ty,
            t2: &Ty,
            ctx: &mut RepWalkCtx,
            unify_steps: &mut usize,
            span: &Span,
            depth: usize,
        ) -> Result<bool, Syntax> {
            let head_cost = Unifier::eq_head_scan_cost(t1, t2);
            super::cost::charge_unify_steps(
                unify_steps,
                head_cost,
                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                span,
            )?;
            if depth > 32 || super::cost::debit_budget(&mut ctx.budget, head_cost).is_err() {
                return Ok(true);
            }
            match (t1, t2) {
                (Ty::Var(_), _)
                | (_, Ty::Var(_))
                | (Ty::Skolem(_, _), _)
                | (_, Ty::Skolem(_, _))
                | (Ty::Never, _)
                | (_, Ty::Never) => return Ok(true),
                (Ty::Neg(inner), other) if matches!(inner.as_ref(), Ty::Neg(_)) => {
                    if let Ty::Neg(pos) = inner.as_ref() {
                        return types_overlap_eq(u, pos, other, ctx, unify_steps, span, depth + 1);
                    }
                    unreachable!()
                }
                (other, Ty::Neg(inner)) if matches!(inner.as_ref(), Ty::Neg(_)) => {
                    if let Ty::Neg(pos) = inner.as_ref() {
                        return types_overlap_eq(u, other, pos, ctx, unify_steps, span, depth + 1);
                    }
                    unreachable!()
                }
                (Ty::Union(ms), other) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if types_overlap_eq(u, m, other, ctx, unify_steps, span, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                (other, Ty::Union(ms)) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if types_overlap_eq(u, other, m, ctx, unify_steps, span, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                (Ty::Intersection(ms), other) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if !types_overlap_eq(u, m, other, ctx, unify_steps, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                (other, Ty::Intersection(ms)) => {
                    if ms.is_empty() {
                        return Ok(true);
                    }
                    for m in ms {
                        if !types_overlap_eq(u, other, m, ctx, unify_steps, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                (Ty::Neg(_), _) | (_, Ty::Neg(_)) => return Ok(true),
                (Ty::Singleton(s), other) => {
                    let base = s.base_ty();
                    return types_overlap_eq(u, &base, other, ctx, unify_steps, span, depth + 1);
                }
                (other, Ty::Singleton(s)) => {
                    let base = s.base_ty();
                    return types_overlap_eq(u, other, &base, ctx, unify_steps, span, depth + 1);
                }
                _ => {}
            }
            let def1 = if let Ty::Named(n1, a1) = t1 {
                let d = u.lookup_canonical_type_def(n1);
                if let Some(
                    super::TypeDef::Alias {
                        qualified_name,
                        param_count,
                        target: pte,
                        ..
                    }
                    | super::TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base: pte,
                        ..
                    },
                ) = d
                {
                    if *param_count == a1.len() {
                        let qname: &str = qualified_name.as_str();
                        let qstep = super::cost::str_cost(qname);
                        super::cost::charge_unify_steps(
                            unify_steps,
                            qstep,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                            return Ok(true);
                        }
                        if !ctx.visited.insert(qname.to_string()) {
                            return Ok(true);
                        }
                        let res = match u.resolve_portable_ty_pure(pte, a1, 0, ctx) {
                            Some(exp) => {
                                types_overlap_eq(u, &exp, t2, ctx, unify_steps, span, depth + 1)
                            }
                            None => Ok(true),
                        };
                        ctx.visited.remove(qname);
                        return res;
                    }
                }
                d
            } else {
                None
            };
            let def2 = if let Ty::Named(n2, a2) = t2 {
                let d = u.lookup_canonical_type_def(n2);
                if let Some(
                    super::TypeDef::Alias {
                        qualified_name,
                        param_count,
                        target: pte,
                        ..
                    }
                    | super::TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base: pte,
                        ..
                    },
                ) = d
                {
                    if *param_count == a2.len() {
                        let qname: &str = qualified_name.as_str();
                        let qstep = super::cost::str_cost(qname);
                        super::cost::charge_unify_steps(
                            unify_steps,
                            qstep,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, qstep).is_err() {
                            return Ok(true);
                        }
                        if !ctx.visited.insert(qname.to_string()) {
                            return Ok(true);
                        }
                        let res = match u.resolve_portable_ty_pure(pte, a2, 0, ctx) {
                            Some(exp) => {
                                types_overlap_eq(u, t1, &exp, ctx, unify_steps, span, depth + 1)
                            }
                            None => Ok(true),
                        };
                        ctx.visited.remove(qname);
                        return res;
                    }
                }
                d
            } else {
                None
            };
            match (t1, t2) {
                (Ty::Unit, Ty::Unit)
                | (Ty::Int, Ty::Int)
                | (Ty::Float, Ty::Float)
                | (Ty::Rat, Ty::Rat)
                | (Ty::Bool, Ty::Bool)
                | (Ty::String, Ty::String)
                | (Ty::Keyword, Ty::Keyword)
                | (Ty::Bytes, Ty::Bytes)
                | (Ty::FloatArray, Ty::FloatArray)
                | (Ty::Regex, Ty::Regex) => Ok(true),
                // Empty `[]`, `#{}`, and `{}` inhabit `List[Never]`, `Set[Never]`,
                // and `Map[Never, Never]`, which subtype every instantiation.
                (Ty::List(_), Ty::List(_))
                | (Ty::Set(_), Ty::Set(_))
                | (Ty::Map(_, _), Ty::Map(_, _)) => Ok(true),
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                    for (x, y) in xs.iter().zip(ys.iter()) {
                        if !types_overlap_eq(u, x, y, ctx, unify_steps, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    if a1.is_empty() {
                        return Ok(true);
                    }
                    let variances = u
                        .adt_param_variances_cached_ref(n1)
                        .filter(|v| v.len() == a1.len())
                        .or_else(|| {
                            u.adt_param_variances_cached_ref(n2)
                                .filter(|v| v.len() == a1.len())
                        });
                    let Some(variances) = variances else {
                        return Ok(true);
                    };
                    let param_steps = a1.len();
                    super::cost::charge_unify_steps(
                        unify_steps,
                        param_steps,
                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                        span,
                    )?;
                    if super::cost::debit_budget(&mut ctx.budget, param_steps).is_err() {
                        return Ok(true);
                    }
                    let mut disjoint_covariant_mask: u64 = 0;
                    let mut disjoint_covariant_overflow: Vec<usize> = Vec::new();
                    for (i, ((x, y), &var)) in
                        a1.iter().zip(a2.iter()).zip(variances).enumerate()
                    {
                        match var {
                            Variance::Contravariant | Variance::Bivariant => {
                                // `F[T1 | T2] <: F[T1]` and `F[T1 | T2] <: F[T2]`, so
                                // contravariant/bivariant positions always overlap.
                            }
                            Variance::Invariant => {
                                if !types_overlap_eq(u, x, y, ctx, unify_steps, span, depth + 1)? {
                                    return Ok(false);
                                }
                            }
                            Variance::Covariant => {
                                if !types_overlap_eq(u, x, y, ctx, unify_steps, span, depth + 1)? {
                                    if i < 64 {
                                        disjoint_covariant_mask |= 1u64 << i;
                                    } else {
                                        disjoint_covariant_overflow.push(i);
                                    }
                                }
                            }
                        }
                    }
                    if disjoint_covariant_mask != 0 || !disjoint_covariant_overflow.is_empty() {
                        let target_name = if def1.is_some() { n1 } else { n2 };
                        if named_is_provably_uninhabited(
                            u,
                            target_name,
                            a1.len(),
                            disjoint_covariant_mask,
                            &disjoint_covariant_overflow,
                            ctx,
                            unify_steps,
                            span,
                            0,
                        )? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                (Ty::Record(r1), Ty::Named(n2, a2)) => {
                    unify_record_named(u, r1, n2, a2, ctx, unify_steps, span, depth)
                }
                (Ty::Named(n1, a1), Ty::Record(r2)) => {
                    unify_record_named(u, r2, n1, a1, ctx, unify_steps, span, depth)
                }
                (Ty::Variant(r1), Ty::Named(n2, a2)) => {
                    unify_variant_named(u, r1, n2, a2, ctx, unify_steps, span, depth)
                }
                (Ty::Named(n1, a1), Ty::Variant(r2)) => {
                    unify_variant_named(u, r2, n1, a1, ctx, unify_steps, span, depth)
                }
                (Ty::Record(r1), Ty::Record(r2)) => {
                    let Some((f1, t1)) = flatten_field_row_refs(r1, ctx, unify_steps, span)?
                    else {
                        return Ok(true);
                    };
                    let Some((f2, t2)) = flatten_field_row_refs(r2, ctx, unify_steps, span)?
                    else {
                        return Ok(true);
                    };
                    if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                        return Ok(false);
                    }
                    for (&k, &v1) in &f1 {
                        if let Some(&v2) = f2.get(k) {
                            if !types_overlap_eq(u, v1, v2, ctx, unify_steps, span, depth + 1)? {
                                return Ok(false);
                            }
                        } else if t2.is_none() {
                            return Ok(false);
                        }
                    }
                    if t1.is_none() {
                        for &k in f2.keys() {
                            if !f1.contains_key(k) {
                                return Ok(false);
                            }
                        }
                    }
                    Ok(true)
                }
                // Sum/width subtyping for structural polymorphic variants: two
                // variant rows overlap whenever they share any tag with
                // overlapping payloads, either is an empty closed bottom row,
                // or an open tail can instantiate to a tag present on the other.
                (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let Some((f1, t1)) = flatten_field_row_refs(r1, ctx, unify_steps, span)?
                    else {
                        return Ok(true);
                    };
                    let Some((f2, t2)) = flatten_field_row_refs(r2, ctx, unify_steps, span)?
                    else {
                        return Ok(true);
                    };
                    if (f1.is_empty() && t1.is_none()) || (f2.is_empty() && t2.is_none()) {
                        return Ok(true);
                    }
                    if t1.is_some() && t2.is_some() {
                        return Ok(true);
                    }
                    for (&k, &v1) in &f1 {
                        let step = super::cost::str_cost(k);
                        super::cost::charge_unify_steps(
                            unify_steps,
                            step,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, step).is_err() {
                            return Ok(true);
                        }
                        if let Some(&v2) = f2.get(k) {
                            if types_overlap_eq(u, v1, v2, ctx, unify_steps, span, depth + 1)? {
                                return Ok(true);
                            }
                        } else if t2.is_some() {
                            return Ok(true);
                        }
                    }
                    if t1.is_some() {
                        for &k in f2.keys() {
                            let step = super::cost::str_cost(k);
                            super::cost::charge_unify_steps(
                                unify_steps,
                                step,
                                "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                span,
                            )?;
                            if super::cost::debit_budget(&mut ctx.budget, step).is_err() {
                                return Ok(true);
                            }
                            if !f1.contains_key(k) {
                                return Ok(true);
                            }
                        }
                    }
                    Ok(false)
                }
                // Two function types are never provably disjoint under Castagna
                // intersection subtyping (`(A -> B) & (C -> D)` inhabits both).
                (Ty::Function { .. }, Ty::Function { .. }) => Ok(true),
                // Callable set subtyping (`Set[t1] <: Set[t1 | t2] <: (t1 | t2) -> Bool <: t2 -> Bool`),
                // callable keyword subtyping (`Keyword <: Map[Keyword, v] -> Option[v]`),
                // callable regex subtyping (`Regex <: String -> Bool`),
                // callable effect handles (`EffectHandle <: arg -> ret`), and
                // bare-label variant/ADT constructors (`[Tag ()] <: a -> [Tag a | r']`).
                (Ty::Set(_), Ty::Function { ret, .. })
                | (Ty::Function { ret, .. }, Ty::Set(_)) => {
                    types_overlap_eq(u, &Ty::Bool, ret, ctx, unify_steps, span, depth + 1)
                }
                (Ty::Regex, Ty::Function { arg, ret, .. })
                | (Ty::Function { arg, ret, .. }, Ty::Regex) => Ok(
                    types_overlap_eq(u, &Ty::String, arg, ctx, unify_steps, span, depth + 1)?
                        && types_overlap_eq(u, &Ty::Bool, ret, ctx, unify_steps, span, depth + 1)?,
                ),
                (
                    Ty::EffectHandle {
                        arg: ea, ret: er, ..
                    },
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                )
                | (
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                    Ty::EffectHandle {
                        arg: ea, ret: er, ..
                    },
                ) => Ok(
                    types_overlap_eq(u, ea, fa, ctx, unify_steps, span, depth + 1)?
                        && types_overlap_eq(u, er, fr, ctx, unify_steps, span, depth + 1)?,
                ),
                (
                    Ty::Variant(row),
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                )
                | (
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                    Ty::Variant(row),
                ) => {
                    let Some((fields, tail)) = flatten_field_row_refs(row, ctx, unify_steps, span)?
                    else {
                        return Ok(true);
                    };
                    if fields.is_empty() && tail.is_none() {
                        return Ok(true);
                    }
                    for (&tag, &payload_ty) in &fields {
                        let tag_step = 1usize.saturating_add(super::cost::str_cost(tag));
                        super::cost::charge_unify_steps(
                            unify_steps,
                            tag_step,
                            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                            span,
                        )?;
                        if super::cost::debit_budget(&mut ctx.budget, tag_step).is_err() {
                            return Ok(true);
                        }
                        if types_overlap_eq(
                            u,
                            payload_ty,
                            &Ty::Unit,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? && ty_overlaps_open_singleton_variant(
                            u,
                            tag,
                            fa,
                            fr,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )? {
                            return Ok(true);
                        }
                    }
                    if tail.is_some() {
                        ty_overlaps_any_unseen_open_variant(
                            u,
                            &fields,
                            fa,
                            fr,
                            ctx,
                            unify_steps,
                            span,
                            depth + 1,
                        )
                    } else {
                        Ok(false)
                    }
                }
                (
                    Ty::Named(n, a),
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                )
                | (
                    Ty::Function {
                        arg: fa, ret: fr, ..
                    },
                    Ty::Named(n, a),
                ) => {
                    let named_def = if matches!(t1, Ty::Named(..)) {
                        def1
                    } else {
                        def2
                    };
                    match named_def {
                        Some(super::TypeDef::Adt(adt)) if adt.param_count == a.len() => {
                            if !(adt.is_opaque && adt.sealed) {
                                for (ctor_name, payload_opt) in &adt.constructors {
                                    let ctor_step =
                                        1usize.saturating_add(super::cost::str_cost(ctor_name));
                                    super::cost::charge_unify_steps(
                                        unify_steps,
                                        ctor_step,
                                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                        span,
                                    )?;
                                    if super::cost::debit_budget(&mut ctx.budget, ctor_step)
                                        .is_err()
                                    {
                                        return Ok(true);
                                    }
                                    let unit_compatible = match payload_opt {
                                        None => true,
                                        Some(pte) => {
                                            let Some(payload_ty) =
                                                u.resolve_portable_ty_pure(pte, a, 0, ctx)
                                            else {
                                                return Ok(true);
                                            };
                                            types_overlap_eq(
                                                u,
                                                &payload_ty,
                                                &Ty::Unit,
                                                ctx,
                                                unify_steps,
                                                span,
                                                depth + 1,
                                            )?
                                        }
                                    };
                                    if unit_compatible
                                        && ty_overlaps_open_singleton_variant(
                                            u,
                                            ctor_name,
                                            fa,
                                            fr,
                                            ctx,
                                            unify_steps,
                                            span,
                                            depth + 1,
                                        )?
                                    {
                                        return Ok(true);
                                    }
                                }
                                Ok(false)
                            } else if adt.constructors.is_empty() {
                                ty_overlaps_sealed_adt_ctor(
                                    u,
                                    n,
                                    None,
                                    fa,
                                    fr,
                                    ctx,
                                    unify_steps,
                                    span,
                                    depth + 1,
                                )
                            } else {
                                for (ctor_name, payload_opt) in &adt.constructors {
                                    let ctor_step =
                                        1usize.saturating_add(super::cost::str_cost(ctor_name));
                                    super::cost::charge_unify_steps(
                                        unify_steps,
                                        ctor_step,
                                        "Type inference exceeded unification complexity limit while checking `Eq` overlap",
                                        span,
                                    )?;
                                    if super::cost::debit_budget(&mut ctx.budget, ctor_step)
                                        .is_err()
                                    {
                                        return Ok(true);
                                    }
                                    let Some(pte) = payload_opt else {
                                        continue;
                                    };
                                    let Some(payload_ty) =
                                        u.resolve_portable_ty_pure(pte, a, 0, ctx)
                                    else {
                                        return Ok(true);
                                    };
                                    if types_overlap_eq(
                                        u,
                                        &payload_ty,
                                        &Ty::Unit,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )? && ty_overlaps_sealed_adt_ctor(
                                        u,
                                        n,
                                        Some(ctor_name),
                                        fa,
                                        fr,
                                        ctx,
                                        unify_steps,
                                        span,
                                        depth + 1,
                                    )? {
                                        return Ok(true);
                                    }
                                }
                                Ok(false)
                            }
                        }
                        None => Ok(!matches!(
                            crate::common::nominal_display_name(n),
                            "Secret-Bytes" | "UserData"
                        )),
                        Some(_) => Ok(false),
                    }
                }
                (Ty::Keyword, Ty::Function { arg, ret, .. })
                | (Ty::Function { arg, ret, .. }, Ty::Keyword) => {
                    let map_kw = Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Var(TyVarId(0))));
                    if !types_overlap_eq(u, &map_kw, arg, ctx, unify_steps, span, depth + 1)? {
                        return Ok(false);
                    }
                    let opt_named = Ty::Named("Option".to_string(), vec![Ty::Var(TyVarId(0))]);
                    if types_overlap_eq(u, &opt_named, ret, ctx, unify_steps, span, depth + 1)? {
                        return Ok(true);
                    }
                    let mut opt_fields = BTreeMap::new();
                    opt_fields.insert("Some".to_string(), Ty::Var(TyVarId(0)));
                    opt_fields.insert("None".to_string(), Ty::Unit);
                    let opt_variant =
                        Ty::Variant(FieldRow::from_fields(opt_fields, Some(RowVarId(0))));
                    types_overlap_eq(u, &opt_variant, ret, ctx, unify_steps, span, depth + 1)
                }
                (
                    Ty::EffectHandle {
                        tag: t1,
                        arg: a1,
                        ret: r1,
                    },
                    Ty::EffectHandle {
                        tag: t2,
                        arg: a2,
                        ret: r2,
                    },
                ) => Ok(t1 == t2
                    && types_overlap_eq(u, a1, a2, ctx, unify_steps, span, depth + 1)?
                    && types_overlap_eq(u, r1, r2, ctx, unify_steps, span, depth + 1)?),
                _ => Ok(false),
            }
        }

        if !self.eq_overlap_heads_may_match(lhs, rhs) {
            return Ok(false);
        }
        if self.ensure_variance_table().is_err() {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while computing type variance",
                span,
            ));
        }
        let mut ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        let mut steps = self.limits.unify_steps;
        let res = types_overlap_eq(self, lhs, rhs, &mut ctx, &mut steps, span, 0);
        self.limits.unify_steps = steps;
        let overlapped = res?;
        let rep_consumed = ctx.consumed_steps(TRAIT_REP_WALK_BUDGET);
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            rep_consumed,
            "Type inference exceeded unification complexity limit while checking `Eq` overlap",
            span,
        )?;
        Ok(overlapped)
    }

    /// Returns `true` when `target` is one of `prelude.kk`'s canonical built-in
    /// `Eq` targets whose semantics match raw `Opcode::Equal` (`__prim-eq`).
    /// Semantic `std.*` `impl Eq`s (such as `std.queue`'s `impl Eq for Queue[a]`,
    /// which compares canonical FIFO order rather than raw record fields) must
    /// stay `false` so `==` / `!=` dispatches through their dictionary method.
    fn is_canonical_prelude_eq_target(target: &Ty) -> bool {
        match target {
            Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::List(_)
            | Ty::Set(_)
            | Ty::Map(_, _) => true,
            Ty::Named(name, _) => matches!(name.as_str(), "Ordering" | "Option" | "Result"),
            _ => false,
        }
    }

    /// Returns `true` when the in-scope `trait Eq` definition has the canonical
    /// single-parameter pure signature `trait Eq[a] = do eq :: a -> a -> Bool end`.
    pub(super) fn has_canonical_eq_trait(&self) -> bool {
        let Some(td) = self.traits.lookup_any("Eq") else {
            return false;
        };
        Self::is_canonical_eq_trait_def(td)
    }

    pub(super) fn is_canonical_eq_trait_def(td: &TraitDef) -> bool {
        use crate::compiler::interface::{PortableEffectRow, PortableEffectTail};
        if td.param_count != 1 || td.has_effect_param || td.methods.len() != 1 {
            return false;
        }
        let (mname, mty) = &td.methods[0];
        if mname != "eq" {
            return false;
        }
        let is_pure_eff = |eff: &Option<PortableEffectRow>| match eff {
            None => true,
            Some(row) => {
                row.tags.is_empty()
                    && row.resolved_tags.as_deref().unwrap_or_default().is_empty()
                    && matches!(row.tail, PortableEffectTail::Closed)
            }
        };
        let is_bool = |t: &PortableTypeExpr| {
            matches!(t, PortableTypeExpr::Bool)
                || matches!(t, PortableTypeExpr::Named(n, a) if n == "Bool" && a.is_empty())
        };
        match mty {
            PortableTypeExpr::Function {
                arg: a1,
                ret: r1,
                effects: e1,
            } if matches!(a1.as_ref(), PortableTypeExpr::Var(0)) && is_pure_eff(e1) => {
                match r1.as_ref() {
                    PortableTypeExpr::Function {
                        arg: a2,
                        ret: r2,
                        effects: e2,
                    } => {
                        matches!(a2.as_ref(), PortableTypeExpr::Var(0))
                            && is_bool(r2.as_ref())
                            && is_pure_eff(e2)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Returns `true` if `lit_ty` (a singleton or unit literal type) uses canonical
    /// built-in `Eq` in the current lexical scope, making occurrence narrowing on
    /// `x == <lit>` / `x != <lit>` sound.
    pub(super) fn is_canonical_eq_literal_ty(&self, lit_ty: &Ty) -> bool {
        let base = self.widen_singleton_or_refinement(lit_ty);
        if self.traits.given_dicts.iter().any(|g| {
            g.trait_name == "Eq"
                && g.has_canonical_eq_sig
                && self.resolve_ty(&g.target_ty) == base
        }) {
            return false;
        }
        if let Some(bucket) = self.traits.impl_by_trait.get("Eq") {
            for &idx in bucket.iter().rev() {
                let imp = &self.traits.impl_defs[idx];
                if !imp.has_canonical_eq_sig {
                    continue;
                }
                if self
                    .match_impl_target_inner(
                        &imp.target_template,
                        imp.param_count,
                        imp.effect_param_count,
                        &base,
                        None,
                    )
                    .is_some()
                {
                    return imp.is_canonical_eq;
                }
            }
        }
        true
    }

    fn ty_has_unbound_var_or_field_row(&self, ty: &Ty) -> bool {
        let opts = super::walk::TyDagWalkOpts::default_depth().with_record_constraints(false);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(
                ev,
                super::walk::TyDagEvent::UnboundTyVar(_, _)
                    | super::walk::TyDagEvent::FieldRowTail(
                        _,
                        Some(super::RowVarState::UnboundField { .. })
                    )
            )
        })
    }

    fn ty_has_unbound_field_row_at_or_below(&self, ty: &Ty, max_level: usize) -> bool {
        let opts = super::walk::TyDagWalkOpts::default_depth().with_record_constraints(false);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(
                ev,
                super::walk::TyDagEvent::FieldRowTail(
                    _,
                    Some(super::RowVarState::UnboundField { level, .. })
                ) if *level <= max_level
            )
        })
    }

    fn eq_visit_key(qname: &str, args: &[Ty]) -> String {
        if args.is_empty() {
            qname.to_string()
        } else {
            format!("{}<{:?}>", qname, args)
        }
    }

    /// Type-checks `left == right`, `left != right`, or value-equality `left ~~ right`,
    /// enforcing `trait Eq` on the unified/widened operand type (never skipping `Top`)
    /// and recording the resolved [`DictExpr`] in `trait_plan.eq_sites`.
    pub(super) fn check_eq_binop(
        &mut self,
        lt: &Ty,
        rt: &Ty,
        span: &Span,
        metered: bool,
    ) -> Result<DictExpr, Syntax> {
        self.check_eq_binop_into_wanted(lt, rt, span, metered, None, None)
    }

    /// Like [`Self::check_eq_binop`], routing any deferred `Eq` wanted constraint
    /// into `wanted_out` when supplied (used by post-frame-pop smartmatch drains).
    pub(super) fn check_eq_binop_into_wanted(
        &mut self,
        lt: &Ty,
        rt: &Ty,
        span: &Span,
        metered: bool,
        origin_id: Option<usize>,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
    ) -> Result<DictExpr, Syntax> {
        let (w_lt, w_rt) = if metered {
            (
                self.widen_singleton_or_refinement_metered(lt, span)?,
                self.widen_singleton_or_refinement_metered(rt, span)?,
            )
        } else {
            (
                self.widen_singleton_or_refinement(lt),
                self.widen_singleton_or_refinement(rt),
            )
        };
        let eq_ty = if self.is_top_ty(&w_lt) {
            w_lt
        } else if self.is_top_ty(&w_rt) {
            w_rt
        } else {
            self.unify(&w_lt, &w_rt, span)?;
            w_lt
        };
        self.drain_active_tuple_indices(span)?;

        let resolved_eq_ty = self.resolve_ty_metered(&eq_ty, span)?;

        if !self.ty_has_unbound_var_or_field_row(&resolved_eq_ty) {
            let mut eq_ctx = EqSolveCtx {
                eq_sig_filter: EqSigFilter::CanonicalOnly,
                ..EqSolveCtx::default()
            };
            self.traits.last_eq_rejection_hint = None;
            let solved = self.solve_constraint_inner(
                "Eq",
                &resolved_eq_ty,
                None,
                Some("eq"),
                None,
                span,
                0,
                &mut eq_ctx,
            )?;
            if let Some((dict, uses_sink)) = solved {
                if uses_sink.triggers_local_note() {
                    if uses_sink.propagates_to_impl() {
                        self.note_effect_escape_payload(&resolved_eq_ty);
                    } else {
                        self.note_effect_escape_payload_local_only(&resolved_eq_ty);
                    }
                    self.note_ty_escape_sink_vars(&resolved_eq_ty, span)?;
                }
                self.record_eq_site(span.key(), dict.clone());
                return Ok(dict);
            }
            return Err(self.make_eq_rejection_error(&resolved_eq_ty, span));
        }

        let cid = self.push_wanted_constraint_full(
            "Eq".to_string(),
            eq_ty,
            None,
            span.clone(),
            Some("eq".to_string()),
            None,
            origin_id,
            wanted_out,
            EqSigFilter::CanonicalOnly,
        );
        let dict = DictExpr::Deferred(cid);
        self.record_eq_site(span.key(), dict.clone());
        Ok(dict)
    }

    /// Priority 2 structural fallback for `trait Eq`: solves non-opaque
    /// records, ADTs, closed structural records, tuples, unions of `Eq` types,
    /// and prelude-free built-in primitives while strictly rejecting closures,
    /// `Secret-Bytes`, `UserData`, `EffectHandle`, sealed opaques without
    /// exported `impl Eq`, `Top` / negative types, open rows, `Regex`, and
    /// `F64Array`.
    #[allow(clippy::too_many_arguments)]
    fn solve_eq_structural(
        &mut self,
        target: &Ty,
        mut reduce: Option<&mut ReduceCtx<'_>>,
        span: &Span,
        depth: usize,
        eq_ctx: &mut EqSolveCtx,
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        if eq_ctx.dict_limit_exceeded || depth > 32 {
            return Ok(None);
        }
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while checking `Eq`",
            span,
        )?;

        match target {
            Ty::Never
            | Ty::Unit
            | Ty::Bool
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes => Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None))),

            Ty::Function { .. }
            | Ty::EffectHandle { .. }
            | Ty::Regex
            | Ty::FloatArray
            | Ty::Skolem(_, _)
            | Ty::Var(_) => Ok(None),

            Ty::Neg(inner) => {
                if let Ty::Neg(pos) = self.prune_ty_ref(inner) {
                    let pos = pos.clone();
                    self.solve_constraint_inner(
                        "Eq",
                        &pos,
                        None,
                        None,
                        reduce,
                        span,
                        depth + 1,
                        eq_ctx,
                    )
                } else {
                    Ok(None)
                }
            }

            Ty::Singleton(s) => {
                let base = s.base_ty();
                self.solve_constraint_inner(
                    "Eq",
                    &base,
                    None,
                    None,
                    reduce,
                    span,
                    depth + 1,
                    eq_ctx,
                )
            }

            Ty::Intersection(members) => {
                let mut positives: Vec<Ty> = Vec::new();
                for m in members {
                    match self.peel_double_neg(m) {
                        Ty::Neg(_) => {}
                        pos => positives.push(pos.clone()),
                    }
                }
                if positives.is_empty() {
                    return Ok(None);
                }
                if positives.len() == 1 {
                    return self.solve_constraint_inner(
                        "Eq",
                        &positives[0],
                        None,
                        None,
                        reduce,
                        span,
                        depth + 1,
                        eq_ctx,
                    );
                }
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let mut uses_sink = SolveSinkKind::None;
                for pos in &positives {
                    match self.solve_constraint_inner(
                        "Eq",
                        pos,
                        None,
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    )? {
                        Some((DictExpr::CanonicalEq, sk)) => {
                            uses_sink = uses_sink.join(sk);
                        }
                        Some((_, _)) => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            self.traits.last_eq_rejection_hint = Some(
                                "intersection member uses a custom or generic `Eq` implementation; narrow the type or write an explicit `impl Eq`".to_string(),
                            );
                            return Ok(None);
                        }
                        None => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            return Ok(None);
                        }
                    }
                }
                Ok(Some((DictExpr::CanonicalEq, uses_sink)))
            }

            Ty::Union(members) => {
                if members.is_empty() {
                    return Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None)));
                }
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let mut uses_sink = SolveSinkKind::None;
                for m in members {
                    match self.solve_constraint_inner(
                        "Eq",
                        m,
                        None,
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    )? {
                        Some((DictExpr::CanonicalEq, sk)) => {
                            uses_sink = uses_sink.join(sk);
                        }
                        Some((_, _)) => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            self.traits.last_eq_rejection_hint = Some(
                                "union member uses a custom or generic `Eq` implementation; match on the union variants or wrap it in a nominal type with an explicit `impl Eq`".to_string(),
                            );
                            return Ok(None);
                        }
                        None => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            return Ok(None);
                        }
                    }
                }
                Ok(Some((DictExpr::CanonicalEq, uses_sink)))
            }

            Ty::Tuple(elems) => {
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let prev_dict_nodes = eq_ctx.dict_nodes;
                let mut elem_dicts = Vec::with_capacity(elems.len());
                let mut uses_sink = SolveSinkKind::None;
                for e in elems {
                    if let Some((ed, sk)) = self.solve_constraint_inner(
                        "Eq",
                        e,
                        None,
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    )? {
                        uses_sink = uses_sink.join(sk);
                        elem_dicts.push(ed);
                    } else {
                        if let (Some(r), Some((sl, su))) = (reduce.as_deref_mut(), saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        return Ok(None);
                    }
                }
                if elem_dicts.iter().all(|d| matches!(d, DictExpr::CanonicalEq)) {
                    eq_ctx.dict_nodes = prev_dict_nodes;
                    Ok(Some((DictExpr::CanonicalEq, uses_sink)))
                } else {
                    if !eq_ctx.charge_dict_nodes(1usize.saturating_add(elem_dicts.len())) {
                        if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        self.traits.last_eq_rejection_hint = Some(format!(
                            "structural `Eq` expansion exceeded maximum dictionary size ({} nodes); write an explicit `impl Eq` for the enclosing type",
                            MAX_EQ_DICT_NODES
                        ));
                        return Ok(None);
                    }
                    Ok(Some((DictExpr::TupleEq(elem_dicts), uses_sink)))
                }
            }

            Ty::List(elem) | Ty::Set(elem) => {
                // Reached only in prelude-free mode (when `impl Eq for List/Set` is absent).
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                match self.solve_constraint_inner(
                    "Eq",
                    elem,
                    None,
                    None,
                    reduce.as_deref_mut(),
                    span,
                    depth + 1,
                    eq_ctx,
                )? {
                    Some((DictExpr::CanonicalEq, sk)) => Ok(Some((DictExpr::CanonicalEq, sk))),
                    Some((_, _)) => {
                        if let (Some(r), Some((sl, su))) = (reduce.as_deref_mut(), saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        self.traits.last_eq_rejection_hint = Some(
                            "collection element uses a custom or generic `Eq` implementation without prelude container `impl Eq` in scope".to_string(),
                        );
                        Ok(None)
                    }
                    None => {
                        if let (Some(r), Some((sl, su))) = (reduce.as_deref_mut(), saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        Ok(None)
                    }
                }
            }

            Ty::Map(k, v) => {
                // Reached only in prelude-free mode (when `impl Eq for Map` is absent).
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let k_res = self.solve_constraint_inner(
                    "Eq",
                    k,
                    None,
                    None,
                    reduce.as_deref_mut(),
                    span,
                    depth + 1,
                    eq_ctx,
                )?;
                let v_res = match k_res {
                    Some((DictExpr::CanonicalEq, sk1)) => {
                        match self.solve_constraint_inner(
                            "Eq",
                            v,
                            None,
                            None,
                            reduce.as_deref_mut(),
                            span,
                            depth + 1,
                            eq_ctx,
                        )? {
                            Some((DictExpr::CanonicalEq, sk2)) => Some(sk1.join(sk2)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(sk) = v_res {
                    Ok(Some((DictExpr::CanonicalEq, sk)))
                } else {
                    if let (Some(r), Some((sl, su))) = (reduce.as_deref_mut(), saved_abs) {
                        r.abstracted.truncate(sl);
                        r.used_abstracted = su;
                    }
                    Ok(None)
                }
            }

            Ty::Record(row) => {
                let Some(fields) = self.flatten_closed_field_row_cow(row) else {
                    return Ok(None);
                };
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let prev_dict_nodes = eq_ctx.dict_nodes;
                let mut field_dicts = Vec::with_capacity(fields.len());
                let mut uses_sink = SolveSinkKind::None;
                for (fname, fty) in fields {
                    if let Some((fd, sk)) = self.solve_constraint_inner(
                        "Eq",
                        &fty,
                        None,
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    )? {
                        uses_sink = uses_sink.join(sk);
                        field_dicts.push((fname, fd));
                    } else {
                        if let (Some(r), Some((sl, su))) = (reduce.as_deref_mut(), saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        return Ok(None);
                    }
                }
                if field_dicts
                    .iter()
                    .all(|(_, d)| matches!(d, DictExpr::CanonicalEq))
                {
                    eq_ctx.dict_nodes = prev_dict_nodes;
                    Ok(Some((DictExpr::CanonicalEq, uses_sink)))
                } else {
                    if !eq_ctx.charge_dict_nodes(1usize.saturating_add(field_dicts.len())) {
                        if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                            r.abstracted.truncate(sl);
                            r.used_abstracted = su;
                        }
                        self.traits.last_eq_rejection_hint = Some(format!(
                            "structural `Eq` expansion exceeded maximum dictionary size ({} nodes); write an explicit `impl Eq` for the enclosing type",
                            MAX_EQ_DICT_NODES
                        ));
                        return Ok(None);
                    }
                    let owned_field_dicts = field_dicts
                        .into_iter()
                        .map(|(fname, fd)| (fname.into_owned(), fd))
                        .collect();
                    Ok(Some((DictExpr::RecordEq(owned_field_dicts), uses_sink)))
                }
            }

            Ty::Variant(row) => {
                let Some(fields) = self.flatten_closed_field_row_cow(row) else {
                    return Ok(None);
                };
                let saved_abs = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let mut uses_sink = SolveSinkKind::None;
                for (vname, pty) in fields {
                    match self.solve_constraint_inner(
                        "Eq",
                        &pty,
                        None,
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                        eq_ctx,
                    )? {
                        Some((DictExpr::CanonicalEq, sk)) => {
                            uses_sink = uses_sink.join(sk);
                        }
                        Some((_, _)) => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            self.traits.last_eq_rejection_hint = Some(format!(
                                "variant `{}` payload uses a custom or generic `Eq` implementation; define a nominal type with an explicit `impl Eq`",
                                vname
                            ));
                            return Ok(None);
                        }
                        None => {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            return Ok(None);
                        }
                    }
                }
                Ok(Some((DictExpr::CanonicalEq, uses_sink)))
            }

            Ty::Named(name, args) => {
                let display_name = crate::common::nominal_display_name(name);
                if matches!(display_name, "Secret-Bytes" | "UserData") {
                    return Ok(None);
                }
                enum EqNamedKind {
                    Record {
                        name: String,
                        qualified_name: String,
                    },
                    Adt {
                        name: String,
                        qualified_name: String,
                    },
                    Expand {
                        qualified_name: String,
                    },
                    Builtin,
                }
                let kind = match self.lookup_canonical_type_def(name) {
                    Some(super::TypeDef::Record(rdef)) => {
                        if (rdef.is_opaque && rdef.sealed) || rdef.param_count != args.len() {
                            return Ok(None);
                        }
                        EqNamedKind::Record {
                            name: rdef.name.clone(),
                            qualified_name: rdef.qualified_name.clone(),
                        }
                    }
                    Some(super::TypeDef::Adt(adt)) => {
                        if (adt.is_opaque && adt.sealed) || adt.param_count != args.len() {
                            return Ok(None);
                        }
                        EqNamedKind::Adt {
                            name: adt.name.clone(),
                            qualified_name: adt.qualified_name.clone(),
                        }
                    }
                    Some(
                        super::TypeDef::Alias {
                            qualified_name,
                            param_count,
                            ..
                        }
                        | super::TypeDef::Contract {
                            qualified_name,
                            param_count,
                            ..
                        },
                    ) => {
                        if *param_count != args.len() {
                            return Ok(None);
                        }
                        EqNamedKind::Expand {
                            qualified_name: qualified_name.clone(),
                        }
                    }
                    None => EqNamedKind::Builtin,
                };
                match kind {
                    EqNamedKind::Record {
                        name: rdef_name,
                        qualified_name,
                    } => {
                        if !self.scopes.session_dep_capture_stack.is_empty() {
                            self.record_session_ty_deps(target);
                        }
                        let mut resolved_args = Vec::with_capacity(args.len());
                        for a in args {
                            resolved_args.push(self.resolve_ty_metered(a, span)?);
                        }
                        let visit_key = Self::eq_visit_key(&qualified_name, &resolved_args);
                        if eq_ctx.visiting.contains(&visit_key) {
                            eq_ctx.cycle_targets.insert(visit_key);
                            return Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None)));
                        }
                        let clone_cost = match self.lookup_canonical_type_def(name) {
                            Some(super::TypeDef::Record(rdef)) => {
                                let rem =
                                    super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                                super::cost::record_fields_cost_capped(
                                    &rdef.fields,
                                    rem.saturating_add(1),
                                )
                            }
                            _ => return Ok(None),
                        };
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            clone_cost,
                            "Type inference exceeded unification complexity limit while checking structural `Eq`",
                            span,
                        )?;
                        let rdef_fields = match self.lookup_canonical_type_def(name) {
                            Some(super::TypeDef::Record(rdef)) => rdef.fields.clone(),
                            _ => return Ok(None),
                        };
                        eq_ctx.visiting.insert(visit_key.clone());
                        let saved_abs = reduce
                            .as_ref()
                            .map(|r| (r.abstracted.len(), r.used_abstracted));
                        let prev_dict_nodes = eq_ctx.dict_nodes;
                        let mut field_dicts = Vec::with_capacity(rdef_fields.len());
                        let mut uses_sink = SolveSinkKind::None;
                        let mut failed = false;
                        for (fname, fte) in &rdef_fields {
                            let prev_open = self.limits.resolve_open_record_as_row;
                            self.limits.resolve_open_record_as_row = true;
                            let fty_res =
                                self.resolve_portable_type_expr(fte, &resolved_args, None, span);
                            self.limits.resolve_open_record_as_row = prev_open;
                            let fty = match fty_res {
                                Ok(t) => t,
                                Err(err) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    return Err(err);
                                }
                            };
                            let solved = self.solve_constraint_inner(
                                "Eq",
                                &fty,
                                None,
                                None,
                                reduce.as_deref_mut(),
                                span,
                                depth + 1,
                                eq_ctx,
                            );
                            match solved {
                                Ok(Some((fd, sk))) => {
                                    uses_sink = uses_sink.join(sk);
                                    field_dicts.push((fname.clone(), fd));
                                }
                                Ok(None) => {
                                    failed = true;
                                    break;
                                }
                                Err(err) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    return Err(err);
                                }
                            }
                        }
                        eq_ctx.visiting.remove(&visit_key);
                        let hit_self_cycle = eq_ctx.cycle_targets.remove(&visit_key);
                        if failed {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            return Ok(None);
                        }
                        let all_canonical = field_dicts
                            .iter()
                            .all(|(_, d)| matches!(d, DictExpr::CanonicalEq));
                        if all_canonical {
                            eq_ctx.dict_nodes = prev_dict_nodes;
                            Ok(Some((DictExpr::CanonicalEq, uses_sink)))
                        } else if hit_self_cycle {
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            self.traits.last_eq_rejection_hint = Some(format!(
                                "recursive record `{}` contains a field using a custom or generic `Eq` implementation; write an explicit `impl Eq for {}`",
                                rdef_name, rdef_name
                            ));
                            Ok(None)
                        } else {
                            if !eq_ctx.charge_dict_nodes(1usize.saturating_add(field_dicts.len())) {
                                if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                    r.abstracted.truncate(sl);
                                    r.used_abstracted = su;
                                }
                                self.traits.last_eq_rejection_hint = Some(format!(
                                    "structural `Eq` expansion exceeded maximum dictionary size ({} nodes); write an explicit `impl Eq for {}`",
                                    MAX_EQ_DICT_NODES, rdef_name
                                ));
                                return Ok(None);
                            }
                            Ok(Some((DictExpr::RecordEq(field_dicts), uses_sink)))
                        }
                    }

                    EqNamedKind::Adt {
                        name: adt_name,
                        qualified_name,
                    } => {
                        if !self.scopes.session_dep_capture_stack.is_empty() {
                            self.record_session_ty_deps(target);
                        }
                        let mut resolved_args = Vec::with_capacity(args.len());
                        for a in args {
                            resolved_args.push(self.resolve_ty_metered(a, span)?);
                        }
                        let visit_key = Self::eq_visit_key(&qualified_name, &resolved_args);
                        if eq_ctx.visiting.contains(&visit_key) {
                            eq_ctx.cycle_targets.insert(visit_key);
                            return Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None)));
                        }
                        let clone_cost = match self.lookup_canonical_type_def(name) {
                            Some(super::TypeDef::Adt(adt)) => {
                                let rem =
                                    super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                                super::cost::adt_constructors_cost_capped(
                                    &adt.constructors,
                                    rem.saturating_add(1),
                                )
                            }
                            _ => return Ok(None),
                        };
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            clone_cost,
                            "Type inference exceeded unification complexity limit while checking structural `Eq`",
                            span,
                        )?;
                        let adt_constructors = match self.lookup_canonical_type_def(name) {
                            Some(super::TypeDef::Adt(adt)) => adt.constructors.clone(),
                            _ => return Ok(None),
                        };
                        eq_ctx.visiting.insert(visit_key.clone());
                        let saved_abs = reduce
                            .as_ref()
                            .map(|r| (r.abstracted.len(), r.used_abstracted));
                        let mut uses_sink = SolveSinkKind::None;
                        for (ctor_name, payload_opt) in &adt_constructors {
                            let Some(pte) = payload_opt else {
                                continue;
                            };
                            let prev_open = self.limits.resolve_open_record_as_row;
                            self.limits.resolve_open_record_as_row = true;
                            let pty_res =
                                self.resolve_portable_type_expr(pte, &resolved_args, None, span);
                            self.limits.resolve_open_record_as_row = prev_open;
                            let pty = match pty_res {
                                Ok(t) => t,
                                Err(err) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    return Err(err);
                                }
                            };
                            let solved = self.solve_constraint_inner(
                                "Eq",
                                &pty,
                                None,
                                None,
                                reduce.as_deref_mut(),
                                span,
                                depth + 1,
                                eq_ctx,
                            );
                            match solved {
                                Ok(Some((DictExpr::CanonicalEq, sk))) => {
                                    uses_sink = uses_sink.join(sk);
                                }
                                Ok(Some((_, _))) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    if let (Some(r), Some((sl, su))) =
                                        (reduce.as_deref_mut(), saved_abs)
                                    {
                                        r.abstracted.truncate(sl);
                                        r.used_abstracted = su;
                                    }
                                    self.traits.last_eq_rejection_hint = Some(format!(
                                        "ADT `{}` variant `{}` contains a payload using a custom or generic `Eq` implementation; write an explicit `impl Eq for {}`",
                                        adt_name, ctor_name, adt_name
                                    ));
                                    return Ok(None);
                                }
                                Ok(None) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    if let (Some(r), Some((sl, su))) =
                                        (reduce.as_deref_mut(), saved_abs)
                                    {
                                        r.abstracted.truncate(sl);
                                        r.used_abstracted = su;
                                    }
                                    return Ok(None);
                                }
                                Err(err) => {
                                    eq_ctx.visiting.remove(&visit_key);
                                    eq_ctx.cycle_targets.remove(&visit_key);
                                    return Err(err);
                                }
                            }
                        }
                        eq_ctx.visiting.remove(&visit_key);
                        eq_ctx.cycle_targets.remove(&visit_key);
                        Ok(Some((DictExpr::CanonicalEq, uses_sink)))
                    }

                    EqNamedKind::Expand { qualified_name } => {
                        let mut resolved_args = Vec::with_capacity(args.len());
                        for a in args {
                            resolved_args.push(self.resolve_ty_metered(a, span)?);
                        }
                        let visit_key = Self::eq_visit_key(&qualified_name, &resolved_args);
                        if eq_ctx.visiting.contains(&visit_key) {
                            eq_ctx.cycle_targets.insert(visit_key);
                            return Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None)));
                        }
                        let clone_cost = match self.lookup_canonical_type_def(name) {
                            Some(
                                super::TypeDef::Alias {
                                    target: target_pte, ..
                                }
                                | super::TypeDef::Contract {
                                    base: target_pte, ..
                                },
                            ) => {
                                let rem =
                                    super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                                super::cost::portable_type_expr_cost_capped(
                                    target_pte,
                                    rem.saturating_add(1),
                                )
                            }
                            _ => return Ok(None),
                        };
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            clone_cost,
                            "Type inference exceeded unification complexity limit while checking structural `Eq`",
                            span,
                        )?;
                        let target_pte = match self.lookup_canonical_type_def(name) {
                            Some(
                                super::TypeDef::Alias {
                                    target: target_pte, ..
                                }
                                | super::TypeDef::Contract {
                                    base: target_pte, ..
                                },
                            ) => target_pte.clone(),
                            _ => return Ok(None),
                        };
                        eq_ctx.visiting.insert(visit_key.clone());
                        let prev_open = self.limits.resolve_open_record_as_row;
                        self.limits.resolve_open_record_as_row = true;
                        let expanded_res =
                            self.resolve_portable_type_expr(&target_pte, &resolved_args, None, span);
                        self.limits.resolve_open_record_as_row = prev_open;
                        let expanded = match expanded_res {
                            Ok(t) => t,
                            Err(err) => {
                                eq_ctx.visiting.remove(&visit_key);
                                eq_ctx.cycle_targets.remove(&visit_key);
                                return Err(err);
                            }
                        };
                        let saved_abs = reduce
                            .as_ref()
                            .map(|r| (r.abstracted.len(), r.used_abstracted));
                        let res = self.solve_constraint_inner(
                            "Eq",
                            &expanded,
                            None,
                            None,
                            reduce.as_deref_mut(),
                            span,
                            depth + 1,
                            eq_ctx,
                        );
                        eq_ctx.visiting.remove(&visit_key);
                        let hit_self_cycle = eq_ctx.cycle_targets.remove(&visit_key);
                        if hit_self_cycle
                            && matches!(
                                &res,
                                Ok(Some((d, _))) if !matches!(d, DictExpr::CanonicalEq)
                            )
                        {
                            if let (Some(r), Some((sl, su))) =
                                (reduce.as_deref_mut(), saved_abs)
                            {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            self.traits.last_eq_rejection_hint = Some(
                                "recursive type alias contains a custom or generic `Eq` implementation; write an explicit `impl Eq`".to_string(),
                            );
                            return Ok(None);
                        }
                        if matches!(&res, Ok(None)) {
                            if let (Some(r), Some((sl, su))) =
                                (reduce.as_deref_mut(), saved_abs)
                            {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                        }
                        res
                    }

                    EqNamedKind::Builtin => match display_name {
                        "Ordering" if args.is_empty() => {
                            Ok(Some((DictExpr::CanonicalEq, SolveSinkKind::None)))
                        }
                        "Option" if args.len() == 1 => {
                            let saved_abs = reduce
                                .as_ref()
                                .map(|r| (r.abstracted.len(), r.used_abstracted));
                            match self.solve_constraint_inner(
                                "Eq",
                                &args[0],
                                None,
                                None,
                                reduce.as_deref_mut(),
                                span,
                                depth + 1,
                                eq_ctx,
                            )? {
                                Some((DictExpr::CanonicalEq, sk)) => {
                                    Ok(Some((DictExpr::CanonicalEq, sk)))
                                }
                                _ => {
                                    if let (Some(r), Some((sl, su))) =
                                        (reduce.as_deref_mut(), saved_abs)
                                    {
                                        r.abstracted.truncate(sl);
                                        r.used_abstracted = su;
                                    }
                                    Ok(None)
                                }
                            }
                        }
                        "Result" if args.len() == 2 => {
                            let saved_abs = reduce
                                .as_ref()
                                .map(|r| (r.abstracted.len(), r.used_abstracted));
                            let r1 = self.solve_constraint_inner(
                                "Eq",
                                &args[0],
                                None,
                                None,
                                reduce.as_deref_mut(),
                                span,
                                depth + 1,
                                eq_ctx,
                            )?;
                            if let Some((DictExpr::CanonicalEq, sk1)) = r1 {
                                let r2 = self.solve_constraint_inner(
                                    "Eq",
                                    &args[1],
                                    None,
                                    None,
                                    reduce.as_deref_mut(),
                                    span,
                                    depth + 1,
                                    eq_ctx,
                                )?;
                                if let Some((DictExpr::CanonicalEq, sk2)) = r2 {
                                    return Ok(Some((DictExpr::CanonicalEq, sk1.join(sk2))));
                                }
                            }
                            if let (Some(r), Some((sl, su))) = (reduce, saved_abs) {
                                r.abstracted.truncate(sl);
                                r.used_abstracted = su;
                            }
                            Ok(None)
                        }
                        _ => Ok(None),
                    },
                }
            }

            _ => Ok(None),
        }
    }

    /// Returns `true` if `row` terminates in an open row tail (unbound or skolem
    /// `RowVarId`, or a cyclic/malformed `LinkField` chain), following
    /// `RowVarState::LinkField` links iteratively with zero field cloning.
    fn field_row_is_open(&self, row: &FieldRow) -> bool {
        let mut cur = row;
        let mut visited: HashSet<RowVarId> = HashSet::new();
        loop {
            match cur {
                FieldRow::Empty => return false,
                FieldRow::Extend { tail, .. } => cur = tail,
                FieldRow::Var(id) => {
                    if !visited.insert(*id) {
                        return true;
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(super::RowVarState::LinkField(next)) => cur = next,
                        Some(
                            super::RowVarState::UnboundField { .. }
                            | super::RowVarState::SkolemField { .. },
                        )
                        | None => return true,
                        _ => return true,
                    }
                }
            }
        }
    }

    /// Flattens a closed `FieldRow` into borrowed `(&str, &Ty)` entries
    /// preserving outermost-wins shadowing with zero cloning, returning `None`
    /// immediately before inserting any field entries if `row` is open.
    fn flatten_closed_field_row_refs<'a>(
        &'a self,
        row: &'a FieldRow,
    ) -> Option<BTreeMap<&'a str, &'a Ty>> {
        if self.field_row_is_open(row) {
            return None;
        }
        let mut fields: BTreeMap<&'a str, &'a Ty> = BTreeMap::new();
        let mut cur = row;
        let mut visited: HashSet<RowVarId> = HashSet::new();
        loop {
            match cur {
                FieldRow::Empty => return Some(fields),
                FieldRow::Var(id) => {
                    if !visited.insert(*id) {
                        return None;
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(super::RowVarState::LinkField(next)) => cur = next,
                        _ => return None,
                    }
                }
                FieldRow::Extend { label, ty, tail } => {
                    fields.entry(label.as_str()).or_insert(ty.as_ref());
                    cur = tail;
                }
            }
        }
    }

    /// Flattens a closed `FieldRow` for `&mut self` callers with zero cloning
    /// on all direct `FieldRow::Extend` nodes (`Cow::Borrowed`), falling back
    /// to `Cow::Owned` only for non-shadowed entries behind a
    /// `RowVarState::LinkField` indirection. Returns `None` with zero cloning
    /// when `row` is open.
    fn flatten_closed_field_row_cow<'a>(
        &self,
        row: &'a FieldRow,
    ) -> Option<BTreeMap<alloc::borrow::Cow<'a, str>, alloc::borrow::Cow<'a, Ty>>> {
        if self.field_row_is_open(row) {
            return None;
        }
        let mut fields: BTreeMap<alloc::borrow::Cow<'a, str>, alloc::borrow::Cow<'a, Ty>> =
            BTreeMap::new();
        let mut cur = row;
        while let FieldRow::Extend { label, ty, tail } = cur {
            fields
                .entry(alloc::borrow::Cow::Borrowed(label.as_str()))
                .or_insert(alloc::borrow::Cow::Borrowed(ty.as_ref()));
            cur = tail;
        }
        let mut visited: HashSet<RowVarId> = HashSet::new();
        let mut linked_cur: Option<&FieldRow> = match cur {
            FieldRow::Empty => None,
            FieldRow::Var(id) => {
                visited.insert(*id);
                match self.arena.row_vars.get(id.0) {
                    Some(super::RowVarState::LinkField(next)) => Some(next),
                    _ => return None,
                }
            }
            FieldRow::Extend { .. } => unreachable!(),
        };
        while let Some(node) = linked_cur {
            match node {
                FieldRow::Empty => break,
                FieldRow::Var(id) => {
                    if !visited.insert(*id) {
                        return None;
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(super::RowVarState::LinkField(next)) => linked_cur = Some(next),
                        _ => return None,
                    }
                }
                FieldRow::Extend { label, ty, tail } => {
                    if !fields.contains_key(label.as_str()) {
                        fields.insert(
                            alloc::borrow::Cow::Owned(label.clone()),
                            alloc::borrow::Cow::Owned((**ty).clone()),
                        );
                    }
                    linked_cur = Some(tail);
                }
            }
        }
        Some(fields)
    }

    fn make_eq_rejection_error(&mut self, target: &Ty, span: &Span) -> Syntax {
        let mut err = Syntax::error(&format!("No `impl` of trait `Eq` for `{}`", target), span);
        if let Some(hint) = self.traits.last_eq_rejection_hint.take() {
            return err.with_hint(hint);
        }
        match target {
            Ty::Function { .. } => {
                err = err.with_hint("functions and closures do not support equality comparison");
            }
            Ty::EffectHandle { .. } => {
                err = err.with_hint("effect handles do not support equality comparison");
            }
            Ty::Regex => {
                err = err.with_hint("compiled `Regex` values do not support equality comparison");
            }
            Ty::FloatArray => {
                err = err.with_hint("`F64Array` does not implement `Eq`; convert with `f64-to-list` or define `impl Eq`");
            }
            Ty::Neg(inner) if matches!(self.prune_ty_ref(inner), Ty::Never) => {
                err = err.with_hint(
                    "narrow `Top` with `is-...` or `match` before comparing with `==` / `!=`",
                );
            }
            Ty::Neg(_) => {
                err = err.with_hint(
                    "narrow negated types to a concrete `Eq` type before comparing with `==` / `!=`",
                );
            }
            Ty::Record(row) if self.field_row_is_open(row) => {
                err = err.with_hint(
                    "open record rows cannot be compared with `==` / `!=`; close the row or add an `Eq` constraint",
                );
            }
            Ty::Variant(row) if self.field_row_is_open(row) => {
                err = err.with_hint(
                    "open variant rows cannot be compared with `==` / `!=`; close the row or use a nominal `type`",
                );
            }
            Ty::Named(n, _) => {
                let dname = crate::common::nominal_display_name(n);
                if dname == "Secret-Bytes" {
                    err = err.with_hint(
                        "use `secret-ct-eq` for constant-time `Secret-Bytes` comparison",
                    );
                } else if dname == "UserData" {
                    err = err.with_hint(
                        "opaque host handles (`UserData`) do not support equality comparison",
                    );
                } else if let Some(super::TypeDef::Record(rdef)) =
                    self.lookup_canonical_type_def(n)
                {
                    if rdef.is_opaque && rdef.sealed {
                        err = err.with_hint(format!(
                            "sealed opaque type `{}` does not export `impl Eq`; implement and export `impl Eq for {}` inside its defining module",
                            rdef.name, rdef.name
                        ));
                    }
                } else if let Some(super::TypeDef::Adt(adt)) = self.lookup_canonical_type_def(n) {
                    if adt.is_opaque && adt.sealed {
                        err = err.with_hint(format!(
                            "sealed opaque type `{}` does not export `impl Eq`; implement and export `impl Eq for {}` inside its defining module",
                            adt.name, adt.name
                        ));
                    }
                }
            }
            _ => {}
        }
        err
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_constraint_reducing(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        eq_sig_filter: EqSigFilter,
        gen_set: &HashSet<TyVarId>,
        gen_row_set: &HashSet<RowVarId>,
        allow_abstract: bool,
        allow_existing_abstract: bool,
        abstracted: &mut Vec<(TraitBound, UniqueSymbol)>,
        span: &Span,
        depth: usize,
    ) -> Result<(Option<(DictExpr, SolveSinkKind)>, bool), Syntax> {
        let mut ctx = ReduceCtx {
            gen_set,
            gen_row_set,
            allow_abstract,
            allow_existing_abstract,
            abstracted,
            used_abstracted: false,
        };
        let mut eq_ctx = EqSolveCtx {
            eq_sig_filter,
            ..EqSolveCtx::default()
        };
        let res = self.solve_constraint_inner(
            trait_name,
            ty,
            wanted_eff,
            method_name,
            Some(&mut ctx),
            span,
            depth,
            &mut eq_ctx,
        )?;
        Ok((res, ctx.used_abstracted))
    }

    /// Attempts to construct a [`DictExpr`] proving `trait_name` holds for `ty`
    /// using local givens, active self-impls, and in-scope `impl` declarations.
    /// Returns `(dict, sink_kind)` so callers propagate dynamic escape sinks
    /// across concrete, transitive, self-impl, and given selections.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn solve_constraint(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        eq_sig_filter: EqSigFilter,
        span: &Span,
        depth: usize,
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        let mut eq_ctx = EqSolveCtx {
            eq_sig_filter,
            ..EqSolveCtx::default()
        };
        self.solve_constraint_inner(
            trait_name,
            ty,
            wanted_eff,
            method_name,
            None,
            span,
            depth,
            &mut eq_ctx,
        )
    }

    /// Attempts to resolve a `lhs ~~ rhs` smartmatch expression via an in-scope
    /// static `Accepts pat val [can e]` trait `impl` or local given dictionary.
    /// Performs unique-candidate improvement when `pat` is concrete and `val` is
    /// still an unbound type variable.
    pub(super) fn try_resolve_smartmatch_accepts_into_wanted(
        &mut self,
        sm: &DeferredSmartMatch,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
    ) -> Result<bool, Syntax> {
        let Some((_, accepts_has_eff)) = self.accepts_trait_arity_and_eff() else {
            return Ok(false);
        };

        let mut pat = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.rhs_ty));
        let mut val = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.lhs_ty));

        // 1. Check local `GivenDict`s (`Accepts p v => ...`) first.
        let has_given = self.traits.given_dicts.iter().any(|g| {
            if g.trait_name != "Accepts" {
                return false;
            }
            if let Ty::Tuple(elems) = self.resolve_ty(&g.target_ty) {
                elems.len() == 2 && elems[0] == pat && elems[1] == val
            } else {
                false
            }
        });
        if has_given {
            let wanted_eff = accepts_has_eff.then(|| sm.eff.clone());
            let cid = self.push_wanted_constraint_to(
                "Accepts".to_string(),
                Ty::Tuple(vec![pat, val]),
                wanted_eff,
                sm.span.clone(),
                Some("accepts".to_string()),
                Some(sm.id),
                wanted_out,
                EqSigFilter::Any,
            );
            self.record_smartmatch_site(sm.span.key(), DictExpr::Deferred(cid));
            return Ok(true);
        }

        // 2. If `(pat, val)` contains any unbound `Ty::Var` and at least one
        //    side has a concrete outer constructor (e.g. `Spec (Option Int)` vs
        //    `Option ?a`, `Regex` vs `?x`, or `Spec (Option ?a)` vs `Option Int`),
        //    check for a strictly unique matching `impl Accepts` and unify its
        //    instantiated template with `(pat, val)`.
        let target_pre = Ty::Tuple(vec![pat.clone(), val.clone()]);
        if !matches!(pat, Ty::Var(_))
            && self.try_improve_unique_multi_param_impl("Accepts", &target_pre, &sm.span)?
        {
            pat = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.rhs_ty));
            val = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.lhs_ty));
        }

        // 3. Check whether any in-scope `impl Accepts` matches `(pat, val)`.
        let target_tuple = Ty::Tuple(vec![pat.clone(), val.clone()]);
        let mut matched_canon_deps = Vec::new();
        let capture_deps = !self.scopes.session_dep_capture_stack.is_empty();
        let matches_any_impl = self
            .traits
            .impl_by_trait
            .get("Accepts")
            .is_some_and(|bucket| {
                bucket.iter().any(|&idx| {
                    let imp = &self.traits.impl_defs[idx];
                    matched_canon_deps.clear();
                    self.match_impl_target_inner(
                        &imp.target_template,
                        imp.param_count,
                        imp.effect_param_count,
                        &target_tuple,
                        capture_deps.then_some(&mut matched_canon_deps),
                    )
                    .is_some()
                })
            });
        if !matches_any_impl {
            return Ok(false);
        }
        if capture_deps {
            for (qname, is_sealed) in &matched_canon_deps {
                Self::record_session_canonical_dep_qname_on(
                    &mut self.scopes.session_dep_capture_stack,
                    qname,
                    *is_sealed,
                );
            }
            self.record_session_ty_deps(&target_tuple);
        }

        let wanted_eff = accepts_has_eff.then(|| sm.eff.clone());
        let cid = self.push_wanted_constraint_to(
            "Accepts".to_string(),
            target_tuple,
            wanted_eff,
            sm.span.clone(),
            Some("accepts".to_string()),
            Some(sm.id),
            wanted_out,
            EqSigFilter::Any,
        );
        self.record_smartmatch_site(sm.span.key(), DictExpr::Deferred(cid));
        Ok(true)
    }

    /// Resolves a `lhs ~~ rhs` smartmatch whose `rhs` is concrete (not a bare
    /// `Ty::Var`). Returns `Ok(true)` when resolved, or `Ok(false)` when `rhs`
    /// is a compound type containing an unbound variable with ambiguous potential
    /// `Accepts` impls and `allow_defer_compound` is `true`.
    pub(super) fn resolve_concrete_smartmatch_into_wanted(
        &mut self,
        sm: &DeferredSmartMatch,
        mut wanted_out: Option<&mut Vec<WantedConstraint>>,
        allow_defer_compound: bool,
    ) -> Result<bool, Syntax> {
        let pruned_rt = self.prune_ty(&sm.rhs_ty);
        match pruned_rt {
            Ty::Regex => {
                self.clear_smartmatch_site(sm.span.key());
                let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                self.unify(&w_lt, &Ty::String, &sm.lhs_span).map_err(|err| {
                    err.with_hint("regex smartmatch `~~` requires a `String` on the left-hand side")
                })?;
                Ok(true)
            }
            Ty::Function { arg, ret, effect } => {
                self.clear_smartmatch_site(sm.span.key());
                if self.ty_needs_bidirectional(&sm.lhs_ty) || self.ty_needs_bidirectional(&arg) {
                    let mark = self.begin_trail();
                    if self.check_subtype(&sm.lhs_ty, &arg, &sm.lhs_span).is_ok() {
                        self.commit_trail(mark);
                    } else {
                        self.rollback_trail(mark);
                        let widened = self.widen_set_types_deep_opt(&sm.lhs_ty);
                        self.check_subtype(
                            widened.as_ref().unwrap_or(&sm.lhs_ty),
                            &arg,
                            &sm.lhs_span,
                        )?;
                    }
                } else {
                    self.unify(&sm.lhs_ty, &arg, &sm.lhs_span)?;
                }
                self.unify(&ret, &Ty::Bool, &sm.rhs_span)?;
                self.check_effect_subtype(&effect, &sm.eff, &sm.rhs_span)?;
                Ok(true)
            }
            Ty::Set(elem) => {
                self.clear_smartmatch_site(sm.span.key());
                let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                self.unify(&w_lt, &elem, &sm.lhs_span)?;
                Ok(true)
            }
            Ty::Map(k, _) => {
                self.clear_smartmatch_site(sm.span.key());
                let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                self.unify(&w_lt, &k, &sm.lhs_span)?;
                Ok(true)
            }
            other => {
                if self.try_resolve_smartmatch_accepts_into_wanted(
                    sm,
                    wanted_out.as_deref_mut(),
                )? {
                    return Ok(true);
                }
                if allow_defer_compound
                    && (self.ty_has_unbound_var(&other) || self.ty_has_unbound_var(&sm.lhs_ty))
                {
                    let pat = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.rhs_ty));
                    let val = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.lhs_ty));
                    if self.has_potential_impl_for(
                        "Accepts",
                        &Ty::Tuple(vec![pat, val]),
                        0,
                        EqSigFilter::Any,
                    ) {
                        return Ok(false);
                    }
                }
                self.clear_smartmatch_site(sm.span.key());
                let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                if !self.is_top_ty(&w_lt) && !self.is_top_ty(&w_rt) {
                    if let Err(err) = self.unify(&w_lt, &w_rt, &sm.span) {
                        let pat_res = self.resolve_ty(&w_rt);
                        let val_res = self.resolve_ty(&w_lt);
                        let accepted_vals = self.accepted_val_tys_for_pattern(&pat_res);
                        if !accepted_vals.is_empty() {
                            let expected_str = accepted_vals
                                .iter()
                                .map(|t| format!("`{}`", t))
                                .collect::<Vec<_>>()
                                .join(" or ");
                            return Err(Syntax::error(
                                &format!(
                                    "Type mismatch in `~~`: `{}` accepts {}, not `{}`",
                                    pat_res, expected_str, val_res
                                ),
                                &sm.span,
                            )
                            .with_hint(format!(
                                "pass a value of type {} on the left of `~~`, or define `impl Accepts for [{}, {}]`",
                                expected_str, pat_res, val_res
                            )));
                        }
                        return Err(err);
                    }
                }
                self.check_eq_binop_into_wanted(
                    &sm.lhs_ty,
                    &sm.rhs_ty,
                    &sm.span,
                    false,
                    Some(sm.id),
                    wanted_out,
                )?;
                Ok(true)
            }
        }
    }

    /// Collects human-readable value types accepted by in-scope `impl Accepts`
    /// declarations whose pattern slot unifies with `pat_res` (side-effect-free
    /// via trail rollback), used to turn opaque `~~` fallbacks into actionable
    /// diagnostics (`Int-Range` accepts `Int`, not `String`).
    fn accepted_val_tys_for_pattern(&mut self, pat_res: &Ty) -> Vec<String> {
        let mut out = Vec::new();
        let dummy_span = Span::point(&crate::common::Source::source(""), 0);
        let bucket_len = self
            .traits
            .impl_by_trait
            .get("Accepts")
            .map_or(0, Vec::len);
        for pos in 0..bucket_len {
            let idx = self.traits.impl_by_trait.get("Accepts").unwrap()[pos];
            let (tmpl, pcount, ecount) = {
                let imp = &self.traits.impl_defs[idx];
                (
                    imp.target_template.clone(),
                    imp.param_count,
                    imp.effect_param_count,
                )
            };
            let mark = self.begin_trail();
            let inst = self.instantiate_impl_template(&tmpl, pcount, ecount);
            let matched_val = if let Ty::Tuple(elems) = inst {
                if elems.len() == 2 && self.unify(&elems[0], pat_res, &dummy_span).is_ok() {
                    Some(self.resolve_ty(&elems[1]).to_string())
                } else {
                    None
                }
            } else {
                None
            };
            self.rollback_trail(mark);
            if let Some(v) = matched_val {
                if !out.contains(&v) {
                    out.push(v);
                }
            }
        }
        out
    }

    /// Runs a fixed-point pass solving any deferred `~~` smartmatches whose
    /// RHS has now become concrete (or matches a local `GivenDict`), returning
    /// any entries that remain unresolved `Ty::Var`s.
    pub(super) fn drain_resolved_smartmatches(
        &mut self,
        pending: Vec<DeferredSmartMatch>,
        wanted: &mut Vec<WantedConstraint>,
        allow_defer_compound: bool,
    ) -> Result<Vec<DeferredSmartMatch>, Syntax> {
        self.drain_resolved_smartmatches_progress(pending, wanted, allow_defer_compound)
            .map(|(rem, _)| rem)
    }

    /// Like [`Self::drain_resolved_smartmatches`], also returning whether any
    /// smartmatch or wanted-constraint improvement made progress.
    pub(super) fn drain_resolved_smartmatches_progress(
        &mut self,
        mut pending: Vec<DeferredSmartMatch>,
        wanted: &mut Vec<WantedConstraint>,
        allow_defer_compound: bool,
    ) -> Result<(Vec<DeferredSmartMatch>, bool), Syntax> {
        if pending.is_empty() {
            return Ok((pending, false));
        }
        let has_accepts_given = self
            .traits
            .given_dicts
            .iter()
            .any(|g| g.trait_name == "Accepts");
        let mut made_progress = false;
        loop {
            if self.improve_wanted_slice_progress(wanted)? {
                made_progress = true;
            }
            let mut any_changed = false;
            let mut next_pending = Vec::with_capacity(pending.len());
            let mut resolved_accepts_givens: Option<Vec<(Ty, Ty)>> = None;
            for sm in pending {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
                if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while resolving smartmatches",
                        &sm.span,
                    ));
                }
                let pruned_rhs = self.prune_ty_ref(&sm.rhs_ty);
                let is_builtin_non_trait_rhs = matches!(
                    pruned_rhs,
                    Ty::Regex | Ty::Function { .. } | Ty::Set(_) | Ty::Map(_, _)
                );
                if !is_builtin_non_trait_rhs
                    && self.is_smartmatch_blocked_by_active_decl_scopes(sm.id)
                {
                    next_pending.push(sm);
                    continue;
                }
                let is_var_rhs = matches!(pruned_rhs, Ty::Var(_));
                if !is_var_rhs {
                    if self.resolve_concrete_smartmatch_into_wanted(
                        &sm,
                        Some(wanted),
                        allow_defer_compound,
                    )? {
                        any_changed = true;
                    } else {
                        next_pending.push(sm);
                    }
                } else if !has_accepts_given {
                    next_pending.push(sm);
                } else {
                    // Pre-resolve `"Accepts"` given dictionaries once per fixed-point
                    // pass under `unify_steps` metering instead of `O(S * G)` times.
                    if resolved_accepts_givens.is_none() {
                        self.limits.unify_steps = self
                            .limits
                            .unify_steps
                            .saturating_add(self.traits.given_dicts.len());
                        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Type inference exceeded unification complexity limit while resolving smartmatches",
                                &sm.span,
                            ));
                        }
                        let mut pairs = Vec::new();
                        for g in &self.traits.given_dicts {
                            if g.trait_name == "Accepts" {
                                let rem = super::MAX_UNIFY_STEPS
                                    .saturating_sub(self.limits.unify_steps)
                                    .min(super::MAX_RESOLVE_NODES);
                                let mut b = rem;
                                let resolved = self.resolve_ty_bounded(&g.target_ty, &mut b);
                                let spent = rem.saturating_sub(b).max(1);
                                self.limits.unify_steps =
                                    self.limits.unify_steps.saturating_add(spent);
                                if b == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                                    return Err(Syntax::error(
                                        "Type inference exceeded unification complexity limit while resolving smartmatches",
                                        &sm.span,
                                    ));
                                }
                                if let Ty::Tuple(mut elems) = resolved {
                                    if elems.len() == 2 {
                                        let v = elems.pop().unwrap();
                                        let p = elems.pop().unwrap();
                                        pairs.push((p, v));
                                    }
                                }
                            }
                        }
                        resolved_accepts_givens = Some(pairs);
                    }
                    let pairs = resolved_accepts_givens.as_ref().unwrap();
                    if pairs.is_empty() {
                        next_pending.push(sm);
                        continue;
                    }
                    let rem_r = super::MAX_UNIFY_STEPS
                        .saturating_sub(self.limits.unify_steps)
                        .min(super::MAX_RESOLVE_NODES);
                    let mut br = rem_r;
                    let res_rhs = self.resolve_ty_bounded(&sm.rhs_ty, &mut br);
                    let spent_r = rem_r.saturating_sub(br).max(1);
                    self.limits.unify_steps = self.limits.unify_steps.saturating_add(spent_r);
                    if br == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while resolving smartmatches",
                            &sm.span,
                        ));
                    }
                    let rem_l = super::MAX_UNIFY_STEPS
                        .saturating_sub(self.limits.unify_steps)
                        .min(super::MAX_RESOLVE_NODES);
                    let mut bl = rem_l;
                    let res_lhs = self.resolve_ty_bounded(&sm.lhs_ty, &mut bl);
                    let spent_l = rem_l.saturating_sub(bl).max(1);
                    self.limits.unify_steps = self
                        .limits
                        .unify_steps
                        .saturating_add(spent_l)
                        .saturating_add(pairs.len());
                    if bl == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while resolving smartmatches",
                            &sm.span,
                        ));
                    }
                    let pat = self.widen_singleton_or_refinement(&res_rhs);
                    let val = self.widen_singleton_or_refinement(&res_lhs);
                    let has_given = pairs.iter().any(|(p, v)| *p == pat && *v == val);
                    if has_given {
                        let has_eff = self
                            .accepts_trait_arity_and_eff()
                            .map(|(_, e)| e)
                            .unwrap_or(true);
                        let wanted_eff = has_eff.then(|| sm.eff.clone());
                        let cid = self.push_wanted_constraint_to(
                            "Accepts".to_string(),
                            Ty::Tuple(vec![pat, val]),
                            wanted_eff,
                            sm.span.clone(),
                            Some("accepts".to_string()),
                            Some(sm.id),
                            Some(wanted),
                            EqSigFilter::Any,
                        );
                        self.record_smartmatch_site(sm.span.key(), DictExpr::Deferred(cid));
                        any_changed = true;
                    } else {
                        next_pending.push(sm);
                    }
                }
            }
            pending = next_pending;
            if any_changed {
                made_progress = true;
            }
            if !any_changed || pending.is_empty() {
                break;
            }
        }
        Ok((pending, made_progress))
    }

    /// Finalizes all deferred `~~` smartmatches and tuple-index projections at
    /// program top-level: resolves concrete tuple indices and RHSs, defaults
    /// unconstrained `Fractional` variables to `Rat`, re-runs fixed-point
    /// resolution, falls back to value-equality unification for any
    /// still-unconstrained `~~` RHS, and rejects any remaining unresolved
    /// tuple-index constraint.
    pub(super) fn finalize_top_level_deferred(
        &mut self,
        pending_sm: Vec<DeferredSmartMatch>,
        pending_ti: Vec<DeferredTupleIndex>,
        wanted: &mut Vec<WantedConstraint>,
    ) -> Result<(), Syntax> {
        let (pending_ti, pending_sm) =
            self.drain_deferred_ti_and_sm_fixed_point(pending_ti, pending_sm, wanted, false)?;
        self.default_fractional_vars_above(0);
        let (pending_ti, remaining_sm) =
            self.drain_deferred_ti_and_sm_fixed_point(pending_ti, pending_sm, wanted, false)?;
        for sm in remaining_sm {
            self.clear_smartmatch_site(sm.span.key());
            self.check_eq_binop_into_wanted(
                &sm.lhs_ty,
                &sm.rhs_ty,
                &sm.span,
                false,
                Some(sm.id),
                Some(wanted),
            )?;
        }
        let (pending_ti, _) =
            self.drain_deferred_ti_and_sm_fixed_point(pending_ti, Vec::new(), wanted, false)?;
        self.finalize_unresolved_tuple_indices(&pending_ti)?;
        Ok(())
    }

    /// Instantiates a polymorphic [`Scheme`] at a concrete expression site,
    /// recording wanted trait constraints and populating `TraitPlan`.
    pub(super) fn instantiate_at_site(
        &mut self,
        sym: UniqueSymbol,
        scheme: &Scheme,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let (inst_ty, ty_subst, row_subst) = self.instantiate_core(scheme, span)?;

        if !scheme.trait_bounds.is_empty() {
            let site_key = (span.key(), sym);
            if let Some((trait_name, method_name)) = self.traits.trait_method_syms.get(&sym).cloned() {
                let bound = &scheme.trait_bounds[0];
                let inst_bound_ty = instantiate_bound_target(bound, &ty_subst);
                let inst_eff = self.instantiated_bound_effect(bound, &row_subst, span)?;
                let cid = self.push_wanted_constraint(
                    trait_name,
                    inst_bound_ty,
                    inst_eff,
                    span.clone(),
                    Some(method_name.clone()),
                    Some(inst_ty.clone()),
                    bound.eq_sig_filter,
                );
                self.traits.trait_plan
                    .method_sites
                    .insert(site_key, (method_name, DictExpr::Deferred(cid)));
            } else {
                let mut args = Vec::with_capacity(scheme.trait_bounds.len());
                for bound in &scheme.trait_bounds {
                    let inst_bound_ty = instantiate_bound_target(bound, &ty_subst);
                    let inst_eff = self.instantiated_bound_effect(bound, &row_subst, span)?;
                    let cid = self.push_wanted_constraint(
                        bound.trait_name.clone(),
                        inst_bound_ty,
                        inst_eff,
                        span.clone(),
                        None,
                        Some(inst_ty.clone()),
                        bound.eq_sig_filter,
                    );
                    args.push(DictExpr::Deferred(cid));
                }
                self.traits.trait_plan.call_sites.insert(site_key, args);
            }
        }

        Ok(inst_ty)
    }

    pub(super) fn instantiated_bound_effect(
        &mut self,
        bound: &TraitBound,
        row_subst: &HashMap<RowVarId, RowVarId>,
        span: &Span,
    ) -> Result<Option<EffectRow>, Syntax> {
        if let Some(ev) = bound.eff_var {
            let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            if rem == 0 {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (instantiated trait effect row too large)",
                    span,
                ));
            }
            let start_budget = super::MAX_RESOLVE_NODES.min(rem);
            let mut budget = start_budget;
            let row_res =
                self.apply_subst_effect_row(&EffectRow::Var(ev), row_subst, &mut budget);
            let spent = start_budget.saturating_sub(budget).max(1);
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(spent);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (instantiated trait effect row too large)",
                    span,
                ));
            }
            let row = row_res.map_err(|()| {
                Syntax::error(
                    "Type inference exceeded complexity limit (instantiated trait effect row too large)",
                    span,
                )
            })?;
            Ok(Some(row))
        } else if bound.trait_name == "Eq"
            && bound.eq_sig_filter == EqSigFilter::CanonicalOnly
        {
            Ok(None)
        } else if self
            .lookup_trait_def_any(&bound.trait_name)
            .is_some_and(|td| td.has_effect_param)
            || (bound.trait_name == "Accepts"
                && self
                    .accepts_trait_arity_and_eff()
                    .is_some_and(|(_, has_eff)| has_eff))
        {
            Ok(Some(EffectRow::Empty))
        } else {
            Ok(None)
        }
    }

    /// Resolves a potentially constrained surface type annotation
    /// (`Describe a => a -> String`, `r has { val :: a } => r -> r`,
    /// or `Render a can e => [a] -> [String] can e`), returning the resolved
    /// `Ty`, any explicit [`TraitBound`]s in order (each carrying its
    /// [`EqSigFilter`]), and any `TyVarId`s explicitly named on the LHS of
    /// `r has { ... }` constraints.
    ///
    /// Iteratively peels nested `TypeExpr::Constrained` layers in O(1) native
    /// stack frames while enforcing the cumulative `MAX_CONSTRAINTS_PER_DECL`
    /// cap across all layers.
    #[allow(clippy::type_complexity)]
    pub(super) fn resolve_maybe_constrained_type(
        &mut self,
        te: &Spanned<TypeExpr>,
    ) -> Result<(Ty, Vec<TraitBound>, Vec<TyVarId>), Syntax> {
        let mut bounds = Vec::new();
        let mut explicit_has_vars = Vec::new();
        let mut cur = te;
        while let TypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } = &cur.item
        {
            let total_constraints = bounds.len().saturating_add(constraints.len());
            if total_constraints > super::MAX_CONSTRAINTS_PER_DECL {
                return Err(Syntax::error(
                    &format!(
                        "Too many trait constraints in type signature ({}, maximum is {})",
                        total_constraints,
                        super::MAX_CONSTRAINTS_PER_DECL
                    ),
                    &cur.span,
                ));
            }
            bounds.reserve(constraints.len());
            for c in constraints {
                let Some((
                    t_param_count,
                    t_has_effect_param,
                    t_canonical_name,
                    t_unpersisted,
                    t_has_canonical_eq_sig,
                )) = self.traits.trait_defs.get(&c.trait_name).map(|td| {
                    (
                        td.param_count,
                        td.has_effect_param,
                        td.name.clone(),
                        td.is_unpersisted_session_trait(),
                        td.name == "Eq" && Self::is_canonical_eq_trait_def(td),
                    )
                }) else {
                    return Err(Syntax::error(
                        &format!("Unknown trait `{}` in type constraint", c.trait_name),
                        &c.span,
                    ));
                };
                if t_unpersisted && !self.scopes.session_dep_capture_stack.is_empty() {
                    self.mark_session_dep_capture_overflow();
                }
                if c.type_vars.len() != t_param_count {
                    return Err(Syntax::error(
                        &format!(
                            "Trait `{}` takes {} type parameter(s), found {}",
                            c.trait_name,
                            t_param_count,
                            c.type_vars.len()
                        ),
                        &c.span,
                    ));
                }
                let mut v_ids = Vec::with_capacity(c.type_vars.len());
                for &tv in &c.type_vars {
                    let var_ty = self.resolve_type_expr(&Spanned::new(
                        TypeExpr::Var(tv),
                        c.span.clone(),
                    ))?;
                    let Ty::Var(v_id) = self.prune_ty(&var_ty) else {
                        return Err(Syntax::error(
                            "Trait constraint argument must be a type variable",
                            &c.span,
                        ));
                    };
                    v_ids.push(v_id);
                }
                let eff_var = match (t_has_effect_param, &c.effect) {
                    (false, Some(_)) => {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` in type constraint is not effect-parameterized",
                                c.trait_name
                            ),
                            &c.span,
                        ));
                    }
                    (false, None) | (true, None) => None,
                    (true, Some(eff_row)) => match eff_row.tail {
                        TypeEffectTail::OpenVar(ev_sym) if eff_row.tags.is_empty() => {
                            let rv = if let Some(existing) = self
                                .scopes
                                .ann_eff_scopes
                                .last()
                                .and_then(|s| s.get(&ev_sym).copied())
                            {
                                existing
                            } else {
                                let fresh = self.fresh_effect_row_var();
                                self.insert_ann_eff(ev_sym, fresh);
                                fresh
                            };
                            Some(rv)
                        }
                        TypeEffectTail::Closed if eff_row.tags.is_empty() => None,
                        _ => {
                            return Err(Syntax::error(
                                &format!(
                                    "Effect-parameterized constraint `{}` in a signature must bind an effect variable (e.g. `{} a can e`)",
                                    c.trait_name, c.trait_name
                                ),
                                &c.span,
                            ));
                        }
                    },
                };
                let eq_sig_filter = if t_canonical_name == "Eq" {
                    if t_has_canonical_eq_sig {
                        EqSigFilter::CanonicalOnly
                    } else {
                        EqSigFilter::NonCanonicalOnly
                    }
                } else {
                    EqSigFilter::Any
                };
                bounds.push(TraitBound {
                    trait_name: t_canonical_name,
                    ty_vars: v_ids,
                    eff_var,
                    eq_sig_filter,
                });
            }
            for hf in has_fields {
                let var_ty = self.resolve_type_expr(&Spanned::new(
                    TypeExpr::Var(hf.var),
                    hf.span.clone(),
                ))?;
                let Ty::Var(v_id) = self.prune_ty(&var_ty) else {
                    return Err(Syntax::error(
                        "Record field constraint target must be a type variable",
                        &hf.span,
                    ));
                };
                let mut fields = BTreeMap::new();
                for (fname, fte) in &hf.fields {
                    let fty = self.resolve_type_expr(fte)?;
                    fields.insert(fname.clone(), fty);
                }
                self.attach_record_constraint(
                    &Ty::Var(v_id),
                    RecordConstraint::from_fields(fields),
                    &hf.span,
                )?;
                if !explicit_has_vars.contains(&v_id) {
                    explicit_has_vars.push(v_id);
                }
            }
            cur = ty;
        }
        let inner_ty = self.resolve_type_expr(cur)?;
        Ok((inner_ty, bounds, explicit_has_vars))
    }

    pub(super) fn ty_mentions_var(&self, ty: &Ty, target: TyVarId) -> bool {
        self.ty_dag_any(ty, super::walk::TyDagWalkOpts::default_depth(), true, |ev| {
            matches!(ev, super::walk::TyDagEvent::UnboundTyVar(id, _) if id == target)
        })
    }

    fn ty_mentions_any_gen_var(
        &mut self,
        ty: &Ty,
        gen_set: &HashSet<TyVarId>,
        gen_row_set: &HashSet<RowVarId>,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if gen_set.is_empty() && gen_row_set.is_empty() {
            return Ok(false);
        }
        let mut visited = super::walk::TyDagVisited::default();
        let mut steps = self.limits.unify_steps;
        let opts = super::walk::TyDagWalkOpts::step_bounded(super::MAX_UNIFY_STEPS)
            .with_bound_stack_by_steps(true)
            .with_effect_rows(!gen_row_set.is_empty());
        let outcome = super::walk::visit_ty_dag_raw(
            &self.arena,
            vec![super::walk::TyDagWork::Ty(ty)],
            opts,
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            || core::ops::ControlFlow::Break(Err(())),
            |ev| match ev {
                super::walk::TyDagEvent::UnboundTyVar(id, _) if gen_set.contains(&id) => {
                    core::ops::ControlFlow::Break(Ok(true))
                }
                super::walk::TyDagEvent::FieldRowTail(
                    rv,
                    Some(super::RowVarState::UnboundField { .. }) | None,
                )
                | super::walk::TyDagEvent::EffectRowTail(
                    rv,
                    Some(super::RowVarState::UnboundEffect { .. }) | None,
                ) if gen_row_set.contains(&rv) => core::ops::ControlFlow::Break(Ok(true)),
                _ => core::ops::ControlFlow::Continue(()),
            },
        );
        self.limits.unify_steps = steps;
        match outcome {
            Some(Ok(found)) => Ok(found),
            Some(Err(())) => Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking generalized constraint variables",
                span,
            )),
            None => Ok(false),
        }
    }

    pub(super) fn ty_has_unbound_var(&self, ty: &Ty) -> bool {
        let opts = super::walk::TyDagWalkOpts::default_depth().with_record_constraints(false);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(ev, super::walk::TyDagEvent::UnboundTyVar(_, _))
        })
    }

    fn ty_has_unbound_var_or_effect_row(&self, ty: &Ty) -> bool {
        let opts = super::walk::TyDagWalkOpts::default_depth()
            .with_record_constraints(false)
            .with_effect_rows(true);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(
                ev,
                super::walk::TyDagEvent::UnboundTyVar(_, _)
                    | super::walk::TyDagEvent::EffectRowTail(
                        _,
                        Some(super::RowVarState::UnboundEffect { .. })
                    )
            )
        })
    }

    /// Normalizes a resolved template type while preserving placeholder
    /// `TyVarId(0..param_count)` and `RowVarId(0..eff_param_count)` slots.
    fn normalize_template_ty(
        &self,
        ty: &Ty,
        param_count: usize,
        eff_rv_to_idx: &HashMap<RowVarId, usize>,
    ) -> Ty {
        self.normalize_template_ty_inner(ty, param_count, eff_rv_to_idx, 0)
    }

    fn normalize_template_ty_inner(
        &self,
        ty: &Ty,
        param_count: usize,
        eff_rv_to_idx: &HashMap<RowVarId, usize>,
        depth: usize,
    ) -> Ty {
        if depth > super::MAX_TY_WALK_DEPTH {
            return ty.clone();
        }
        match ty {
            Ty::Var(id) if id.0 < param_count => Ty::Var(*id),
            Ty::Var(_) => self.resolve_ty(ty),
            Ty::Tuple(xs) => Ty::Tuple(
                xs.iter()
                    .map(|x| {
                        self.normalize_template_ty_inner(x, param_count, eff_rv_to_idx, depth + 1)
                    })
                    .collect(),
            ),
            Ty::List(e) => Ty::List(Box::new(self.normalize_template_ty_inner(
                e,
                param_count,
                eff_rv_to_idx,
                depth + 1,
            ))),
            Ty::Set(e) => Ty::Set(Box::new(self.normalize_template_ty_inner(
                e,
                param_count,
                eff_rv_to_idx,
                depth + 1,
            ))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.normalize_template_ty_inner(
                    k,
                    param_count,
                    eff_rv_to_idx,
                    depth + 1,
                )),
                Box::new(self.normalize_template_ty_inner(
                    v,
                    param_count,
                    eff_rv_to_idx,
                    depth + 1,
                )),
            ),
            Ty::Named(n, args) => Ty::Named(
                n.clone(),
                args.iter()
                    .map(|a| {
                        self.normalize_template_ty_inner(a, param_count, eff_rv_to_idx, depth + 1)
                    })
                    .collect(),
            ),
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(row);
                let norm: BTreeMap<String, Ty> = fields
                    .into_iter()
                    .map(|(k, v)| {
                        (
                            k,
                            self.normalize_template_ty_inner(
                                &v,
                                param_count,
                                eff_rv_to_idx,
                                depth + 1,
                            ),
                        )
                    })
                    .collect();
                Ty::Record(FieldRow::from_fields(norm, tail))
            }
            Ty::Function { arg, ret, effect } => {
                let (tags, tail) = self.flatten_effect_row(effect);
                let norm_tail = tail.map(|rv| {
                    eff_rv_to_idx
                        .get(&rv)
                        .map(|&idx| RowVarId(idx))
                        .unwrap_or(rv)
                });
                Ty::Function {
                    arg: Box::new(self.normalize_template_ty_inner(
                        arg,
                        param_count,
                        eff_rv_to_idx,
                        depth + 1,
                    )),
                    ret: Box::new(self.normalize_template_ty_inner(
                        ret,
                        param_count,
                        eff_rv_to_idx,
                        depth + 1,
                    )),
                    effect: EffectRow::from_tags(tags, norm_tail),
                }
            }
            other => other.clone(),
        }
    }

    fn format_impl_target_for_trait(&self, trait_name: &str, ty: &Ty) -> String {
        let is_multi = self
            .traits
            .lookup_any(trait_name)
            .is_some_and(|td| td.param_count > 1);
        if is_multi {
            if let Ty::Tuple(elems) = ty {
                let parts: Vec<String> = elems.iter().map(|e| format!("{}", e)).collect();
                return format!("[{}]", parts.join(", "));
            }
        }
        format!("{}", ty)
    }
}

pub(super) fn instantiate_bound_target(bound: &TraitBound, ty_subst: &HashMap<TyVarId, Ty>) -> Ty {
    if bound.ty_vars.len() == 1 {
        let tv = bound.ty_vars[0];
        ty_subst.get(&tv).cloned().unwrap_or(Ty::Var(tv))
    } else {
        Ty::Tuple(
            bound
                .ty_vars
                .iter()
                .map(|&tv| ty_subst.get(&tv).cloned().unwrap_or(Ty::Var(tv)))
                .collect(),
        )
    }
}

fn combine_impl_effect_row(
    eff_tags: Vec<EffectTag>,
    tail_row: Option<&EffectRow>,
    unifier: &Unifier,
) -> EffectRow {
    let mut tags: BTreeSet<EffectTag> = eff_tags.into_iter().collect();
    let tail = if let Some(row) = tail_row {
        let (row_tags, row_tail) = unifier.flatten_effect_row(row);
        tags.extend(row_tags);
        row_tail
    } else {
        None
    };
    EffectRow::from_tags(tags, tail)
}

/// Collects every free lowercase type variable appearing inside a `TypeExpr` in
/// deterministic first-seen order.
fn collect_type_expr_vars(te: &TypeExpr, out: &mut Vec<SharedSymbol>) {
    match te {
        TypeExpr::Var(sym) => {
            if !out.contains(sym) {
                out.push(*sym);
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
            for x in xs {
                collect_type_expr_vars(&x.item, out);
            }
        }
        TypeExpr::Neg(inner) => collect_type_expr_vars(&inner.item, out),
        TypeExpr::List(inner) => collect_type_expr_vars(&inner.item, out),
        TypeExpr::Record { fields, .. } => {
            for (_, f) in fields {
                collect_type_expr_vars(&f.item, out);
            }
        }
        TypeExpr::Function { arg, ret, .. } => {
            collect_type_expr_vars(&arg.item, out);
            collect_type_expr_vars(&ret.item, out);
        }
        TypeExpr::Named(_, args) => {
            for a in args {
                collect_type_expr_vars(&a.item, out);
            }
        }
        TypeExpr::Constrained { has_fields, ty, .. } => {
            for hf in has_fields {
                if !out.contains(&hf.var) {
                    out.push(hf.var);
                }
                for (_, f) in &hf.fields {
                    collect_type_expr_vars(&f.item, out);
                }
            }
            collect_type_expr_vars(&ty.item, out);
        }
        TypeExpr::Unit
        | TypeExpr::Int
        | TypeExpr::Float
        | TypeExpr::Bool
        | TypeExpr::String
        | TypeExpr::Never
        | TypeExpr::LitBool(_)
        | TypeExpr::LitInt(_)
        | TypeExpr::LitString(_)
        | TypeExpr::LitKeyword(_)
        | TypeExpr::Wildcard
        | TypeExpr::InferIntersection => {}
    }
}

/// Collects every free lowercase effect row variable (`TypeEffectTail::OpenVar`)
/// appearing anywhere inside a `TypeExpr` in deterministic first-seen order.
fn collect_type_expr_eff_vars(te: &TypeExpr, out: &mut Vec<SharedSymbol>) {
    match te {
        TypeExpr::Function { arg, ret, effects } => {
            collect_type_expr_eff_vars(&arg.item, out);
            collect_type_expr_eff_vars(&ret.item, out);
            if let Some(eff_row) = effects {
                if let TypeEffectTail::OpenVar(sym) = eff_row.tail {
                    if !out.contains(&sym) {
                        out.push(sym);
                    }
                }
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
            for x in xs {
                collect_type_expr_eff_vars(&x.item, out);
            }
        }
        TypeExpr::Neg(inner) | TypeExpr::List(inner) => {
            collect_type_expr_eff_vars(&inner.item, out);
        }
        TypeExpr::Record { fields, .. } => {
            for (_, f) in fields {
                collect_type_expr_eff_vars(&f.item, out);
            }
        }
        TypeExpr::Named(_, args) => {
            for a in args {
                collect_type_expr_eff_vars(&a.item, out);
            }
        }
        TypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } => {
            for c in constraints {
                if let Some(ref eff_row) = c.effect {
                    if let TypeEffectTail::OpenVar(sym) = eff_row.tail {
                        if !out.contains(&sym) {
                            out.push(sym);
                        }
                    }
                }
            }
            for hf in has_fields {
                for (_, f) in &hf.fields {
                    collect_type_expr_eff_vars(&f.item, out);
                }
            }
            collect_type_expr_eff_vars(&ty.item, out);
        }
        TypeExpr::Unit
        | TypeExpr::Int
        | TypeExpr::Float
        | TypeExpr::Bool
        | TypeExpr::String
        | TypeExpr::Never
        | TypeExpr::LitBool(_)
        | TypeExpr::LitInt(_)
        | TypeExpr::LitString(_)
        | TypeExpr::LitKeyword(_)
        | TypeExpr::Wildcard
        | TypeExpr::Var(_)
        | TypeExpr::InferIntersection => {}
    }
}

/// Pure, side-effect-free pattern match of a concrete/Skolem `target` type
/// against an `ImplDef`'s `template` (`TyVarId(0..param_count)` and
/// `RowVarId(0..eff_param_count)`).
impl Unifier {
    fn tys_match_nominal(&self, a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Ty::Named(n1, a1), Ty::Named(n2, a2)) => {
                self.named_types_match(n1, n2)
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.tys_match_nominal(x, y))
            }
            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) | (Ty::Neg(x), Ty::Neg(y)) => {
                self.tys_match_nominal(x, y)
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.tys_match_nominal(k1, k2) && self.tys_match_nominal(v1, v2)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys))
            | (Ty::Union(xs), Ty::Union(ys))
            | (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| self.tys_match_nominal(x, y))
            }
            (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                let (f1, t1) = r1.flatten();
                let (f2, t2) = r2.flatten();
                t1 == t2
                    && f1.len() == f2.len()
                    && f1
                        .iter()
                        .all(|(k, v1)| f2.get(k).is_some_and(|v2| self.tys_match_nominal(v1, v2)))
            }
            (
                Ty::Function {
                    arg: a1,
                    ret: r1,
                    effect: e1,
                },
                Ty::Function {
                    arg: a2,
                    ret: r2,
                    effect: e2,
                },
            ) => e1 == e2 && self.tys_match_nominal(a1, a2) && self.tys_match_nominal(r1, r2),
            (
                Ty::EffectHandle {
                    tag: t1,
                    arg: a1,
                    ret: r1,
                },
                Ty::EffectHandle {
                    tag: t2,
                    arg: a2,
                    ret: r2,
                },
            ) => t1 == t2 && self.tys_match_nominal(a1, a2) && self.tys_match_nominal(r1, r2),
            _ => a == b,
        }
    }

    /// Matches a concrete (resolved) target type against a polymorphic `impl`
    /// template whose bound parameters use `Ty::Var(TyVarId(0..param_count))` (and
    /// whose bound effect-row parameters use `EffectRow::Var(RowVarId(0..eff_param_count))`).
    pub(super) fn resolve_portable_ty_pure(
        &self,
        pte: &PortableTypeExpr,
        param_tys: &[Ty],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Option<Ty> {
        if depth > 24 || !ctx.tick() {
            return None;
        }
        match pte {
            PortableTypeExpr::Unit => Some(Ty::Unit),
            PortableTypeExpr::Int => Some(Ty::Int),
            PortableTypeExpr::Float => Some(Ty::Float),
            PortableTypeExpr::Bool => Some(Ty::Bool),
            PortableTypeExpr::String => Some(Ty::String),
            PortableTypeExpr::Never => Some(Ty::Never),
            PortableTypeExpr::LitBool(b) => Some(Ty::singleton_bool(*b)),
            PortableTypeExpr::LitInt(n) => Some(Ty::singleton_int(*n)),
            PortableTypeExpr::LitString(s) => Some(Ty::singleton_str(s.as_str())),
            PortableTypeExpr::LitKeyword(k) => Some(Ty::singleton_keyword(k.as_str())),
            PortableTypeExpr::Neg(inner) => {
                let res = Ty::neg(self.resolve_portable_ty_pure(inner, param_tys, depth + 1, ctx)?);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Var(idx) => {
                let ty = param_tys.get(*idx as usize)?;
                if !Self::charge_ty_rep_nodes(ty, ctx) {
                    return None;
                }
                Some(ty.clone())
            }
            PortableTypeExpr::Wildcard => None,
            PortableTypeExpr::Tuple(xs) => {
                if xs.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.resolve_portable_ty_pure(x, param_tys, depth + 1, ctx)?);
                }
                Some(Ty::Tuple(out))
            }
            PortableTypeExpr::List(inner) => Some(Ty::List(Box::new(
                self.resolve_portable_ty_pure(inner, param_tys, depth + 1, ctx)?,
            ))),
            PortableTypeExpr::Record { fields, open } => {
                if *open {
                    return None;
                }
                if fields.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut map = BTreeMap::new();
                for (k, v) in fields {
                    map.insert(
                        k.clone(),
                        self.resolve_portable_ty_pure(v, param_tys, depth + 1, ctx)?,
                    );
                }
                Some(Ty::Record(FieldRow::from_fields(map, None)))
            }
            PortableTypeExpr::Named(name, args)
                if crate::common::builtin_type_arity(name).is_some() =>
            {
                if args.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_portable_ty_pure(a, param_tys, depth + 1, ctx)?);
                }
                crate::common::builtin_type_from_name(name, resolved)
            }
            PortableTypeExpr::Named(name, args) => {
                let def = self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))?;
                if args.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_portable_ty_pure(a, param_tys, depth + 1, ctx)?);
                }
                match def {
                    super::TypeDef::Adt(adt) if adt.param_count == resolved.len() => {
                        Some(Ty::Named(adt.qualified_name.clone(), resolved))
                    }
                    super::TypeDef::Record(rec) if rec.param_count == resolved.len() => {
                        Some(Ty::Named(rec.qualified_name.clone(), resolved))
                    }
                    super::TypeDef::Alias {
                        qualified_name,
                        param_count,
                        target,
                        ..
                    }
                    | super::TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base: target,
                        ..
                    } if *param_count == resolved.len() => {
                        if ctx.visited.contains(qualified_name) {
                            return None;
                        }
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.resolve_portable_ty_pure(target, &resolved, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    _ => None,
                }
            }
            PortableTypeExpr::Union(ms) => {
                if ms.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.resolve_portable_ty_pure(m, param_tys, depth + 1, ctx)?);
                }
                let res = Ty::union(out);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Intersection(ms) => {
                if ms.len() > ctx.budget {
                    ctx.budget = 0;
                    return None;
                }
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.resolve_portable_ty_pure(m, param_tys, depth + 1, ctx)?);
                }
                let res = Ty::intersection(out);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.resolve_portable_ty_pure(ty, param_tys, depth + 1, ctx)
            }
            PortableTypeExpr::Function { .. } => None,
        }
    }

    /// Checks whether two `impl` target templates overlap (for coherence),
    /// including open structural record templates `{ field :: T, .. }` vs
    /// matching unsealed nominal `record`s.
    pub(super) fn impl_targets_overlap(
        &self,
        a: &Ty,
        a_params: usize,
        b: &Ty,
        b_params: usize,
    ) -> bool {
        impl_targets_overlap_with(self, a, a_params, b, b_params)
    }

    pub(super) fn match_impl_target(
        &self,
        template: &Ty,
        param_count: usize,
        eff_param_count: usize,
        target: &Ty,
    ) -> Option<(Vec<Ty>, Vec<Option<EffectRow>>)> {
        self.match_impl_target_inner(template, param_count, eff_param_count, target, None)
    }

    fn match_impl_target_inner(
        &self,
        template: &Ty,
        param_count: usize,
        eff_param_count: usize,
        target: &Ty,
        mut canon_deps: Option<&mut Vec<(String, bool)>>,
    ) -> Option<(Vec<Ty>, Vec<Option<EffectRow>>)> {
        let mut head_budget: usize = 64;
        if !match_heads_compatible(self, template, param_count, target, 0, &mut head_budget) {
            return None;
        }
        let mut bindings: Vec<Option<Ty>> = vec![None; param_count];
        let mut eff_bindings: Vec<Option<EffectRow>> = vec![None; eff_param_count];
        let mut ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        fn go(
            u: &Unifier,
            tmpl: &Ty,
            target: &Ty,
            bindings: &mut [Option<Ty>],
            eff_bindings: &mut [Option<EffectRow>],
            ctx: &mut RepWalkCtx,
            canon_deps: &mut Option<&mut Vec<(String, bool)>>,
        ) -> bool {
            if !ctx.tick() {
                return false;
            }
            match (tmpl, target) {
                (Ty::Var(id), actual) if id.0 < bindings.len() => match &bindings[id.0] {
                    Some(prev) => u.tys_match_nominal(prev, actual),
                    None => {
                        if !Unifier::charge_ty_rep_nodes(actual, ctx) {
                            return false;
                        }
                        bindings[id.0] = Some(actual.clone());
                        true
                    }
                },
                (Ty::Unit, Ty::Unit)
                | (Ty::Int, Ty::Int)
                | (Ty::Float, Ty::Float)
                | (Ty::Rat, Ty::Rat)
                | (Ty::Bool, Ty::Bool)
                | (Ty::String, Ty::String)
                | (Ty::Keyword, Ty::Keyword)
                | (Ty::Bytes, Ty::Bytes)
                | (Ty::FloatArray, Ty::FloatArray)
                | (Ty::Regex, Ty::Regex)
                | (Ty::Never, Ty::Never) => true,
                (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
                (Ty::List(a), Ty::List(b))
                | (Ty::Set(a), Ty::Set(b))
                | (Ty::Neg(a), Ty::Neg(b)) => {
                    go(u, a, b, bindings, eff_bindings, ctx, canon_deps)
                }
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    go(u, k1, k2, bindings, eff_bindings, ctx, canon_deps)
                        && go(u, v1, v2, bindings, eff_bindings, ctx, canon_deps)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx, canon_deps)),
                (Ty::Union(xs), Ty::Union(ys)) => match_unordered_set(
                    u,
                    xs,
                    ys,
                    true,
                    bindings,
                    eff_bindings,
                    ctx,
                    canon_deps,
                ),
                (Ty::Intersection(xs), Ty::Intersection(ys)) => match_unordered_set(
                    u,
                    xs,
                    ys,
                    false,
                    bindings,
                    eff_bindings,
                    ctx,
                    canon_deps,
                ),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx, canon_deps))
                }
                (Ty::Record(r1), Ty::Named(n2, a2)) => {
                    let (f1, t1) = r1.flatten();
                    if t1.is_none() {
                        return false;
                    }
                    let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                        return false;
                    };
                    let is_sealed = rdef.is_opaque && rdef.sealed;
                    if is_sealed || rdef.param_count != a2.len() {
                        return false;
                    }
                    if let Some(deps) = canon_deps.as_deref_mut() {
                        if rdef
                            .qualified_name
                            .contains(crate::common::NOMINAL_PROVENANCE_SEP)
                        {
                            deps.push((rdef.qualified_name.clone(), is_sealed));
                        }
                    }
                    for (k, v1) in &f1 {
                        let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                            return false;
                        };
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                            return false;
                        };
                        if !go(u, v1, &v2, bindings, eff_bindings, ctx, canon_deps) {
                            return false;
                        }
                    }
                    true
                }
                (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let (f1, t1) = r1.flatten();
                    let (f2, t2) = r2.flatten();
                    if t1.is_none() && (t2.is_some() || f1.len() != f2.len()) {
                        return false;
                    }
                    for (k, v1) in &f1 {
                        let Some(v2) = f2.get(k) else {
                            return false;
                        };
                        if !go(u, v1, v2, bindings, eff_bindings, ctx, canon_deps) {
                            return false;
                        }
                    }
                    true
                }
                (
                    Ty::Function {
                        arg: a1,
                        ret: r1,
                        effect: e1,
                    },
                    Ty::Function {
                        arg: a2,
                        ret: r2,
                        effect: e2,
                    },
                ) => {
                    if !go(u, a1, a2, bindings, eff_bindings, ctx, canon_deps)
                        || !go(u, r1, r2, bindings, eff_bindings, ctx, canon_deps)
                    {
                        return false;
                    }
                    if let EffectRow::Var(rv) = e1 {
                        if rv.0 < eff_bindings.len() {
                            match &eff_bindings[rv.0] {
                                Some(prev) => return prev == e2,
                                None => eff_bindings[rv.0] = Some(e2.clone()),
                            }
                        }
                    }
                    true
                }
                _ => false,
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn match_unordered_set(
            u: &Unifier,
            xs: &[Ty],
            ys: &[Ty],
            is_union: bool,
            bindings: &mut [Option<Ty>],
            eff_bindings: &mut [Option<EffectRow>],
            ctx: &mut RepWalkCtx,
            canon_deps: &mut Option<&mut Vec<(String, bool)>>,
        ) -> bool {
            if xs.len() > 8 || ys.len() > 8 {
                return xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx, canon_deps));
            }
            let mut fixed_xs: Vec<&Ty> = Vec::new();
            let mut unbound_vars: Vec<usize> = Vec::new();
            for x in xs {
                if let Ty::Var(id) = x {
                    if id.0 < bindings.len() && bindings[id.0].is_none() {
                        unbound_vars.push(id.0);
                        continue;
                    }
                }
                fixed_xs.push(x);
            }
            if fixed_xs.len() > ys.len() {
                return false;
            }
            if unbound_vars.is_empty() && fixed_xs.len() != ys.len() {
                return false;
            }
            let mut used = [false; 8];
            let mut budget = 512usize;
            #[allow(clippy::too_many_arguments)]
            fn bt(
                u: &Unifier,
                fi: usize,
                fixed_xs: &[&Ty],
                ys: &[Ty],
                used: &mut [bool; 8],
                unbound_vars: &[usize],
                is_union: bool,
                bindings: &mut [Option<Ty>],
                eff_bindings: &mut [Option<EffectRow>],
                budget: &mut usize,
                ctx: &mut RepWalkCtx,
                canon_deps: &mut Option<&mut Vec<(String, bool)>>,
            ) -> bool {
                if *budget == 0 || ctx.budget == 0 {
                    return false;
                }
                *budget -= 1;
                if fi == fixed_xs.len() {
                    let leftover: Vec<Ty> = ys
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| !used[*j])
                        .map(|(_, y)| y.clone())
                        .collect();
                    match unbound_vars.len() {
                        0 => return leftover.is_empty(),
                        1 => {
                            if leftover.is_empty() {
                                return false;
                            }
                            let combined = if leftover.len() == 1 {
                                leftover.into_iter().next().unwrap()
                            } else if is_union {
                                Ty::union(leftover)
                            } else {
                                Ty::intersection(leftover)
                            };
                            if !Unifier::charge_ty_rep_nodes(&combined, ctx) {
                                return false;
                            }
                            let id = unbound_vars[0];
                            if let Some(prev) = &bindings[id] {
                                return u.tys_match_nominal(prev, &combined);
                            }
                            bindings[id] = Some(combined);
                            return true;
                        }
                        n => {
                            if leftover.len() != n {
                                return false;
                            }
                            for (&id, y) in unbound_vars.iter().zip(leftover) {
                                if !Unifier::charge_ty_rep_nodes(&y, ctx) {
                                    return false;
                                }
                                if let Some(prev) = &bindings[id] {
                                    if !u.tys_match_nominal(prev, &y) {
                                        return false;
                                    }
                                } else {
                                    bindings[id] = Some(y);
                                }
                            }
                            return true;
                        }
                    }
                }
                let saved_b = bindings.to_vec();
                let saved_e = eff_bindings.to_vec();
                let saved_cd = canon_deps.as_ref().map(|d| d.len());
                for j in 0..ys.len() {
                    if used[j] {
                        continue;
                    }
                    if go(u, fixed_xs[fi], &ys[j], bindings, eff_bindings, ctx, canon_deps) {
                        used[j] = true;
                        if bt(
                            u,
                            fi + 1,
                            fixed_xs,
                            ys,
                            used,
                            unbound_vars,
                            is_union,
                            bindings,
                            eff_bindings,
                            budget,
                            ctx,
                            canon_deps,
                        ) {
                            return true;
                        }
                        used[j] = false;
                    }
                    bindings.clone_from_slice(&saved_b);
                    eff_bindings.clone_from_slice(&saved_e);
                    if let (Some(d), Some(n)) = (canon_deps.as_deref_mut(), saved_cd) {
                        d.truncate(n);
                    }
                }
                false
            }
            bt(
                u,
                0,
                &fixed_xs,
                ys,
                &mut used,
                &unbound_vars,
                is_union,
                bindings,
                eff_bindings,
                &mut budget,
                ctx,
                canon_deps,
            )
        }

        if !go(
            self,
            template,
            target,
            &mut bindings,
            &mut eff_bindings,
            &mut ctx,
            &mut canon_deps,
        ) {
            return None;
        }
        let ty_vec: Vec<Ty> = bindings.into_iter().collect::<Option<Vec<_>>>()?;
        Some((ty_vec, eff_bindings))
    }

    /// Returns `true` if `target` (which contains at least one unbound type
    /// variable) could plausibly match an in-scope `impl` or given dictionary
    /// of `trait_name` once its unbound variables are concretely annotated.
    /// Returns `false` for unimplementable shapes such as `a -> a` under
    /// `To-String` or `Arith` so diagnostics report `No impl` instead of a
    /// misleading `Ambiguous type` hint.
    pub(super) fn has_potential_impl_for(
        &self,
        trait_name: &str,
        target: &Ty,
        depth: usize,
        eq_sig_filter: EqSigFilter,
    ) -> bool {
        let resolved = self.resolve_ty(target);
        self.has_potential_impl_resolved(trait_name, &resolved, depth, eq_sig_filter)
    }

    /// Operates strictly on an already-resolved type tree where every remaining
    /// `Ty::Var(_)` is an unbound wildcard and is NEVER looked up in `arena.ty_vars`.
    fn has_potential_impl_resolved(
        &self,
        trait_name: &str,
        resolved: &Ty,
        depth: usize,
        eq_sig_filter: EqSigFilter,
    ) -> bool {
        if depth > MAX_IMPL_SEARCH_DEPTH {
            return true;
        }
        if matches!(resolved, Ty::Var(_)) {
            if trait_name == "Eq" && eq_sig_filter == EqSigFilter::CanonicalOnly {
                return true;
            }
            return self.traits.given_dicts.iter().any(|g| {
                g.trait_name == trait_name
                    && (trait_name != "Eq"
                        || eq_sig_filter.matches_candidate(g.has_canonical_eq_sig))
            }) || self
                .traits
                .impl_by_trait
                .get(trait_name)
                .is_some_and(|indices| {
                    indices.iter().any(|&idx| {
                        trait_name != "Eq"
                            || eq_sig_filter
                                .matches_candidate(self.traits.impl_defs[idx].has_canonical_eq_sig)
                    })
                });
        }

        fn tys_compat_approx(
            u: &Unifier,
            a: &Ty,
            b: &Ty,
            depth: usize,
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if !ctx.tick() {
                return false;
            }
            if depth > MAX_IMPL_SEARCH_DEPTH {
                return true;
            }
            match (a, b) {
                (Ty::Var(_), _) | (_, Ty::Var(_)) => true,
                (Ty::Skolem(id1, _), Ty::Skolem(id2, _)) => id1 == id2,
                (Ty::Unit, Ty::Unit)
                | (Ty::Int, Ty::Int)
                | (Ty::Float, Ty::Float)
                | (Ty::Rat, Ty::Rat)
                | (Ty::Bool, Ty::Bool)
                | (Ty::String, Ty::String)
                | (Ty::Keyword, Ty::Keyword)
                | (Ty::Bytes, Ty::Bytes)
                | (Ty::FloatArray, Ty::FloatArray)
                | (Ty::Regex, Ty::Regex)
                | (Ty::Never, Ty::Never) => true,
                (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
                (Ty::List(x), Ty::List(y))
                | (Ty::Set(x), Ty::Set(y))
                | (Ty::Neg(x), Ty::Neg(y)) => tys_compat_approx(u, x, y, depth + 1, ctx),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    tys_compat_approx(u, k1, k2, depth + 1, ctx)
                        && tys_compat_approx(u, v1, v2, depth + 1, ctx)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| tys_compat_approx(u, x, y, depth + 1, ctx)),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| tys_compat_approx(u, x, y, depth + 1, ctx))
                }
                (
                    Ty::Function {
                        arg: a1,
                        ret: r1,
                        ..
                    },
                    Ty::Function {
                        arg: a2,
                        ret: r2,
                        ..
                    },
                ) => {
                    tys_compat_approx(u, a1, a2, depth + 1, ctx)
                        && tys_compat_approx(u, r1, r2, depth + 1, ctx)
                }
                (Ty::Record(r1), Ty::Named(n2, a2)) | (Ty::Named(n2, a2), Ty::Record(r1)) => {
                    let (f1, t1) = r1.flatten();
                    if t1.is_none() {
                        return false;
                    }
                    let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                        return false;
                    };
                    if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                        return false;
                    }
                    for (k, v1) in &f1 {
                        let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                            return false;
                        };
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                            return false;
                        };
                        if !tys_compat_approx(u, v1, &v2, depth + 1, ctx) {
                            return false;
                        }
                    }
                    true
                }
                (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let (f1, t1) = r1.flatten();
                    let (f2, t2) = r2.flatten();
                    if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                        return false;
                    }
                    f1.iter().all(|(k, v1)| match f2.get(k) {
                        Some(v2) => tys_compat_approx(u, v1, v2, depth + 1, ctx),
                        None => t2.is_some(),
                    }) && f2.iter().all(|(k, _)| f1.contains_key(k) || t1.is_some())
                }
                (Ty::Union(_), Ty::Union(_)) | (Ty::Intersection(_), Ty::Intersection(_)) => true,
                _ => false,
            }
        }

        fn compat_with_vars(
            u: &Unifier,
            tmpl: &Ty,
            actual: &Ty,
            param_count: usize,
            bindings: &mut [Option<Ty>],
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if !ctx.tick() {
                return false;
            }
            match (tmpl, actual) {
                (_, Ty::Var(_)) => true,
                (Ty::Var(id), act) if id.0 < param_count => match &bindings[id.0] {
                    Some(prev) => tys_compat_approx(u, prev, act, 0, ctx),
                    None => {
                        if !Unifier::charge_ty_rep_nodes(act, ctx) {
                            return false;
                        }
                        bindings[id.0] = Some(act.clone());
                        true
                    }
                },
                (Ty::Skolem(id1, _), Ty::Skolem(id2, _)) => id1 == id2,
                (Ty::Unit, Ty::Unit)
                | (Ty::Int, Ty::Int)
                | (Ty::Float, Ty::Float)
                | (Ty::Rat, Ty::Rat)
                | (Ty::Bool, Ty::Bool)
                | (Ty::String, Ty::String)
                | (Ty::Keyword, Ty::Keyword)
                | (Ty::Bytes, Ty::Bytes)
                | (Ty::FloatArray, Ty::FloatArray)
                | (Ty::Regex, Ty::Regex)
                | (Ty::Never, Ty::Never) => true,
                (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
                (Ty::List(a), Ty::List(b))
                | (Ty::Set(a), Ty::Set(b))
                | (Ty::Neg(a), Ty::Neg(b)) => compat_with_vars(u, a, b, param_count, bindings, ctx),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    compat_with_vars(u, k1, k2, param_count, bindings, ctx)
                        && compat_with_vars(u, v1, v2, param_count, bindings, ctx)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| compat_with_vars(u, x, y, param_count, bindings, ctx)),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| compat_with_vars(u, x, y, param_count, bindings, ctx))
                }
                (
                    Ty::Function {
                        arg: a1,
                        ret: r1,
                        ..
                    },
                    Ty::Function {
                        arg: a2,
                        ret: r2,
                        ..
                    },
                ) => {
                    compat_with_vars(u, a1, a2, param_count, bindings, ctx)
                        && compat_with_vars(u, r1, r2, param_count, bindings, ctx)
                }
                (Ty::Record(r1), Ty::Named(n2, a2)) => {
                    let (f1, t1) = r1.flatten();
                    if t1.is_none() {
                        return false;
                    }
                    let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                        return false;
                    };
                    if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                        return false;
                    }
                    for (k, v1) in &f1 {
                        let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                            return false;
                        };
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                            return false;
                        };
                        if !compat_with_vars(u, v1, &v2, param_count, bindings, ctx) {
                            return false;
                        }
                    }
                    true
                }
                (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let (f1, t1) = r1.flatten();
                    let (f2, t2) = r2.flatten();
                    if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                        return false;
                    }
                    f1.iter().all(|(k, v1)| match f2.get(k) {
                        Some(v2) => compat_with_vars(u, v1, v2, param_count, bindings, ctx),
                        None => t2.is_some(),
                    })
                }
                (Ty::Union(_), Ty::Union(_)) | (Ty::Intersection(_), Ty::Intersection(_)) => true,
                _ => false,
            }
        }

        for given in &self.traits.given_dicts {
            if given.trait_name == trait_name
                && (trait_name != "Eq"
                    || eq_sig_filter.matches_candidate(given.has_canonical_eq_sig))
            {
                let mut ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
                let g_ty = self.resolve_ty_bounded(&given.target_ty, &mut ctx.budget);
                if ctx.budget == 0 {
                    return true;
                }
                let mut none_bindings = [];
                if compat_with_vars(self, &g_ty, resolved, 0, &mut none_bindings, &mut ctx) {
                    return true;
                }
            }
        }

        let mut matched_canonical_eq_impl_head = false;
        if let Some(bucket) = self.traits.impl_by_trait.get(trait_name) {
            for &idx in bucket {
                let imp = &self.traits.impl_defs[idx];
                if trait_name == "Eq" && !eq_sig_filter.matches_candidate(imp.has_canonical_eq_sig)
                {
                    continue;
                }
                let mut bindings: Vec<Option<Ty>> = vec![None; imp.param_count];
                let mut ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
                if compat_with_vars(
                    self,
                    &imp.target_template,
                    resolved,
                    imp.param_count,
                    &mut bindings,
                    &mut ctx,
                ) {
                    if trait_name == "Eq"
                        && eq_sig_filter == EqSigFilter::CanonicalOnly
                        && self
                            .match_impl_target(
                                &imp.target_template,
                                imp.param_count,
                                imp.effect_param_count,
                                resolved,
                            )
                            .is_some()
                    {
                        matched_canonical_eq_impl_head = true;
                    }
                    let sub_ok = imp.constraints.iter().all(
                        |(sub_trait, p_idxs, _, sub_eq_sig_filter)| {
                            // Safe: `has_potential_impl_resolved` never looks up `Ty::Var` in
                            // `self.arena.ty_vars`, treating every `Ty::Var` purely as a wildcard.
                            let wildcard = Ty::Var(TyVarId(usize::MAX));
                            let sub_target = if p_idxs.len() == 1 {
                                bindings[p_idxs[0]].clone().unwrap_or(wildcard)
                            } else {
                                Ty::Tuple(
                                    p_idxs
                                        .iter()
                                        .map(|&i| {
                                            bindings[i].clone().unwrap_or_else(|| wildcard.clone())
                                        })
                                        .collect(),
                                )
                            };
                            self.has_potential_impl_resolved(
                                sub_trait,
                                &sub_target,
                                depth + 1,
                                *sub_eq_sig_filter,
                            )
                        },
                    );
                    if sub_ok {
                        return true;
                    }
                }
            }
        }

        if trait_name == "Eq"
            && eq_sig_filter == EqSigFilter::CanonicalOnly
            && !matched_canonical_eq_impl_head
        {
            return match resolved {
                Ty::Never
                | Ty::Unit
                | Ty::Bool
                | Ty::Int
                | Ty::Float
                | Ty::Rat
                | Ty::String
                | Ty::Keyword
                | Ty::Bytes
                | Ty::Singleton(_) => true,
                Ty::Tuple(elems) => elems.iter().all(|e| {
                    self.has_potential_impl_resolved("Eq", e, depth + 1, EqSigFilter::CanonicalOnly)
                }),
                Ty::List(e) | Ty::Set(e) => {
                    self.has_potential_impl_resolved("Eq", e, depth + 1, EqSigFilter::CanonicalOnly)
                }
                Ty::Map(k, v) => {
                    self.has_potential_impl_resolved("Eq", k, depth + 1, EqSigFilter::CanonicalOnly)
                        && self.has_potential_impl_resolved(
                            "Eq",
                            v,
                            depth + 1,
                            EqSigFilter::CanonicalOnly,
                        )
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let Some(fields) = self.flatten_closed_field_row_refs(row) else {
                        return false;
                    };
                    fields.values().all(|f| {
                        self.has_potential_impl_resolved(
                            "Eq",
                            f,
                            depth + 1,
                            EqSigFilter::CanonicalOnly,
                        )
                    })
                }
                Ty::Union(ms) => ms.iter().all(|m| {
                    self.has_potential_impl_resolved("Eq", m, depth + 1, EqSigFilter::CanonicalOnly)
                }),
                Ty::Intersection(ms) => {
                    let mut saw_pos = false;
                    for m in ms {
                        if !matches!(m, Ty::Neg(_)) {
                            saw_pos = true;
                            if !self.has_potential_impl_resolved(
                                "Eq",
                                m,
                                depth + 1,
                                EqSigFilter::CanonicalOnly,
                            ) {
                                return false;
                            }
                        }
                    }
                    saw_pos
                }
                Ty::Named(n, args) => {
                    let dname = crate::common::nominal_display_name(n);
                    if matches!(dname, "Secret-Bytes" | "UserData") {
                        return false;
                    }
                    match self.lookup_canonical_type_def(n) {
                        Some(super::TypeDef::Record(rdef)) => !(rdef.is_opaque && rdef.sealed),
                        Some(super::TypeDef::Adt(adt)) => !(adt.is_opaque && adt.sealed),
                        Some(super::TypeDef::Alias { .. } | super::TypeDef::Contract { .. }) => true,
                        None => match dname {
                            "Ordering" => args.is_empty(),
                            "Option" => {
                                args.len() == 1
                                    && self.has_potential_impl_resolved(
                                        "Eq",
                                        &args[0],
                                        depth + 1,
                                        EqSigFilter::CanonicalOnly,
                                    )
                            }
                            "Result" => {
                                args.len() == 2
                                    && self.has_potential_impl_resolved(
                                        "Eq",
                                        &args[0],
                                        depth + 1,
                                        EqSigFilter::CanonicalOnly,
                                    )
                                    && self.has_potential_impl_resolved(
                                        "Eq",
                                        &args[1],
                                        depth + 1,
                                        EqSigFilter::CanonicalOnly,
                                    )
                            }
                            _ => false,
                        },
                    }
                }
                Ty::Function { .. }
                | Ty::EffectHandle { .. }
                | Ty::Regex
                | Ty::FloatArray
                | Ty::Neg(_)
                | Ty::Skolem(_, _)
                | Ty::Var(_)
                | _ => false,
            };
        }

        false
    }

    /// Instantiates an `impl` target template using fresh type/effect variables
    /// directly (without calling `prune_ty`, so template parameter indices
    /// `0..param_count` never alias live solver `TyVarId`s).
    fn instantiate_impl_template(
        &mut self,
        template: &Ty,
        param_count: usize,
        eff_param_count: usize,
    ) -> Ty {
        let fresh_tys: Vec<Ty> = (0..param_count)
            .map(|_| self.fresh_ty_var(VarKind::Any))
            .collect();
        let fresh_effs: Vec<EffectRow> = (0..eff_param_count)
            .map(|_| self.fresh_effect_row())
            .collect();

        fn subst_eff(row: &EffectRow, fresh_effs: &[EffectRow]) -> EffectRow {
            let mut tags: Vec<EffectTag> = Vec::new();
            let mut cur = row;
            let tail = loop {
                match cur {
                    EffectRow::Empty => break EffectRow::Empty,
                    EffectRow::Var(rv) if rv.0 < fresh_effs.len() => {
                        break fresh_effs[rv.0].clone();
                    }
                    EffectRow::Var(rv) => break EffectRow::Var(*rv),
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

        fn subst_field_row(
            row: &FieldRow,
            fresh_tys: &[Ty],
            fresh_effs: &[EffectRow],
        ) -> FieldRow {
            let (fields, tail) = row.flatten();
            let mapped: BTreeMap<String, Ty> = fields
                .into_iter()
                .map(|(k, v)| (k, subst_ty(&v, fresh_tys, fresh_effs)))
                .collect();
            FieldRow::from_fields(mapped, tail)
        }

        fn subst_ty(ty: &Ty, fresh_tys: &[Ty], fresh_effs: &[EffectRow]) -> Ty {
            match ty {
                Ty::Var(id) if id.0 < fresh_tys.len() => fresh_tys[id.0].clone(),
                Ty::Tuple(xs) => Ty::Tuple(
                    xs.iter()
                        .map(|x| subst_ty(x, fresh_tys, fresh_effs))
                        .collect(),
                ),
                Ty::Union(xs) => Ty::union(
                    xs.iter()
                        .map(|x| subst_ty(x, fresh_tys, fresh_effs))
                        .collect(),
                ),
                Ty::Intersection(xs) => Ty::intersection(
                    xs.iter()
                        .map(|x| subst_ty(x, fresh_tys, fresh_effs))
                        .collect(),
                ),
                Ty::Neg(e) => Ty::neg(subst_ty(e, fresh_tys, fresh_effs)),
                Ty::List(e) => Ty::List(Box::new(subst_ty(e, fresh_tys, fresh_effs))),
                Ty::Set(e) => Ty::Set(Box::new(subst_ty(e, fresh_tys, fresh_effs))),
                Ty::Map(k, v) => Ty::Map(
                    Box::new(subst_ty(k, fresh_tys, fresh_effs)),
                    Box::new(subst_ty(v, fresh_tys, fresh_effs)),
                ),
                Ty::Named(n, args) => Ty::Named(
                    n.clone(),
                    args.iter()
                        .map(|x| subst_ty(x, fresh_tys, fresh_effs))
                        .collect(),
                ),
                Ty::Record(r) => Ty::Record(subst_field_row(r, fresh_tys, fresh_effs)),
                Ty::Variant(r) => Ty::Variant(subst_field_row(r, fresh_tys, fresh_effs)),
                Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                    tag: tag.clone(),
                    arg: Box::new(subst_ty(arg, fresh_tys, fresh_effs)),
                    ret: Box::new(subst_ty(ret, fresh_tys, fresh_effs)),
                },
                Ty::Function { arg, ret, effect } => Ty::Function {
                    arg: Box::new(subst_ty(arg, fresh_tys, fresh_effs)),
                    ret: Box::new(subst_ty(ret, fresh_tys, fresh_effs)),
                    effect: subst_eff(effect, fresh_effs),
                },
                other => other.clone(),
            }
        }

        subst_ty(template, &fresh_tys, &fresh_effs)
    }

    /// Returns `true` when `trait_name` may accept `>= 2` type parameters
    /// (allowing `improve_wanted_slice` to skip 1-parameter traits in O(1)
    /// without resolving their target types).
    #[inline]
    fn is_multi_param_trait(&self, trait_name: &str) -> bool {
        match (
            self.traits
                .trait_defs
                .get(trait_name)
                .filter(|td| td.name == trait_name),
            self.traits.backing_trait_defs.get(trait_name),
        ) {
            (Some(td1), Some(td2)) => td1.param_count >= 2 || td2.param_count >= 2,
            (Some(td), None) | (None, Some(td)) => td.param_count >= 2,
            (None, None) => true,
        }
    }

    /// Resolves `ty` using `resolve_ty_bounded` metered against the remaining
    /// `self.limits.unify_steps` budget, failing closed if the budget runs out.
    pub(super) fn resolve_ty_metered(&mut self, ty: &Ty, span: &Span) -> Result<Ty, Syntax> {
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        if rem == 0 {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while resolving trait constraints",
                span,
            ));
        }
        let start = super::MAX_RESOLVE_NODES.min(rem);
        let mut budget = start;
        let resolved = self.resolve_ty_bounded(ty, &mut budget);
        let consumed = start.saturating_sub(budget);
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(consumed);
        if budget == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while resolving trait constraints",
                span,
            ));
        }
        Ok(resolved)
    }

    /// Unique-impl type-variable improvement for multi-parameter traits (e.g.
    /// `Into (Set ?a, [Int])` or `Accepts (Spec (Option Int), Option ?a)`).
    /// When `target` is a tuple containing at least one non-var head and at
    /// least one unbound `Ty::Var`, tests every in-scope `impl` of `trait_name`
    /// under a rolled-back trail; if a strictly unique `impl` unifies with
    /// `target`, commits that unification.
    pub(super) fn try_improve_unique_multi_param_impl(
        &mut self,
        trait_name: &str,
        target: &Ty,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if !self.is_multi_param_trait(trait_name) {
            return Ok(false);
        }
        if !matches!(self.prune_ty_ref(target), Ty::Tuple(elems) if elems.len() >= 2) {
            return Ok(false);
        }
        let resolved = self.resolve_ty_metered(target, span)?;
        self.try_improve_unique_multi_param_impl_resolved(
            trait_name,
            &resolved,
            EqSigFilter::Any,
            span,
        )
    }

    fn try_improve_unique_multi_param_impl_resolved(
        &mut self,
        trait_name: &str,
        resolved: &Ty,
        eq_sig_filter: EqSigFilter,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if trait_name == "Eq" && eq_sig_filter == EqSigFilter::CanonicalOnly {
            return Ok(false);
        }
        let Ty::Tuple(ref elems) = resolved else {
            return Ok(false);
        };
        if elems.len() < 2
            || !self.ty_has_unbound_var_or_effect_row(resolved)
            || elems.iter().all(|e| matches!(e, Ty::Var(_)))
        {
            return Ok(false);
        }

        // If any local `GivenDict` for `trait_name` can match `resolved`, defer to
        // local dictionary resolution rather than eagerly unifying against a global `impl`.
        let given_count = self.traits.given_dicts.len();
        for idx in 0..given_count {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            if self.traits.given_dicts[idx].trait_name != trait_name
                || (trait_name == "Eq"
                    && !eq_sig_filter
                        .matches_candidate(self.traits.given_dicts[idx].has_canonical_eq_sig))
            {
                continue;
            }
            let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            if rem == 0 {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            let mut budget = rem;
            let g_ty = self.resolve_ty_bounded(&self.traits.given_dicts[idx].target_ty, &mut budget);
            let consumed = rem.saturating_sub(budget);
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(consumed);
            if budget == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            let mark = self.begin_trail();
            let ok = self.unify(&g_ty, resolved, span).is_ok();
            self.rollback_trail(mark);
            if ok {
                return Ok(false);
            }
        }

        let mut matching_idx: Option<usize> = None;
        let bucket_len = self
            .traits
            .impl_by_trait
            .get(trait_name)
            .map_or(0, Vec::len);
        for pos in 0..bucket_len {
            let idx = self.traits.impl_by_trait.get(trait_name).unwrap()[pos];
            if trait_name == "Eq"
                && !eq_sig_filter
                    .matches_candidate(self.traits.impl_defs[idx].has_canonical_eq_sig)
            {
                continue;
            }
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let tmpl_cost = Self::ty_instantiate_cost_capped(
                &self.traits.impl_defs[idx].target_template,
                rem.saturating_add(1),
            );
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(tmpl_cost);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            let (tmpl, pcount, ecount) = {
                let imp = &self.traits.impl_defs[idx];
                (
                    imp.target_template.clone(),
                    imp.param_count,
                    imp.effect_param_count,
                )
            };
            let mark = self.begin_trail();
            let inst = self.instantiate_impl_template(&tmpl, pcount, ecount);
            let ok = self.unify(&inst, resolved, span).is_ok()
                && self.drain_active_tuple_indices(span).is_ok();
            self.rollback_trail(mark);
            if ok {
                if matching_idx.is_some() {
                    return Ok(false);
                }
                matching_idx = Some(idx);
            }
        }

        let Some(idx) = matching_idx else {
            return Ok(false);
        };
        let (tmpl, pcount, ecount) = {
            let imp = &self.traits.impl_defs[idx];
            (
                imp.target_template.clone(),
                imp.param_count,
                imp.effect_param_count,
            )
        };
        let inst = self.instantiate_impl_template(&tmpl, pcount, ecount);
        self.unify(&inst, resolved, span)?;
        let after = self.resolve_ty_metered(resolved, span)?;
        Ok(after != *resolved)
    }

    /// Runs fixed-point unique-impl improvement over a slice of wanted
    /// constraints (up to 8 passes so chained `into` pipelines propagate).
    pub(super) fn improve_wanted_slice(
        &mut self,
        wanted: &[WantedConstraint],
    ) -> Result<(), Syntax> {
        self.improve_wanted_slice_progress(wanted).map(|_| ())
    }

    /// Like [`Self::improve_wanted_slice`], returning `Ok(true)` when at least
    /// one wanted constraint grounded a type variable, skipping any outer
    /// constraint blocked by an active inner lexical declaration scope or
    /// `module` body.
    pub(super) fn improve_wanted_slice_progress(
        &mut self,
        wanted: &[WantedConstraint],
    ) -> Result<bool, Syntax> {
        if wanted.is_empty() {
            return Ok(false);
        }
        let mut made_progress = false;
        for _ in 0..8 {
            let mut any_changed = false;
            for wc in wanted {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
                if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while improving trait constraints",
                        &wc.span,
                    ));
                }
                if self.is_constraint_blocked_by_active_decl_scopes(wc.origin_id, &wc.trait_name) {
                    continue;
                }
                if wc.trait_name == "Eq" && wc.eq_sig_filter == EqSigFilter::CanonicalOnly {
                    continue;
                }
                if !self.is_multi_param_trait(&wc.trait_name) {
                    continue;
                }
                if !matches!(self.prune_ty_ref(&wc.ty), Ty::Tuple(elems) if elems.len() >= 2) {
                    continue;
                }
                let target = self.resolve_ty_metered(&wc.ty, &wc.span)?;
                if self.try_improve_unique_multi_param_impl_resolved(
                    &wc.trait_name,
                    &target,
                    wc.eq_sig_filter,
                    &wc.span,
                )? {
                    any_changed = true;
                }
            }
            if any_changed {
                made_progress = true;
            }
            if !any_changed {
                break;
            }
        }
        Ok(made_progress)
    }

    /// Returns `true` if `ty` mentions any `Condition` (`raise`) or `Warning`
    /// (`warn`) effect tag in any reachable effect row or handle.
    /// Fails closed (`true`) if the iterative traversal exceeds `MAX_UNIFY_STEPS`.
    fn ty_mentions_condition_or_warning(&self, ty: &Ty) -> bool {
        let opts = super::walk::TyDagWalkOpts::step_bounded(super::MAX_UNIFY_STEPS);
        self.ty_dag_any(ty, opts, true, |ev| match ev {
            super::walk::TyDagEvent::Ty(Ty::EffectHandle { tag, .. })
            | super::walk::TyDagEvent::EffectTag(tag) => tag.is_condition() || tag.is_warning(),
            _ => false,
        })
    }

    /// Iterative worklist checking whether any reachable type, effect row, or
    /// field row mentions a rigid skolem belonging to the current `impl`.
    /// Fails closed (`true`) on step limit overflow.
    fn payload_worklist_mentions_impl_skolems<'a>(
        &'a self,
        ty_stack: Vec<&'a Ty>,
        eff_stack: Vec<&'a EffectRow>,
        field_stack: Vec<&'a FieldRow>,
        pre_impl_skolem_id: u64,
        pre_impl_row_vars: usize,
        skolem_eff_tags: &[EffectTag],
    ) -> bool {
        let skolem_eff_ids: HashSet<u64> = skolem_eff_tags.iter().map(|t| t.id).collect();
        let mut initial = Vec::with_capacity(ty_stack.len() + eff_stack.len() + field_stack.len());
        initial.extend(field_stack.into_iter().map(super::walk::TyDagWork::FieldRow));
        initial.extend(eff_stack.into_iter().map(super::walk::TyDagWork::EffectRow));
        initial.extend(ty_stack.into_iter().map(super::walk::TyDagWork::Ty));
        let mut visited = super::walk::TyDagVisited::default();
        let mut steps = 0usize;
        super::walk::visit_ty_dag_raw(
            &self.arena,
            initial,
            super::walk::TyDagWalkOpts::step_bounded(super::MAX_UNIFY_STEPS),
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            || core::ops::ControlFlow::Break(true),
            |ev| match ev {
                super::walk::TyDagEvent::Ty(Ty::Skolem(id, _)) if *id >= pre_impl_skolem_id => {
                    core::ops::ControlFlow::Break(true)
                }
                super::walk::TyDagEvent::Ty(Ty::EffectHandle { tag, .. })
                | super::walk::TyDagEvent::EffectTag(tag)
                    if skolem_eff_ids.contains(&tag.id) =>
                {
                    core::ops::ControlFlow::Break(true)
                }
                super::walk::TyDagEvent::FieldRowTail(
                    rv,
                    Some(super::RowVarState::SkolemField { .. }),
                ) if rv.0 >= pre_impl_row_vars => core::ops::ControlFlow::Break(true),
                _ => core::ops::ControlFlow::Continue(()),
            },
        )
        .unwrap_or(false)
    }

    fn escape_payloads_mention_impl_skolems(
        &self,
        pre_payloads_len: usize,
        pre_impl_skolem_id: u64,
        pre_impl_row_vars: usize,
        skolem_eff_tags: &[EffectTag],
    ) -> bool {
        if pre_payloads_len >= self.effects.escape_payloads.len() {
            return false;
        }
        let mut ty_stack: Vec<&Ty> = Vec::new();
        let mut eff_stack: Vec<&EffectRow> = Vec::new();
        let mut field_stack: Vec<&FieldRow> = Vec::new();
        for payload in &self.effects.escape_payloads[pre_payloads_len..] {
            match payload {
                super::EscapePayload::Ty(ty) => ty_stack.push(ty),
                super::EscapePayload::LocalOnlyTy(_) => {}
                super::EscapePayload::EffectRow(er) => eff_stack.push(er),
                super::EscapePayload::FieldRow(fr) => field_stack.push(fr),
            }
        }
        self.payload_worklist_mentions_impl_skolems(
            ty_stack,
            eff_stack,
            field_stack,
            pre_impl_skolem_id,
            pre_impl_row_vars,
            skolem_eff_tags,
        )
    }

    fn wanted_mentions_impl_skolems(
        &self,
        target: &Ty,
        method_ty: Option<&Ty>,
        effect: Option<&EffectRow>,
        pre_impl_skolem_id: u64,
        pre_impl_row_vars: usize,
        skolem_eff_tags: &[EffectTag],
    ) -> bool {
        let mut ty_stack = vec![target];
        if let Some(mty) = method_ty {
            ty_stack.push(mty);
        }
        let mut eff_stack = Vec::new();
        if let Some(er) = effect {
            eff_stack.push(er);
        }
        self.payload_worklist_mentions_impl_skolems(
            ty_stack,
            eff_stack,
            Vec::new(),
            pre_impl_skolem_id,
            pre_impl_row_vars,
            skolem_eff_tags,
        )
    }

    /// Marks every type and row variable reachable from a trait constraint
    /// solved via an escape-sink `impl`.
    pub(super) fn note_wanted_escape_sink(
        &mut self,
        wc: &WantedConstraint,
        target: &Ty,
    ) -> Result<(), Syntax> {
        self.note_effect_escape_payload(target);
        self.note_ty_escape_sink_vars(target, &wc.span)?;
        if let Some(ref mty) = wc.method_ty {
            self.note_effect_escape_payload(mty);
            self.note_ty_escape_sink_vars(mty, &wc.span)?;
        }
        if let Some(ref weff) = wc.effect {
            self.note_effect_escape_effect_row(weff.clone());
            self.note_effect_row_escape_sink_vars(weff, &wc.span)?;
        }
        Ok(())
    }

    /// Marks generalized type and row variables of the current binding
    /// (`gen_set` / `gen_row_set`) reachable from a deferred wanted constraint
    /// as escape-sink variables so future instantiations of the binding stay
    /// tracked without prematurely poisoning outer free variables before the
    /// deferred constraint resolves to a sink `impl`.
    fn note_deferred_wanted_gen_escape_sinks(
        &mut self,
        wc: &WantedConstraint,
        target: &Ty,
        gen_set: &HashSet<TyVarId>,
        gen_row_set: &HashSet<RowVarId>,
    ) -> Result<(), Syntax> {
        if gen_set.is_empty() && gen_row_set.is_empty() {
            return Ok(());
        }
        let mut initial = Vec::with_capacity(3);
        initial.push(super::walk::TyDagWork::Ty(target));
        if let Some(ref mty) = wc.method_ty {
            initial.push(super::walk::TyDagWork::Ty(mty));
        }
        if let Some(ref weff) = wc.effect {
            initial.push(super::walk::TyDagWork::EffectRow(weff));
        }
        let mut visited = super::walk::TyDagVisited::default();
        let mut steps = self.limits.unify_steps;
        let opts = super::walk::TyDagWalkOpts::step_bounded(super::MAX_UNIFY_STEPS)
            .with_bound_stack_by_steps(true)
            .with_effect_rows(!gen_row_set.is_empty());
        let mut sink_tys: Vec<TyVarId> = Vec::new();
        let mut sink_rows: Vec<RowVarId> = Vec::new();
        let outcome = super::walk::visit_ty_dag_raw(
            &self.arena,
            initial,
            opts,
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            || core::ops::ControlFlow::Break(()),
            |ev| {
                match ev {
                    super::walk::TyDagEvent::UnboundTyVar(id, _) if gen_set.contains(&id) => {
                        sink_tys.push(id);
                    }
                    super::walk::TyDagEvent::FieldRowTail(
                        rv,
                        Some(super::RowVarState::UnboundField { .. }) | None,
                    )
                    | super::walk::TyDagEvent::EffectRowTail(
                        rv,
                        Some(super::RowVarState::UnboundEffect { .. }) | None,
                    ) if gen_row_set.contains(&rv) => {
                        sink_rows.push(rv);
                    }
                    _ => {}
                }
                core::ops::ControlFlow::Continue(())
            },
        );
        self.limits.unify_steps = steps;
        if outcome.is_some() {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while recording deferred escape sinks",
                &wc.span,
            ));
        }
        for id in sink_tys {
            self.effects.escape_sink_ty_vars.insert(id, ());
        }
        for rv in sink_rows {
            self.effects.escape_sink_row_vars.insert(rv, ());
        }
        Ok(())
    }

    /// Conservative fail-closed check used at local-effect scope exit to
    /// decide whether a still-pending `WantedConstraint` in `wanted_stack` may
    /// resolve to an active self-impl, a local given dictionary, a future
    /// not-yet-declared `impl`, or an in-scope `impl` with `has_escape_sink == true`
    /// (directly or through a sub-constraint).
    pub(super) fn wanted_may_hit_escape_sink_impl(&self, wc: &WantedConstraint) -> bool {
        // Check for unbound type/field-row vars directly on the DAG-shared
        // `&wc.ty` BEFORE resolving so huge binary-tuple DAGs (e.g. deep shared
        // tuple chains with thousands of leaves) return `true` in O(depth)
        // without exponentially flattening `wc.ty`.
        if self.ty_has_unbound_var(&wc.ty) {
            return true;
        }
        // If no `impl` currently exists for `wc.trait_name`, no finalized
        // non-sink `impl` can conclusively cover `wc` (a future `impl` could
        // be a sink), so fail closed in O(impls) without resolving `wc.ty`.
        if !self.traits.impl_by_trait.contains_key(&wc.trait_name) {
            return true;
        }
        let mut resolve_budget = TRAIT_REP_WALK_BUDGET;
        let target = self.resolve_ty_bounded(&wc.ty, &mut resolve_budget);
        if resolve_budget == 0 {
            return true;
        }
        let mut steps = 0usize;
        let mut rep_ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        let mut visited_false: HashSet<(String, EqSigFilter, String)> = HashSet::new();
        self.wanted_may_hit_escape_sink_impl_resolved(
            &wc.trait_name,
            &target,
            wc.eq_sig_filter,
            0,
            &mut steps,
            &mut rep_ctx,
            &mut visited_false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn wanted_may_hit_escape_sink_impl_resolved(
        &self,
        trait_name: &str,
        resolved: &Ty,
        eq_sig_filter: EqSigFilter,
        depth: usize,
        steps: &mut usize,
        rep_ctx: &mut RepWalkCtx,
        visited_false: &mut HashSet<(String, EqSigFilter, String)>,
    ) -> bool {
        *steps = steps.saturating_add(1);
        if *steps > MAX_SINK_SEARCH_STEPS
            || depth > MAX_IMPL_SEARCH_DEPTH
            || rep_ctx.budget == 0
        {
            return true;
        }
        // Any unresolved type/field-row variable can still be instantiated to
        // a later-declared sink `impl`, so fail closed immediately in O(1).
        if self.ty_has_unbound_var(resolved) {
            return true;
        }

        fn sink_target_memo_key(ty: &Ty, depth: usize, out: &mut String) -> bool {
            if depth > 6 || out.len() > 160 {
                return false;
            }
            match ty {
                Ty::Var(_) => out.push('_'),
                Ty::Unit => out.push('U'),
                Ty::Int => out.push('I'),
                Ty::Float => out.push('F'),
                Ty::Rat => out.push('R'),
                Ty::Bool => out.push('B'),
                Ty::String => out.push('S'),
                Ty::Keyword => out.push('K'),
                Ty::Bytes => out.push('Y'),
                Ty::FloatArray => out.push('A'),
                Ty::Regex => out.push('X'),
                Ty::Never => out.push('0'),
                Ty::Skolem(id, _) => {
                    out.push('k');
                    out.push_str(&id.to_string());
                }
                Ty::List(e) => {
                    out.push('[');
                    if !sink_target_memo_key(e, depth + 1, out) {
                        return false;
                    }
                    out.push(']');
                }
                Ty::Set(e) => {
                    out.push('{');
                    if !sink_target_memo_key(e, depth + 1, out) {
                        return false;
                    }
                    out.push('}');
                }
                Ty::Map(k, v) => {
                    out.push('M');
                    out.push('(');
                    if !sink_target_memo_key(k, depth + 1, out) {
                        return false;
                    }
                    out.push(',');
                    if !sink_target_memo_key(v, depth + 1, out) {
                        return false;
                    }
                    out.push(')');
                }
                Ty::Tuple(xs) => {
                    out.push('(');
                    for (i, x) in xs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        if !sink_target_memo_key(x, depth + 1, out) {
                            return false;
                        }
                    }
                    out.push(')');
                }
                Ty::Named(n, args) => {
                    out.push('N');
                    out.push(':');
                    out.push_str(n);
                    if !args.is_empty() {
                        out.push('(');
                        for (i, a) in args.iter().enumerate() {
                            if i > 0 {
                                out.push(',');
                            }
                            if !sink_target_memo_key(a, depth + 1, out) {
                                return false;
                            }
                        }
                        out.push(')');
                    }
                }
                Ty::Function { arg, ret, effect } => {
                    if !matches!(effect, EffectRow::Empty) {
                        return false;
                    }
                    out.push('f');
                    out.push('(');
                    if !sink_target_memo_key(arg, depth + 1, out) {
                        return false;
                    }
                    out.push('>');
                    if !sink_target_memo_key(ret, depth + 1, out) {
                        return false;
                    }
                    out.push(')');
                }
                _ => return false,
            }
            out.len() <= 160
        }

        let mut key_buf = String::new();
        let memo_key = if sink_target_memo_key(resolved, 0, &mut key_buf) {
            if visited_false.contains(&(trait_name.to_string(), eq_sig_filter, key_buf.clone())) {
                return false;
            }
            Some(key_buf)
        } else {
            None
        };

        fn sink_compat_with_vars(
            u: &Unifier,
            tmpl: &Ty,
            target: &Ty,
            param_count: usize,
            bindings: &mut [Option<Ty>],
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if !ctx.tick() {
                // Fail closed on budget exhaustion.
                return true;
            }
            match (tmpl, target) {
                (Ty::Var(id), t) if id.0 < param_count => {
                    if let Some(existing) = bindings[id.0].clone() {
                        sink_compat_with_vars(u, &existing, t, 0, &mut [], ctx)
                    } else {
                        bindings[id.0] = Some(t.clone());
                        true
                    }
                }
                (Ty::Var(_), _) | (_, Ty::Var(_)) => true,
                (Ty::Skolem(a, _), Ty::Skolem(b, _)) => a == b,
                (Ty::Unit, Ty::Unit)
                | (Ty::Int, Ty::Int)
                | (Ty::Float, Ty::Float)
                | (Ty::Rat, Ty::Rat)
                | (Ty::Bool, Ty::Bool)
                | (Ty::String, Ty::String)
                | (Ty::Keyword, Ty::Keyword)
                | (Ty::Bytes, Ty::Bytes)
                | (Ty::FloatArray, Ty::FloatArray)
                | (Ty::Regex, Ty::Regex)
                | (Ty::Never, Ty::Never) => true,
                (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
                (Ty::List(a), Ty::List(b))
                | (Ty::Set(a), Ty::Set(b))
                | (Ty::Neg(a), Ty::Neg(b)) => {
                    sink_compat_with_vars(u, a, b, param_count, bindings, ctx)
                }
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    sink_compat_with_vars(u, k1, k2, param_count, bindings, ctx)
                        && sink_compat_with_vars(u, v1, v2, param_count, bindings, ctx)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| sink_compat_with_vars(u, x, y, param_count, bindings, ctx)),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| sink_compat_with_vars(u, x, y, param_count, bindings, ctx))
                }
                (
                    Ty::Function {
                        arg: a1, ret: r1, ..
                    },
                    Ty::Function {
                        arg: a2, ret: r2, ..
                    },
                ) => {
                    sink_compat_with_vars(u, a1, a2, param_count, bindings, ctx)
                        && sink_compat_with_vars(u, r1, r2, param_count, bindings, ctx)
                }
                (Ty::Record(r1), Ty::Named(n2, a2)) => {
                    let (f1, t1) = r1.flatten();
                    if t1.is_none() {
                        return false;
                    }
                    let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                        return false;
                    };
                    if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                        return false;
                    }
                    for (k, v1) in &f1 {
                        let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                            return false;
                        };
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                            return true;
                        };
                        if !sink_compat_with_vars(u, v1, &v2, param_count, bindings, ctx) {
                            return false;
                        }
                    }
                    true
                }
                (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let (f1, t1) = r1.flatten();
                    let (f2, t2) = r2.flatten();
                    if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                        return false;
                    }
                    f1.iter().all(|(k, v1)| match f2.get(k) {
                        Some(v2) => sink_compat_with_vars(u, v1, v2, param_count, bindings, ctx),
                        None => t2.is_some(),
                    })
                }
                (
                    Ty::EffectHandle {
                        tag: t1,
                        arg: a1,
                        ret: r1,
                    },
                    Ty::EffectHandle {
                        tag: t2,
                        arg: a2,
                        ret: r2,
                    },
                ) => {
                    t1 == t2
                        && sink_compat_with_vars(u, a1, a2, param_count, bindings, ctx)
                        && sink_compat_with_vars(u, r1, r2, param_count, bindings, ctx)
                }
                (Ty::Union(_), _)
                | (_, Ty::Union(_))
                | (Ty::Intersection(_), _)
                | (_, Ty::Intersection(_)) => true,
                _ => false,
            }
        }

        for active in &self.traits.active_self_impls {
            *steps = steps.saturating_add(1);
            if *steps > MAX_SINK_SEARCH_STEPS || rep_ctx.budget == 0 {
                return true;
            }
            if active.trait_name == trait_name
                && (trait_name != "Eq"
                    || eq_sig_filter.matches_candidate(active.has_canonical_eq_sig))
            {
                let mut none_bindings = [];
                if sink_compat_with_vars(
                    self,
                    &active.skolem_target,
                    resolved,
                    0,
                    &mut none_bindings,
                    rep_ctx,
                ) {
                    return true;
                }
            }
        }

        for given in &self.traits.given_dicts {
            *steps = steps.saturating_add(1);
            if *steps > MAX_SINK_SEARCH_STEPS || rep_ctx.budget == 0 {
                return true;
            }
            if given.trait_name == trait_name
                && (trait_name != "Eq"
                    || eq_sig_filter.matches_candidate(given.has_canonical_eq_sig))
            {
                let g_ty = self.resolve_ty_bounded(&given.target_ty, &mut rep_ctx.budget);
                if rep_ctx.budget == 0 {
                    return true;
                }
                let mut none_bindings = [];
                if sink_compat_with_vars(
                    self,
                    &g_ty,
                    resolved,
                    0,
                    &mut none_bindings,
                    rep_ctx,
                ) {
                    return true;
                }
            }
        }

        let mut matched_conclusive_impl = false;
        if let Some(bucket) = self.traits.impl_by_trait.get(trait_name) {
            for &idx in bucket {
                let imp = &self.traits.impl_defs[idx];
                if trait_name == "Eq" && !eq_sig_filter.matches_candidate(imp.has_canonical_eq_sig)
                {
                    continue;
                }
                *steps = steps.saturating_add(1);
                if *steps > MAX_SINK_SEARCH_STEPS || rep_ctx.budget == 0 {
                    return true;
                }
                let mut bindings: Vec<Option<Ty>> = vec![None; imp.param_count];
                if sink_compat_with_vars(
                    self,
                    &imp.target_template,
                    resolved,
                    imp.param_count,
                    &mut bindings,
                    rep_ctx,
                ) {
                    if rep_ctx.budget == 0
                        || imp.has_escape_sink
                        || self.traits.active_impl_indices.contains(&idx)
                    {
                        return true;
                    }
                    let sub_hits_sink = imp.constraints.iter().any(
                        |(sub_trait, p_idxs, _, sub_eq_sig_filter)| {
                            let wildcard = Ty::Var(TyVarId(usize::MAX));
                            let sub_target = if p_idxs.len() == 1 {
                                bindings[p_idxs[0]].clone().unwrap_or(wildcard)
                            } else {
                                Ty::Tuple(
                                    p_idxs
                                        .iter()
                                        .map(|&i| {
                                            bindings[i].clone().unwrap_or_else(|| wildcard.clone())
                                        })
                                        .collect(),
                                )
                            };
                            self.wanted_may_hit_escape_sink_impl_resolved(
                                sub_trait,
                                &sub_target,
                                *sub_eq_sig_filter,
                                depth + 1,
                                steps,
                                rep_ctx,
                                visited_false,
                            )
                        },
                    );
                    if sub_hits_sink {
                        return true;
                    }
                    if self
                        .match_impl_target(
                            &imp.target_template,
                            imp.param_count,
                            imp.effect_param_count,
                            resolved,
                        )
                        .is_some()
                    {
                        matched_conclusive_impl = true;
                    }
                }
            }
        }

        // Only return `false` when a finalized non-sink `impl` (and all its
        // sub-constraints) conclusively matches `resolved`; otherwise a future
        // `impl` declared outside this scope could be a sink.
        if !matched_conclusive_impl {
            return true;
        }
        if let Some(k) = memo_key {
            visited_false.insert((trait_name.to_string(), eq_sig_filter, k));
        }

        false
    }
}

/// Zero-allocation head compatibility prefilter for `match_impl_target_inner`.
fn match_heads_compatible(
    u: &Unifier,
    tmpl: &Ty,
    param_count: usize,
    target: &Ty,
    depth: usize,
    budget: &mut usize,
) -> bool {
    if depth > 8 || *budget == 0 {
        return true;
    }
    *budget -= 1;
    match (tmpl, target) {
        (Ty::Var(id), _) if id.0 < param_count => true,
        (Ty::Unit, Ty::Unit)
        | (Ty::Int, Ty::Int)
        | (Ty::Float, Ty::Float)
        | (Ty::Rat, Ty::Rat)
        | (Ty::Bool, Ty::Bool)
        | (Ty::String, Ty::String)
        | (Ty::Keyword, Ty::Keyword)
        | (Ty::Bytes, Ty::Bytes)
        | (Ty::FloatArray, Ty::FloatArray)
        | (Ty::Regex, Ty::Regex)
        | (Ty::Never, Ty::Never) => true,
        (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
        (Ty::List(a), Ty::List(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::Neg(a), Ty::Neg(b)) => {
            match_heads_compatible(u, a, param_count, b, depth + 1, budget)
        }
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
            match_heads_compatible(u, k1, param_count, k2, depth + 1, budget)
                && match_heads_compatible(u, v1, param_count, v2, depth + 1, budget)
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return false;
            }
            for (x, y) in xs.iter().zip(ys.iter()) {
                if *budget == 0 {
                    return true;
                }
                if !match_heads_compatible(u, x, param_count, y, depth + 1, budget) {
                    return false;
                }
            }
            true
        }
        (Ty::Named(n1, a1), Ty::Named(n2, a2)) => {
            if a1.len() != a2.len() || !u.named_types_match(n1, n2) {
                return false;
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if *budget == 0 {
                    return true;
                }
                if !match_heads_compatible(u, x, param_count, y, depth + 1, budget) {
                    return false;
                }
            }
            true
        }
        (Ty::Union(_), Ty::Union(_))
        | (Ty::Intersection(_), Ty::Intersection(_))
        | (Ty::Record(_), Ty::Record(_))
        | (Ty::Record(_), Ty::Named(_, _))
        | (Ty::Variant(_), Ty::Variant(_))
        | (Ty::Function { .. }, Ty::Function { .. }) => true,
        _ => false,
    }
}

/// Zero-allocation head disjointness / identity fast-path for `impl_targets_overlap_with`.
fn overlap_heads_check(
    u: &Unifier,
    a: &Ty,
    b: &Ty,
    depth: usize,
    budget: &mut usize,
) -> Option<bool> {
    if depth > 8 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    match (a, b) {
        (Ty::Var(_), _)
        | (_, Ty::Var(_))
        | (Ty::Union(_), _)
        | (_, Ty::Union(_))
        | (Ty::Intersection(_), _)
        | (_, Ty::Intersection(_)) => None,
        (Ty::Unit, Ty::Unit)
        | (Ty::Int, Ty::Int)
        | (Ty::Float, Ty::Float)
        | (Ty::Rat, Ty::Rat)
        | (Ty::Bool, Ty::Bool)
        | (Ty::String, Ty::String)
        | (Ty::Keyword, Ty::Keyword)
        | (Ty::Bytes, Ty::Bytes)
        | (Ty::FloatArray, Ty::FloatArray)
        | (Ty::Regex, Ty::Regex)
        | (Ty::Never, Ty::Never) => Some(true),
        (Ty::Singleton(s1), Ty::Singleton(s2)) => Some(s1 == s2),
        (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) | (Ty::Neg(x), Ty::Neg(y)) => {
            overlap_heads_check(u, x, y, depth + 1, budget)
        }
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
            let rk = overlap_heads_check(u, k1, k2, depth + 1, budget);
            if rk == Some(false) {
                return Some(false);
            }
            let rv = overlap_heads_check(u, v1, v2, depth + 1, budget);
            if rv == Some(false) {
                return Some(false);
            }
            if rk == Some(true) && rv == Some(true) {
                Some(true)
            } else {
                None
            }
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return Some(false);
            }
            let mut all_true = true;
            for (x, y) in xs.iter().zip(ys.iter()) {
                if *budget == 0 {
                    return None;
                }
                match overlap_heads_check(u, x, y, depth + 1, budget) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            if all_true { Some(true) } else { None }
        }
        (Ty::Named(n1, a1), Ty::Named(n2, a2)) => {
            if a1.len() != a2.len() || !u.named_types_match(n1, n2) {
                return Some(false);
            }
            let mut all_true = true;
            for (x, y) in a1.iter().zip(a2.iter()) {
                if *budget == 0 {
                    return None;
                }
                match overlap_heads_check(u, x, y, depth + 1, budget) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_true = false,
                }
            }
            if all_true { Some(true) } else { None }
        }
        (Ty::Record(_), Ty::Record(_))
        | (Ty::Record(_), Ty::Named(_, _))
        | (Ty::Named(_, _), Ty::Record(_))
        | (Ty::Variant(_), Ty::Variant(_))
        | (Ty::Function { .. }, Ty::Function { .. }) => None,
        (Ty::EffectHandle { tag: t1, .. }, Ty::EffectHandle { tag: t2, .. }) => {
            if t1 != t2 { Some(false) } else { None }
        }
        _ => Some(false),
    }
}

/// Coherence overlap check: returns `true` if there exists ANY substitution of
/// `a`'s parameters (`0..a_params`) and `b`'s parameters (`0..b_params`) that
/// makes `a` and `b` equal (e.g. `Int` & `Int`, `[a]` & `[Int]`, `Tree a` & `Tree b`).
fn impl_targets_overlap_with(
    u: &Unifier,
    a: &Ty,
    a_params: usize,
    b: &Ty,
    b_params: usize,
) -> bool {
    let mut head_budget: usize = 64;
    if let Some(res) = overlap_heads_check(u, a, b, 0, &mut head_budget) {
        return res;
    }
    let total = a_params + b_params;
    let mut subst: Vec<Option<Ty>> = vec![None; total];

    fn shift_vars(ty: &Ty, offset: usize, limit: usize) -> Ty {
        match ty {
            Ty::Var(id) if id.0 < limit => Ty::Var(TyVarId(id.0 + offset)),
            Ty::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| shift_vars(x, offset, limit)).collect()),
            Ty::Union(xs) => Ty::Union(xs.iter().map(|x| shift_vars(x, offset, limit)).collect()),
            Ty::Intersection(xs) => {
                Ty::Intersection(xs.iter().map(|x| shift_vars(x, offset, limit)).collect())
            }
            Ty::Neg(e) => Ty::Neg(Box::new(shift_vars(e, offset, limit))),
            Ty::List(e) => Ty::List(Box::new(shift_vars(e, offset, limit))),
            Ty::Set(e) => Ty::Set(Box::new(shift_vars(e, offset, limit))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(shift_vars(k, offset, limit)),
                Box::new(shift_vars(v, offset, limit)),
            ),
            Ty::Named(n, args) => Ty::Named(
                n.clone(),
                args.iter().map(|x| shift_vars(x, offset, limit)).collect(),
            ),
            Ty::Record(row) => {
                let (fs, t) = row.flatten();
                let mapped: BTreeMap<String, Ty> = fs
                    .into_iter()
                    .map(|(k, v)| (k, shift_vars(&v, offset, limit)))
                    .collect();
                Ty::Record(FieldRow::from_fields(mapped, t))
            }
            Ty::Variant(row) => {
                let (fs, t) = row.flatten();
                let mapped: BTreeMap<String, Ty> = fs
                    .into_iter()
                    .map(|(k, v)| (k, shift_vars(&v, offset, limit)))
                    .collect();
                Ty::Variant(FieldRow::from_fields(mapped, t))
            }
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag: tag.clone(),
                arg: Box::new(shift_vars(arg, offset, limit)),
                ret: Box::new(shift_vars(ret, offset, limit)),
            },
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(shift_vars(arg, offset, limit)),
                ret: Box::new(shift_vars(ret, offset, limit)),
                effect: effect.clone(),
            },
            other => other.clone(),
        }
    }

    fn prune_ref<'a>(ty: &'a Ty, subst: &'a [Option<Ty>]) -> Option<&'a Ty> {
        let mut cur = ty;
        let mut followed = false;
        for _ in 0..64 {
            if let Ty::Var(id) = cur {
                if let Some(Some(next)) = subst.get(id.0) {
                    cur = next;
                    followed = true;
                    continue;
                }
            }
            break;
        }
        if followed { Some(cur) } else { None }
    }

    fn occurs_inner(
        var: usize,
        ty: &Ty,
        subst: &[Option<Ty>],
        visited: &mut HashSet<usize>,
    ) -> bool {
        let cur = match prune_ref(ty, subst) {
            Some(bound) => {
                if let Ty::Var(orig) = ty {
                    if !visited.insert(orig.0) {
                        return false;
                    }
                }
                bound
            }
            None => ty,
        };
        match cur {
            Ty::Var(id) => id.0 == var,
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                xs.iter().any(|x| occurs_inner(var, x, subst, visited))
            }
            Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => occurs_inner(var, e, subst, visited),
            Ty::Map(k, v) => {
                occurs_inner(var, k, subst, visited) || occurs_inner(var, v, subst, visited)
            }
            Ty::Named(_, args) => args.iter().any(|x| occurs_inner(var, x, subst, visited)),
            Ty::Record(r) | Ty::Variant(r) => {
                let mut cur_r = r;
                while let FieldRow::Extend { ty: v, tail, .. } = cur_r {
                    if occurs_inner(var, v, subst, visited) {
                        return true;
                    }
                    cur_r = tail;
                }
                false
            }
            Ty::EffectHandle { arg, ret, .. } | Ty::Function { arg, ret, .. } => {
                occurs_inner(var, arg, subst, visited) || occurs_inner(var, ret, subst, visited)
            }
            _ => false,
        }
    }

    fn occurs(var: usize, ty: &Ty, subst: &[Option<Ty>]) -> bool {
        let mut visited = HashSet::new();
        occurs_inner(var, ty, subst, &mut visited)
    }

    fn flatten_set_members(
        ty: &Ty,
        is_union: bool,
        subst: &[Option<Ty>],
        out: &mut Vec<Ty>,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if !ctx.tick() {
            return false;
        }
        let p_ref = prune_ref(ty, subst).unwrap_or(ty);
        match p_ref {
            Ty::Union(ms) if is_union => {
                for m in ms {
                    if !flatten_set_members(m, is_union, subst, out, ctx) {
                        return false;
                    }
                }
                true
            }
            Ty::Intersection(ms) if !is_union => {
                for m in ms {
                    if !flatten_set_members(m, is_union, subst, out, ctx) {
                        return false;
                    }
                }
                true
            }
            other => {
                if !Unifier::charge_ty_rep_nodes(other, ctx) {
                    return false;
                }
                out.push(other.clone());
                true
            }
        }
    }

    fn unify_unordered_set(
        u: &Unifier,
        xs: &[Ty],
        ys: &[Ty],
        is_union: bool,
        subst: &mut [Option<Ty>],
        ctx: &mut RepWalkCtx,
    ) -> bool {
        let mut flat_x = Vec::new();
        for x in xs {
            if !flatten_set_members(x, is_union, subst, &mut flat_x, ctx) {
                return true;
            }
        }
        let mut flat_y = Vec::new();
        for y in ys {
            if !flatten_set_members(y, is_union, subst, &mut flat_y, ctx) {
                return true;
            }
        }
        let mut x_vars: Vec<usize> = Vec::new();
        let mut x_conc: Vec<Ty> = Vec::new();
        for x in flat_x {
            if let Ty::Var(id) = x {
                if id.0 < subst.len() {
                    x_vars.push(id.0);
                    continue;
                }
            }
            x_conc.push(x);
        }
        let mut y_vars: Vec<usize> = Vec::new();
        let mut y_conc: Vec<Ty> = Vec::new();
        for y in flat_y {
            if let Ty::Var(id) = y {
                if id.0 < subst.len() {
                    y_vars.push(id.0);
                    continue;
                }
            }
            y_conc.push(y);
        }
        if x_conc.len() > 8 || y_conc.len() > 8 {
            if !x_vars.is_empty() || !y_vars.is_empty() {
                return true;
            }
            return x_conc.len() == y_conc.len()
                && x_conc
                    .iter()
                    .zip(y_conc.iter())
                    .all(|(x, y)| unify_pair(u, x, y, subst, ctx));
        }

        #[allow(clippy::too_many_arguments)]
        fn bt_y(
            u: &Unifier,
            yi: usize,
            x_conc: &[Ty],
            y_conc: &[Ty],
            y_matched: &[bool],
            x_vars: &[usize],
            y_vars: &[usize],
            x_leftover: &[Ty],
            y_leftover: &mut Vec<Ty>,
            is_union: bool,
            subst: &mut [Option<Ty>],
            budget: &mut usize,
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if *budget == 0 || ctx.budget == 0 {
                // Fail closed (assume overlap) to preserve coherence soundness and cap compile time.
                return true;
            }
            *budget -= 1;
            if yi == y_conc.len() {
                let saved = subst.to_vec();
                if x_vars.len() == 1 && y_vars.is_empty() && !y_leftover.is_empty() {
                    let combined = if y_leftover.len() == 1 {
                        y_leftover[0].clone()
                    } else if is_union {
                        Ty::union(y_leftover.clone())
                    } else {
                        Ty::intersection(y_leftover.clone())
                    };
                    if !Unifier::charge_ty_rep_nodes(&combined, ctx) {
                        return true;
                    }
                    if !unify_pair(u, &Ty::Var(TyVarId(x_vars[0])), &combined, subst, ctx) {
                        subst.clone_from_slice(&saved);
                        return false;
                    }
                }
                if y_vars.len() == 1 && x_vars.is_empty() && !x_leftover.is_empty() {
                    let combined = if x_leftover.len() == 1 {
                        x_leftover[0].clone()
                    } else if is_union {
                        Ty::union(x_leftover.to_vec())
                    } else {
                        Ty::intersection(x_leftover.to_vec())
                    };
                    if !Unifier::charge_ty_rep_nodes(&combined, ctx) {
                        return true;
                    }
                    if !unify_pair(u, &Ty::Var(TyVarId(y_vars[0])), &combined, subst, ctx) {
                        subst.clone_from_slice(&saved);
                        return false;
                    }
                }
                return true;
            }
            if y_matched[yi] {
                return bt_y(
                    u,
                    yi + 1,
                    x_conc,
                    y_conc,
                    y_matched,
                    x_vars,
                    y_vars,
                    x_leftover,
                    y_leftover,
                    is_union,
                    subst,
                    budget,
                    ctx,
                );
            }
            let saved = subst.to_vec();
            for x in x_conc {
                if *budget == 0 || ctx.budget == 0 {
                    return true;
                }
                if unify_pair(u, x, &y_conc[yi], subst, ctx)
                    && bt_y(
                        u,
                        yi + 1,
                        x_conc,
                        y_conc,
                        y_matched,
                        x_vars,
                        y_vars,
                        x_leftover,
                        y_leftover,
                        is_union,
                        subst,
                        budget,
                        ctx,
                    )
                {
                    return true;
                }
                subst.clone_from_slice(&saved);
            }
            if !x_vars.is_empty() {
                y_leftover.push(y_conc[yi].clone());
                let ok = bt_y(
                    u,
                    yi + 1,
                    x_conc,
                    y_conc,
                    y_matched,
                    x_vars,
                    y_vars,
                    x_leftover,
                    y_leftover,
                    is_union,
                    subst,
                    budget,
                    ctx,
                );
                y_leftover.pop();
                if ok {
                    return true;
                }
                subst.clone_from_slice(&saved);
            }
            false
        }

        #[allow(clippy::too_many_arguments)]
        fn bt_x(
            u: &Unifier,
            xi: usize,
            x_conc: &[Ty],
            y_conc: &[Ty],
            y_matched: &mut [bool],
            x_vars: &[usize],
            y_vars: &[usize],
            x_leftover: &mut Vec<Ty>,
            is_union: bool,
            subst: &mut [Option<Ty>],
            budget: &mut usize,
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if *budget == 0 || ctx.budget == 0 {
                // Fail closed (assume overlap) to preserve coherence soundness and cap compile time.
                return true;
            }
            *budget -= 1;
            if xi == x_conc.len() {
                let mut y_leftover = Vec::new();
                return bt_y(
                    u,
                    0,
                    x_conc,
                    y_conc,
                    y_matched,
                    x_vars,
                    y_vars,
                    x_leftover,
                    &mut y_leftover,
                    is_union,
                    subst,
                    budget,
                    ctx,
                );
            }
            let saved = subst.to_vec();
            // Try unmatched `y_conc` entries first so valid bijections succeed immediately.
            for pass in 0..2 {
                for yj in 0..y_conc.len() {
                    if (pass == 0) == y_matched[yj] {
                        continue;
                    }
                    if *budget == 0 || ctx.budget == 0 {
                        return true;
                    }
                    if unify_pair(u, &x_conc[xi], &y_conc[yj], subst, ctx) {
                        let prev_m = y_matched[yj];
                        y_matched[yj] = true;
                        if bt_x(
                            u,
                            xi + 1,
                            x_conc,
                            y_conc,
                            y_matched,
                            x_vars,
                            y_vars,
                            x_leftover,
                            is_union,
                            subst,
                            budget,
                            ctx,
                        ) {
                            return true;
                        }
                        y_matched[yj] = prev_m;
                    }
                    subst.clone_from_slice(&saved);
                }
            }
            if !y_vars.is_empty() {
                x_leftover.push(x_conc[xi].clone());
                let ok = bt_x(
                    u,
                    xi + 1,
                    x_conc,
                    y_conc,
                    y_matched,
                    x_vars,
                    y_vars,
                    x_leftover,
                    is_union,
                    subst,
                    budget,
                    ctx,
                );
                x_leftover.pop();
                if ok {
                    return true;
                }
                subst.clone_from_slice(&saved);
            }
            false
        }

        let mut y_matched = vec![false; y_conc.len()];
        let mut x_leftover = Vec::new();
        let mut budget = 512usize;
        bt_x(
            u,
            0,
            &x_conc,
            &y_conc,
            &mut y_matched,
            &x_vars,
            &y_vars,
            &mut x_leftover,
            is_union,
            subst,
            &mut budget,
            ctx,
        )
    }

    fn unify_pair(
        u: &Unifier,
        t1: &Ty,
        t2: &Ty,
        subst: &mut [Option<Ty>],
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if !ctx.tick() {
            return true;
        }
        let p1: alloc::borrow::Cow<'_, Ty> = match prune_ref(t1, subst) {
            Some(bound) => {
                if !Unifier::charge_ty_rep_nodes(bound, ctx) {
                    return true;
                }
                alloc::borrow::Cow::Owned(bound.clone())
            }
            None => alloc::borrow::Cow::Borrowed(t1),
        };
        let p2: alloc::borrow::Cow<'_, Ty> = match prune_ref(t2, subst) {
            Some(bound) => {
                if !Unifier::charge_ty_rep_nodes(bound, ctx) {
                    return true;
                }
                alloc::borrow::Cow::Owned(bound.clone())
            }
            None => alloc::borrow::Cow::Borrowed(t2),
        };
        match (p1.as_ref(), p2.as_ref()) {
            (Ty::Var(i1), Ty::Var(i2)) if i1 == i2 => true,
            (Ty::Var(id), other) if id.0 < subst.len() => {
                if occurs(id.0, other, subst) {
                    return false;
                }
                if !Unifier::charge_ty_rep_nodes(other, ctx) {
                    return true;
                }
                subst[id.0] = Some(other.clone());
                true
            }
            (other, Ty::Var(id)) if id.0 < subst.len() => {
                if occurs(id.0, other, subst) {
                    return false;
                }
                if !Unifier::charge_ty_rep_nodes(other, ctx) {
                    return true;
                }
                subst[id.0] = Some(other.clone());
                true
            }
            (Ty::Unit, Ty::Unit)
            | (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Rat, Ty::Rat)
            | (Ty::Bool, Ty::Bool)
            | (Ty::String, Ty::String)
            | (Ty::Keyword, Ty::Keyword)
            | (Ty::Bytes, Ty::Bytes)
            | (Ty::FloatArray, Ty::FloatArray)
            | (Ty::Regex, Ty::Regex)
            | (Ty::Never, Ty::Never) => true,
            (Ty::Singleton(s1), Ty::Singleton(s2)) => s1 == s2,
            (Ty::List(x), Ty::List(y))
            | (Ty::Set(x), Ty::Set(y))
            | (Ty::Neg(x), Ty::Neg(y)) => unify_pair(u, x, y, subst, ctx),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                unify_pair(u, k1, k2, subst, ctx) && unify_pair(u, v1, v2, subst, ctx)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                .iter()
                .zip(ys.iter())
                .all(|(x, y)| unify_pair(u, x, y, subst, ctx)),
            (Ty::Union(xs), Ty::Union(ys)) => unify_unordered_set(u, xs, ys, true, subst, ctx),
            (Ty::Union(xs), other) => {
                unify_unordered_set(u, xs, core::slice::from_ref(other), true, subst, ctx)
            }
            (other, Ty::Union(ys)) => {
                unify_unordered_set(u, core::slice::from_ref(other), ys, true, subst, ctx)
            }
            (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                unify_unordered_set(u, xs, ys, false, subst, ctx)
            }
            (Ty::Intersection(xs), other) => {
                unify_unordered_set(u, xs, core::slice::from_ref(other), false, subst, ctx)
            }
            (other, Ty::Intersection(ys)) => {
                unify_unordered_set(u, core::slice::from_ref(other), ys, false, subst, ctx)
            }
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
            {
                a1.iter()
                    .zip(a2.iter())
                    .all(|(x, y)| unify_pair(u, x, y, subst, ctx))
            }
            (Ty::Record(r1), Ty::Named(n2, a2)) | (Ty::Named(n2, a2), Ty::Record(r1)) => {
                let (f1, t1) = r1.flatten();
                if t1.is_none() {
                    return false;
                }
                let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(n2) else {
                    return false;
                };
                if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                    return false;
                }
                for (k, v1) in &f1 {
                    let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                        return false;
                    };
                    let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0, ctx) else {
                        return true;
                    };
                    if !unify_pair(u, v1, &v2, subst, ctx) {
                        return false;
                    }
                }
                true
            }
            (Ty::Record(r1), Ty::Record(r2)) => {
                let (f1, t1) = r1.flatten();
                let (f2, t2) = r2.flatten();
                if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                    return false;
                }
                for (k, v1) in &f1 {
                    if let Some(v2) = f2.get(k) {
                        if !unify_pair(u, v1, v2, subst, ctx) {
                            return false;
                        }
                    } else if t2.is_none() {
                        return false;
                    }
                }
                for k in f2.keys() {
                    if !f1.contains_key(k) && t1.is_none() {
                        return false;
                    }
                }
                true
            }
            (
                Ty::Function {
                    arg: a1, ret: r1, ..
                },
                Ty::Function {
                    arg: a2, ret: r2, ..
                },
            ) => unify_pair(u, a1, a2, subst, ctx) && unify_pair(u, r1, r2, subst, ctx),
            (Ty::Variant(r1), Ty::Variant(r2)) => {
                let (f1, t1) = r1.flatten();
                let (f2, t2) = r2.flatten();
                if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                    return false;
                }
                for (k, v1) in &f1 {
                    if let Some(v2) = f2.get(k) {
                        if !unify_pair(u, v1, v2, subst, ctx) {
                            return false;
                        }
                    } else if t2.is_none() {
                        return false;
                    }
                }
                for k in f2.keys() {
                    if !f1.contains_key(k) && t1.is_none() {
                        return false;
                    }
                }
                true
            }
            (
                Ty::EffectHandle {
                    tag: t1,
                    arg: a1,
                    ret: r1,
                },
                Ty::EffectHandle {
                    tag: t2,
                    arg: a2,
                    ret: r2,
                },
            ) => {
                t1 == t2
                    && unify_pair(u, a1, a2, subst, ctx)
                    && unify_pair(u, r1, r2, subst, ctx)
            }
            _ => false,
        }
    }

    let mut ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
    let b_shifted = shift_vars(b, a_params, b_params);
    unify_pair(u, a, &b_shifted, &mut subst, &mut ctx)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn head_prefilters_enforce_node_budget_on_wide_tuples() {
        let meta = crate::compiler::hoist::HoistMeta::default();
        let unifier = Unifier::new(&meta);

        let mut wide_a = vec![Ty::Int; 100];
        let mut wide_b = vec![Ty::Int; 100];
        // Mismatch placed past the 64-node prefilter cap must return
        // conservative results once the budget hits zero.
        wide_b[99] = Ty::String;
        let tup_a = Ty::Tuple(wide_a.clone());
        let tup_b = Ty::Tuple(wide_b);

        let mut m_budget = 64usize;
        assert!(
            match_heads_compatible(&unifier, &tup_a, 0, &tup_b, 0, &mut m_budget),
            "match_heads_compatible must return conservative true on budget exhaustion"
        );
        assert_eq!(m_budget, 0);

        let mut o_budget = 64usize;
        assert_eq!(
            overlap_heads_check(&unifier, &tup_a, &tup_b, 0, &mut o_budget),
            None,
            "overlap_heads_check must return conservative None on budget exhaustion"
        );
        assert_eq!(o_budget, 0);

        // Arity mismatch still rejects immediately in O(1).
        wide_a.push(Ty::Int);
        let tup_wider = Ty::Tuple(wide_a);
        let mut arity_budget = 64usize;
        assert!(!match_heads_compatible(
            &unifier,
            &tup_a,
            0,
            &tup_wider,
            0,
            &mut arity_budget
        ));
        assert_eq!(arity_budget, 63);

        let mut arity_o_budget = 64usize;
        assert_eq!(
            overlap_heads_check(&unifier, &tup_a, &tup_wider, 0, &mut arity_o_budget),
            Some(false)
        );
        assert_eq!(arity_o_budget, 63);
    }

    #[test]
    fn audit_r2_recursive_alias_eq_rolls_back_reduce_ctx() {
        use crate::common::{Source, Span, TyVarId};
        use crate::compiler::interface::PortableTypeExpr;
        use crate::compiler::unify::{AdtDef, RecordDef, TypeDef};

        let meta = crate::compiler::hoist::HoistMeta::default();
        let mut u = Unifier::new(&meta);
        let src = Source::source("");
        let span = Span::point(&src, 0);

        let mut opt_ctors = BTreeMap::new();
        opt_ctors.insert("Some".to_string(), Some(PortableTypeExpr::Var(0)));
        opt_ctors.insert("None".to_string(), None);
        let opt_def = TypeDef::Adt(AdtDef {
            name: "Option".to_string(),
            qualified_name: "Option".to_string(),
            param_count: 1,
            constructors: opt_ctors,
            ctor_order: vec!["Some".to_string(), "None".to_string()],
            is_opaque: false,
            sealed: false,
        });
        u.scopes
            .canonical_type_defs
            .insert("Option".to_string(), opt_def.clone());
        u.scopes
            .type_defs
            .insert("Option".to_string(), opt_def);

        let node_def = TypeDef::Record(RecordDef {
            name: "Node".to_string(),
            qualified_name: "Node".to_string(),
            param_count: 1,
            fields: vec![
                ("v".to_string(), PortableTypeExpr::Var(0)),
                (
                    "next".to_string(),
                    PortableTypeExpr::Named(
                        "Option".to_string(),
                        vec![PortableTypeExpr::Named(
                            "Alias".to_string(),
                            vec![PortableTypeExpr::Var(0)],
                        )],
                    ),
                ),
            ],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        let alias_def = TypeDef::Alias {
            name: "Alias".to_string(),
            qualified_name: "Alias".to_string(),
            param_count: 1,
            target: PortableTypeExpr::Named("Node".to_string(), vec![PortableTypeExpr::Var(0)]),
        };
        u.scopes
            .canonical_type_defs
            .insert("Node".to_string(), node_def.clone());
        u.scopes
            .type_defs
            .insert("Node".to_string(), node_def);
        u.scopes
            .canonical_type_defs
            .insert("Alias".to_string(), alias_def.clone());
        u.scopes
            .type_defs
            .insert("Alias".to_string(), alias_def);

        let var_ty = u.fresh_ty_var(VarKind::Any);
        let Ty::Var(tv_id) = var_ty else {
            panic!("expected fresh type variable");
        };
        let mut gen_set: HashSet<TyVarId> = HashSet::new();
        gen_set.insert(tv_id);
        let gen_row_set: HashSet<RowVarId> = HashSet::new();
        let mut abstracted = Vec::new();
        let mut reduce = ReduceCtx {
            gen_set: &gen_set,
            gen_row_set: &gen_row_set,
            allow_abstract: true,
            allow_existing_abstract: true,
            abstracted: &mut abstracted,
            used_abstracted: false,
        };
        let mut eq_ctx = EqSolveCtx {
            eq_sig_filter: EqSigFilter::CanonicalOnly,
            ..EqSolveCtx::default()
        };
        let target = Ty::Named("Alias".to_string(), vec![var_ty]);

        let solved = u
            .solve_constraint_inner(
                "Eq",
                &target,
                None,
                None,
                Some(&mut reduce),
                &span,
                0,
                &mut eq_ctx,
            )
            .expect("recursive alias Eq solve should return Ok(None), not Err");
        assert!(
            solved.is_none(),
            "recursive alias over generic record must not synthesize canonical Eq"
        );
        assert!(
            reduce.abstracted.is_empty(),
            "ReduceCtx.abstracted must be rolled back on rejected recursive alias cycle"
        );
        assert!(
            !reduce.used_abstracted,
            "ReduceCtx.used_abstracted must be restored on rejected recursive alias cycle"
        );
    }

    #[test]
    fn audit_r8_closed_variant_has_potential_impl_eq() {
        use crate::common::{EffectRow, FieldRow, Source, Span};

        let meta = crate::compiler::hoist::HoistMeta::default();
        let mut u = Unifier::new(&meta);
        let src = Source::source("");
        let span = Span::point(&src, 0);

        let a_var = u.fresh_ty_var(VarKind::Any);
        let mut closed_poly_fields = BTreeMap::new();
        closed_poly_fields.insert("Ok".to_string(), a_var);
        closed_poly_fields.insert("Code".to_string(), Ty::Int);
        let closed_poly_variant = Ty::Variant(FieldRow::from_fields(closed_poly_fields, None));
        assert!(
            u.has_potential_impl_for("Eq", &closed_poly_variant, 0, EqSigFilter::CanonicalOnly),
            "R8-B-LOW-2: closed Ty::Variant with Eq-compatible and unbound payloads must have potential Eq impl"
        );

        let mut closed_concrete_fields = BTreeMap::new();
        closed_concrete_fields.insert("Num".to_string(), Ty::Int);
        closed_concrete_fields.insert("Tag".to_string(), Ty::String);
        let closed_concrete_variant =
            Ty::Variant(FieldRow::from_fields(closed_concrete_fields, None));
        assert!(
            u.has_potential_impl_for("Eq", &closed_concrete_variant, 0, EqSigFilter::CanonicalOnly),
            "R8-B-LOW-2: closed Ty::Variant with Eq payloads must have potential Eq impl"
        );
        let solved = u
            .solve_constraint(
                "Eq",
                &closed_concrete_variant,
                None,
                None,
                EqSigFilter::CanonicalOnly,
                &span,
                0,
            )
            .expect("closed structural variant Eq solve must succeed");
        assert!(
            matches!(solved, Some((DictExpr::CanonicalEq, SolveSinkKind::None))),
            "R8-B-LOW-2: closed structural variant Eq must solve to CanonicalEq, got: {:?}",
            solved
        );

        let mut closed_fn_fields = BTreeMap::new();
        closed_fn_fields.insert("Ok".to_string(), u.fresh_ty_var(VarKind::Any));
        closed_fn_fields.insert(
            "Fn".to_string(),
            Ty::Function {
                arg: Box::new(Ty::Int),
                ret: Box::new(Ty::Int),
                effect: EffectRow::Empty,
            },
        );
        let closed_fn_variant = Ty::Variant(FieldRow::from_fields(closed_fn_fields, None));
        assert!(
            !u.has_potential_impl_for("Eq", &closed_fn_variant, 0, EqSigFilter::CanonicalOnly),
            "R8-B-LOW-2: closed Ty::Variant containing a function payload must not have potential Eq impl"
        );

        let open_tail = u.fresh_field_row_var();
        let mut open_fields = BTreeMap::new();
        open_fields.insert("Num".to_string(), Ty::Int);
        let open_variant = Ty::Variant(FieldRow::from_fields(open_fields, Some(open_tail)));
        assert!(
            !u.has_potential_impl_for("Eq", &open_variant, 0, EqSigFilter::CanonicalOnly),
            "R8-B-LOW-2: open Ty::Variant row must not have potential Eq impl"
        );
    }

    #[test]
    fn r11_deferred_key_truncation_and_eq_overlap_budget_propagation() {
        use crate::common::{Source, Span};
        use crate::compiler::hoist::HoistMeta;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // 1. [R11-A-LOW-1] Oversized deferred types in `dict_expr_dispatch_key_canon`
        //    stay bounded and append `#trunc:{cid}` so distinct truncated constraints
        //    fail closed as distinct instead of colliding.
        let mut big_a_elems = vec![Ty::Int; 300];
        let mut big_b_elems = vec![Ty::Int; 300];
        big_a_elems[299] = Ty::Bool;
        big_b_elems[299] = Ty::String;
        u.traits.wanted_stack.last_mut().unwrap().push(WantedConstraint {
            id: 101,
            origin_id: 101,
            trait_name: "Eq".to_string(),
            ty: Ty::Tuple(big_a_elems),
            effect: None,
            method_name: None,
            method_ty: None,
            eq_sig_filter: EqSigFilter::CanonicalOnly,
            span: span.clone(),
        });
        u.traits.wanted_stack.last_mut().unwrap().push(WantedConstraint {
            id: 202,
            origin_id: 202,
            trait_name: "Eq".to_string(),
            ty: Ty::Tuple(big_b_elems),
            effect: None,
            method_name: None,
            method_ty: None,
            eq_sig_filter: EqSigFilter::CanonicalOnly,
            span: span.clone(),
        });
        u.traits.wanted_stack.last_mut().unwrap().push(WantedConstraint {
            id: 303,
            origin_id: 303,
            trait_name: "Eq".to_string(),
            ty: Ty::Int,
            effect: None,
            method_name: None,
            method_ty: None,
            eq_sig_filter: EqSigFilter::CanonicalOnly,
            span: span.clone(),
        });
        u.traits.wanted_stack.last_mut().unwrap().push(WantedConstraint {
            id: 404,
            origin_id: 404,
            trait_name: "Eq".to_string(),
            ty: Ty::Int,
            effect: None,
            method_name: None,
            method_ty: None,
            eq_sig_filter: EqSigFilter::CanonicalOnly,
            span: span.clone(),
        });
        let param_canon = HashMap::new();
        let (k1, d1) = u.dict_expr_dispatch_key_canon(&DictExpr::Deferred(101), &param_canon);
        let (k2, d2) = u.dict_expr_dispatch_key_canon(&DictExpr::Deferred(202), &param_canon);
        assert!(
            k1.ends_with("#trunc:101") && k2.ends_with("#trunc:202"),
            "oversized deferred keys must fail closed with #trunc:cid, got: {} vs {}",
            k1,
            k2
        );
        assert_ne!(k1, k2, "distinct truncated deferred constraints must not collide");
        assert!(k1.len() <= 280 && d1.len() <= 280 && d2.len() <= 280);

        let (ks1, _) = u.dict_expr_dispatch_key_canon(&DictExpr::Deferred(303), &param_canon);
        let (ks2, _) = u.dict_expr_dispatch_key_canon(&DictExpr::Deferred(404), &param_canon);
        assert_eq!(
            ks1, ks2,
            "small identical deferred constraints must still produce identical keys"
        );
        assert!(!ks1.contains("#trunc:"));

        // 2. [R11-A-HIGH-3] `canonical_eq_impl_overlaps_target`:
        //    - disjoint heads reject in O(1) with 0 unify_steps spent,
        //    - wildcard `Ty::Var` short-circuits in O(1) with zero cloning,
        //    - matching concrete wide targets propagate `RepWalkCtx` work into `unify_steps`,
        //    - near `MAX_UNIFY_STEPS` fails closed cleanly with complexity limit error.
        let box_b_def = crate::compiler::unify::TypeDef::Record(crate::compiler::unify::RecordDef {
            name: "BoxB".to_string(),
            qualified_name: "BoxB".to_string(),
            param_count: 1,
            fields: vec![("val".to_string(), PortableTypeExpr::Var(0))],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        u.scopes
            .canonical_type_defs
            .insert("BoxB".to_string(), box_b_def.clone());
        u.scopes.type_defs.insert("BoxB".to_string(), box_b_def);
        u.scopes.variance_epoch += 1;

        let wide_inner = Ty::Tuple(vec![Ty::Int; 300]);
        let imp_disjoint = Ty::Named("BoxA".to_string(), vec![Ty::Var(TyVarId(0))]);
        let norm_target = Ty::Named("BoxB".to_string(), vec![wide_inner.clone()]);
        let steps_before_disjoint = u.limits.unify_steps;
        let disjoint_res = u
            .canonical_eq_impl_overlaps_target(&imp_disjoint, &norm_target, &span)
            .expect("disjoint head overlap check must succeed");
        assert!(!disjoint_res);
        assert_eq!(
            u.limits.unify_steps, steps_before_disjoint,
            "O(1) disjoint head pre-check must not walk or clone wide target"
        );

        let imp_var = Ty::Named("BoxB".to_string(), vec![Ty::Var(TyVarId(0))]);
        let steps_before_var = u.limits.unify_steps;
        let var_res = u
            .canonical_eq_impl_overlaps_target(&imp_var, &norm_target, &span)
            .expect("wildcard head overlap check must succeed");
        assert!(var_res);
        assert!(
            u.limits.unify_steps - steps_before_var < 20,
            "stateless wildcard overlap must match in O(1) without walking wide target, spent {}",
            u.limits.unify_steps - steps_before_var
        );

        let imp_match = Ty::Named("BoxB".to_string(), vec![wide_inner]);
        let steps_before_match = u.limits.unify_steps;
        let match_res = u
            .canonical_eq_impl_overlaps_target(&imp_match, &norm_target, &span)
            .expect("matching wide target overlap check within budget must succeed");
        assert!(match_res);
        assert!(
            u.limits.unify_steps - steps_before_match >= 300,
            "matching head overlap check must propagate consumed steps to unify_steps, spent {}",
            u.limits.unify_steps - steps_before_match
        );

        u.limits.unify_steps = crate::compiler::unify::MAX_UNIFY_STEPS - 50;
        let err = u
            .canonical_eq_impl_overlaps_target(&imp_match, &norm_target, &span)
            .expect_err("overlap check exceeding MAX_UNIFY_STEPS must fail closed");
        assert!(
            err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            err.reason()
        );
    }

    #[test]
    fn r11_step4_overlap_more_recent_specialized_eq_impls() {
        use crate::common::{Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::interface::ModuleId;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // Helper pushing a generic canonical `impl Eq` at an older bucket slot
        // followed by a specialized non-prelude canonical `impl Eq` at a newer slot.
        let make_impl = |target_template: Ty,
                         param_count: usize,
                         constraints: Vec<(String, Vec<usize>, ConstraintEffect, EqSigFilter)>,
                         dict_field: &str,
                         sym_id: usize,
                         is_canonical_eq: bool| {
            Arc::new(ImplDef {
                trait_name: "Eq".to_string(),
                target_template,
                param_count,
                effect_param_count: 0,
                effect_tags: Vec::new(),
                effect_tail_var: None,
                constraints,
                access: DictAccess::Local(UniqueSymbol(sym_id)),
                dict_field_name: dict_field.to_string(),
                origin: (ModuleId::LOCAL, dict_field.to_string()),
                has_escape_sink: false,
                is_canonical_eq,
                has_canonical_eq_sig: true,
            })
        };

        let mut u = Unifier::new(&meta);
        // Register nominal definitions for `Option` (empty-inhabited via `None`),
        // `Queue` (empty-inhabited via `List[a]` fields), and `Wrap` (provably
        // uninhabited at `Never`, so `Wrap[String]` is genuinely disjoint from `Wrap[Int]`).
        let mut opt_ctors = BTreeMap::new();
        opt_ctors.insert("None".to_string(), None);
        opt_ctors.insert("Some".to_string(), Some(PortableTypeExpr::Var(0)));
        let opt_def = crate::compiler::unify::TypeDef::Adt(crate::compiler::unify::AdtDef {
            name: "Option".to_string(),
            qualified_name: "Option".to_string(),
            param_count: 1,
            constructors: opt_ctors,
            ctor_order: vec!["None".to_string(), "Some".to_string()],
            is_opaque: false,
            sealed: false,
        });
        let queue_def = crate::compiler::unify::TypeDef::Record(crate::compiler::unify::RecordDef {
            name: "Queue".to_string(),
            qualified_name: "Queue".to_string(),
            param_count: 1,
            fields: vec![
                ("front".to_string(), PortableTypeExpr::List(Box::new(PortableTypeExpr::Var(0)))),
                ("back".to_string(), PortableTypeExpr::List(Box::new(PortableTypeExpr::Var(0)))),
            ],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        let wrap_def = crate::compiler::unify::TypeDef::Record(crate::compiler::unify::RecordDef {
            name: "Wrap".to_string(),
            qualified_name: "Wrap".to_string(),
            param_count: 1,
            fields: vec![("val".to_string(), PortableTypeExpr::Var(0))],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        let wrap_sem_def =
            crate::compiler::unify::TypeDef::Record(crate::compiler::unify::RecordDef {
                name: "WrapSem".to_string(),
                qualified_name: "WrapSem".to_string(),
                param_count: 1,
                fields: vec![("val".to_string(), PortableTypeExpr::Var(0))],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
        for (name, def) in [
            ("Option", opt_def),
            ("Queue", queue_def),
            ("Wrap", wrap_def),
            ("WrapSem", wrap_sem_def),
        ] {
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
        }
        u.scopes.variance_epoch += 1;

        // Prelude-style scalar impls so concrete element constraints (`Eq[String]`, `Eq[Int]`) solve.
        u.push_impl_def(make_impl(Ty::String, 0, Vec::new(), "__eq_str", 1, true));
        u.push_impl_def(make_impl(Ty::Int, 0, Vec::new(), "__eq_int", 2, true));

        // 1. Generic `List[a]` (prelude `is_canonical_eq = true`) + more-recent `List[Int]`.
        u.push_impl_def(make_impl(
            Ty::List(Box::new(Ty::Var(TyVarId(0)))),
            1,
            vec![("Eq".to_string(), vec![0], ConstraintEffect::None, EqSigFilter::CanonicalOnly)],
            "__eq_list_a",
            10,
            true,
        ));
        u.push_impl_def(make_impl(
            Ty::List(Box::new(Ty::Int)),
            0,
            Vec::new(),
            "__eq_list_int",
            11,
            false,
        ));

        // 2. Generic `Option[a]` (prelude `is_canonical_eq = true`) + more-recent `Option[Int]`.
        u.push_impl_def(make_impl(
            Ty::Named("Option".to_string(), vec![Ty::Var(TyVarId(0))]),
            1,
            vec![("Eq".to_string(), vec![0], ConstraintEffect::None, EqSigFilter::CanonicalOnly)],
            "__eq_opt_a",
            20,
            true,
        ));
        u.push_impl_def(make_impl(
            Ty::Named("Option".to_string(), vec![Ty::Int]),
            0,
            Vec::new(),
            "__eq_opt_int",
            21,
            false,
        ));

        // 3. Generic `Queue[a]` (semantic `std.queue`, `is_canonical_eq = false`) + more-recent `Queue[Int]`.
        u.push_impl_def(make_impl(
            Ty::Named("Queue".to_string(), vec![Ty::Var(TyVarId(0))]),
            1,
            vec![("Eq".to_string(), vec![0], ConstraintEffect::None, EqSigFilter::CanonicalOnly)],
            "__eq_queue_a",
            30,
            false,
        ));
        u.push_impl_def(make_impl(
            Ty::Named("Queue".to_string(), vec![Ty::Int]),
            0,
            Vec::new(),
            "__eq_queue_int",
            31,
            false,
        ));

        // 4. Uninhabited-at-`Never` generic `Wrap[a]` (`is_canonical_eq = true`) + `Wrap[Int]`,
        //    and semantic `WrapSem[a]` (`is_canonical_eq = false`) + `WrapSem[Int]`.
        u.push_impl_def(make_impl(
            Ty::Named("Wrap".to_string(), vec![Ty::Var(TyVarId(0))]),
            1,
            vec![("Eq".to_string(), vec![0], ConstraintEffect::None, EqSigFilter::CanonicalOnly)],
            "__eq_wrap_a",
            40,
            true,
        ));
        u.push_impl_def(make_impl(
            Ty::Named("Wrap".to_string(), vec![Ty::Int]),
            0,
            Vec::new(),
            "__eq_wrap_int",
            41,
            false,
        ));
        u.push_impl_def(make_impl(
            Ty::Named("WrapSem".to_string(), vec![Ty::Var(TyVarId(0))]),
            1,
            vec![("Eq".to_string(), vec![0], ConstraintEffect::None, EqSigFilter::CanonicalOnly)],
            "__eq_wrap_sem_a",
            50,
            false,
        ));
        u.push_impl_def(make_impl(
            Ty::Named("WrapSem".to_string(), vec![Ty::Int]),
            0,
            Vec::new(),
            "__eq_wrap_sem_int",
            51,
            false,
        ));

        // Give rigid skolem `a` an `Eq[a]` dictionary so `List[a]`/`Option[a]`/`Queue[a]`/`Wrap[a]`
        // WOULD silently satisfy the older generic impl if Step 4 lacked the overlap check.
        let sk_a = Ty::Skolem(9001, "a".to_string());
        u.traits.given_dicts.push(GivenDict {
            trait_name: "Eq".to_string(),
            target_ty: sk_a.clone(),
            effect: None,
            expr: DictExpr::LocalParam(UniqueSymbol(99)),
            constraint_start_id: 0,
            has_canonical_eq_sig: true,
        });

        for (
            label,
            poly_ty,
            union_ty,
            never_ty,
            str_ty,
            str_overlaps_empty,
            spec_ty,
            spec_sym,
            generic_sym,
            generic_is_canon,
        ) in [
            (
                "List",
                Ty::List(Box::new(sk_a.clone())),
                Ty::List(Box::new(Ty::union(vec![Ty::Int, Ty::String]))),
                Ty::List(Box::new(Ty::Never)),
                Ty::List(Box::new(Ty::String)),
                true,
                Ty::List(Box::new(Ty::Int)),
                UniqueSymbol(11),
                UniqueSymbol(10),
                true,
            ),
            (
                "Option",
                Ty::Named("Option".to_string(), vec![sk_a.clone()]),
                Ty::Named(
                    "Option".to_string(),
                    vec![Ty::union(vec![Ty::Int, Ty::String])],
                ),
                Ty::Named("Option".to_string(), vec![Ty::Never]),
                Ty::Named("Option".to_string(), vec![Ty::String]),
                true,
                Ty::Named("Option".to_string(), vec![Ty::Int]),
                UniqueSymbol(21),
                UniqueSymbol(20),
                true,
            ),
            (
                "Queue",
                Ty::Named("Queue".to_string(), vec![sk_a.clone()]),
                Ty::Named(
                    "Queue".to_string(),
                    vec![Ty::union(vec![Ty::Int, Ty::String])],
                ),
                Ty::Named("Queue".to_string(), vec![Ty::Never]),
                Ty::Named("Queue".to_string(), vec![Ty::String]),
                true,
                Ty::Named("Queue".to_string(), vec![Ty::Int]),
                UniqueSymbol(31),
                UniqueSymbol(30),
                false,
            ),
            (
                "Wrap",
                Ty::Named("Wrap".to_string(), vec![sk_a.clone()]),
                Ty::Named(
                    "Wrap".to_string(),
                    vec![Ty::union(vec![Ty::Int, Ty::String])],
                ),
                Ty::Named("Wrap".to_string(), vec![Ty::Never]),
                Ty::Named("Wrap".to_string(), vec![Ty::String]),
                false,
                Ty::Named("Wrap".to_string(), vec![Ty::Int]),
                UniqueSymbol(41),
                UniqueSymbol(40),
                true,
            ),
            (
                "WrapSem",
                Ty::Named("WrapSem".to_string(), vec![sk_a.clone()]),
                Ty::Named(
                    "WrapSem".to_string(),
                    vec![Ty::union(vec![Ty::Int, Ty::String])],
                ),
                Ty::Named("WrapSem".to_string(), vec![Ty::Never]),
                Ty::Named("WrapSem".to_string(), vec![Ty::String]),
                false,
                Ty::Named("WrapSem".to_string(), vec![Ty::Int]),
                UniqueSymbol(51),
                UniqueSymbol(50),
                false,
            ),
        ] {
            for (kind, target) in [
                ("polymorphic skolem", &poly_ty),
                ("overlapping union", &union_ty),
                ("bottom Never", &never_ty),
            ] {
                u.traits.last_eq_rejection_hint = None;
                let res = u
                    .solve_constraint(
                        "Eq",
                        target,
                        None,
                        None,
                        EqSigFilter::CanonicalOnly,
                        &span,
                        0,
                    )
                    .expect("Step 4 overlap check must not error");
                assert!(
                    res.is_none(),
                    "R11-A-HIGH-1 {} ({}) must be blocked by more-recent specialized impl Eq, got: {:?}",
                    label,
                    kind,
                    res
                );
                assert!(
                    u.traits
                        .last_eq_rejection_hint
                        .as_deref()
                        .is_some_and(|h| h.contains("overlapping")),
                    "R11-A-HIGH-1 {} ({}) must record overlapping impl rejection hint, got: {:?}",
                    label,
                    kind,
                    u.traits.last_eq_rejection_hint
                );
            }

            // Under R15-B-HIGH-3, `List[String]`/`Option[String]`/`Queue[String]`
            // are inhabited at `Never` (`[]`, `None`, empty queue) so they overlap
            // `*[Int]` and are blocked, while genuinely uninhabited-at-`Never`
            // `Wrap[String]` / `WrapSem[String]` resolve cleanly via older generic impl.
            let disj = u
                .solve_constraint(
                    "Eq",
                    &str_ty,
                    None,
                    None,
                    EqSigFilter::CanonicalOnly,
                    &span,
                    0,
                )
                .expect("String concrete Eq solve must not error");
            if str_overlaps_empty {
                assert!(
                    disj.is_none(),
                    "R15-B-HIGH-3 empty-inhabited {}[String] must be blocked by {}[Int], got: {:?}",
                    label,
                    label,
                    disj
                );
            } else if generic_is_canon {
                assert!(
                    matches!(disj, Some((DictExpr::CanonicalEq, SolveSinkKind::None))),
                    "R11-A-HIGH-1 disjoint {}[String] must resolve to prelude CanonicalEq, got: {:?}",
                    label,
                    disj
                );
            } else {
                assert!(
                    matches!(disj, Some((DictExpr::ImplApp(DictAccess::Local(s), _), _)) if s == generic_sym),
                    "R11-A-HIGH-1 disjoint {}[String] must resolve to older generic impl, got: {:?}",
                    label,
                    disj
                );
            }

            // Matching `Int` specialization resolves directly to the newer specialized impl.
            let spec = u
                .solve_constraint(
                    "Eq",
                    &spec_ty,
                    None,
                    None,
                    EqSigFilter::CanonicalOnly,
                    &span,
                    0,
                )
                .expect("specialized concrete Eq solve must succeed");
            assert!(
                matches!(spec, Some((DictExpr::ImplRef(DictAccess::Local(s)), _)) if s == spec_sym),
                "R11-A-HIGH-1 specialized {}[Int] must resolve directly to specialized impl, got: {:?}",
                label,
                spec
            );
        }
    }

    #[test]
    fn r12_a_high_1_zero_clone_field_row_flatten_and_normalize_bounds() {
        use crate::common::{FieldRow, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::unify::{RowVarState, MAX_UNIFY_STEPS};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // 1. 13-step doubling payload (`2^13 = 8192` leaves, `16,383` nodes) in
        //    `{ a_tag :: Int, z_payload :: R13 }` checked against `{ a_tag :: String, z_payload :: Int }`:
        //    `flatten_field_row_refs` must borrow fields without deep-cloning `z_payload`.
        let mut big_payload = Ty::Int;
        for _ in 0..13 {
            big_payload = Ty::Tuple(vec![big_payload.clone(), big_payload]);
        }
        let mut imp_fields = BTreeMap::new();
        imp_fields.insert("a_tag".to_string(), Ty::Int);
        imp_fields.insert("z_payload".to_string(), big_payload.clone());
        let imp_rec = Ty::Record(FieldRow::from_fields(imp_fields.clone(), None));
        let imp_var = Ty::Variant(FieldRow::from_fields(imp_fields, None));

        let mut target_fields = BTreeMap::new();
        target_fields.insert("a_tag".to_string(), Ty::String);
        target_fields.insert("z_payload".to_string(), Ty::Int);
        let norm_rec = Ty::Record(FieldRow::from_fields(target_fields.clone(), None));
        let norm_var = Ty::Variant(FieldRow::from_fields(target_fields, None));

        for (label, imp_ty, norm_ty) in [
            ("Record", &imp_rec, &norm_rec),
            ("Variant", &imp_var, &norm_var),
        ] {
            let steps_before = u.limits.unify_steps;
            let overlapped = u
                .canonical_eq_impl_overlaps_target(imp_ty, norm_ty, &span)
                .expect("disjoint 2-field row overlap check must succeed");
            let spent = u.limits.unify_steps - steps_before;
            assert!(
                !overlapped,
                "R12-A-HIGH-1 {} mismatched a_tag must be disjoint",
                label
            );
            assert!(
                spent < 50,
                "R12-A-HIGH-1 {} must not clone or traverse 16k-node z_payload, spent {} steps",
                label,
                spent
            );
        }

        // 2. Shadowing order: outermost `Extend` must win, matching `FieldRow::flatten()`.
        let shadowed_row = FieldRow::Extend {
            label: "x".to_string(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Extend {
                label: "x".to_string(),
                ty: Box::new(Ty::String),
                tail: Box::new(FieldRow::Empty),
            }),
        };
        let mut x_str = BTreeMap::new();
        x_str.insert("x".to_string(), Ty::String);
        let mut x_int = BTreeMap::new();
        x_int.insert("x".to_string(), Ty::Int);
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Record(shadowed_row.clone()),
                &Ty::Record(FieldRow::from_fields(x_str, None)),
                &span,
            )
            .expect("shadowed row check against String must succeed"),
            "R12-A-HIGH-1 outermost Extend (Int) must shadow inner Extend (String)"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Record(shadowed_row),
                &Ty::Record(FieldRow::from_fields(x_int, None)),
                &span,
            )
            .expect("shadowed row check against Int must succeed"),
            "R12-A-HIGH-1 outermost Extend (Int) must match Int"
        );

        // 3. Flat row exceeding `TRAIT_REP_WALK_BUDGET` fails closed to `Ok(true)`
        //    under normal steps and returns complexity-limit `Err` near `MAX_UNIFY_STEPS`.
        let mut wide_row = FieldRow::Empty;
        for i in (0..(TRAIT_REP_WALK_BUDGET + 256)).rev() {
            wide_row = FieldRow::Extend {
                label: format!("f{}", i),
                ty: Box::new(Ty::Int),
                tail: Box::new(wide_row),
            };
        }
        let wide_rec = Ty::Record(wide_row);
        let mut single_other = BTreeMap::new();
        single_other.insert("other".to_string(), Ty::String);
        let small_rec = Ty::Record(FieldRow::from_fields(single_other, None));

        u.limits.unify_steps = 0;
        let fail_closed = u
            .canonical_eq_impl_overlaps_target(&wide_rec, &small_rec, &span)
            .expect("oversized row must fail closed conservatively");
        assert!(
            fail_closed,
            "R12-A-HIGH-1 oversized row exhausting ctx.budget must fail closed to Ok(true)"
        );

        u.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let err = u
            .canonical_eq_impl_overlaps_target(&wide_rec, &small_rec, &span)
            .expect_err("oversized row near MAX_UNIFY_STEPS must return complexity error");
        assert!(
            err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            err.reason()
        );

        // 4. `normalize_target_for_eq_overlap` on 13-step nested record rows and
        //    long `RowVarState::LinkField` chains stays strictly bounded and fails closed.
        let mut nested_rec = Ty::Int;
        for _ in 0..13 {
            let mut pair = BTreeMap::new();
            pair.insert("a".to_string(), nested_rec.clone());
            pair.insert("b".to_string(), nested_rec);
            nested_rec = Ty::Record(FieldRow::from_fields(pair, None));
        }

        u.limits.unify_steps = 0;
        let (_, wildcards) = u
            .normalize_target_for_eq_overlap(&nested_rec, &span)
            .expect("nested record normalization must fail closed within budget");
        assert!(
            wildcards > 0,
            "R12-A-HIGH-1 13-step nested record must exhaust rep_budget and emit wildcards"
        );
        assert!(
            u.limits.unify_steps <= TRAIT_REP_WALK_BUDGET * 4,
            "R12-A-HIGH-1 nested record normalization steps must stay bounded, spent {}",
            u.limits.unify_steps
        );

        u.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let norm_err = u
            .normalize_target_for_eq_overlap(&nested_rec, &span)
            .expect_err("nested record normalization near MAX_UNIFY_STEPS must fail with error");
        assert!(
            norm_err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            norm_err.reason()
        );

        // Long `LinkField` chain exceeding `TRAIT_REP_WALK_BUDGET`.
        let chain_len = TRAIT_REP_WALK_BUDGET + 64;
        let mut rv = u.fresh_field_row_var();
        for _ in 0..chain_len {
            let next_rv = u.fresh_field_row_var();
            u.arena.row_vars[rv.0] = RowVarState::LinkField(FieldRow::Var(next_rv));
            rv = next_rv;
        }
        let head_rv = RowVarId(rv.0 - chain_len);
        let linked_rec = Ty::Record(FieldRow::Var(head_rv));

        u.limits.unify_steps = 0;
        let (norm_linked, linked_params) = u
            .normalize_target_for_eq_overlap(&linked_rec, &span)
            .expect("long LinkField chain must fail closed to fresh wildcard");
        assert!(
            matches!(norm_linked, Ty::Var(_)) && linked_params == 1,
            "R12-A-HIGH-1 long LinkField chain must fail closed to fresh wildcard, got: {:?} (params={})",
            norm_linked,
            linked_params
        );

        u.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let chain_err = u
            .normalize_target_for_eq_overlap(&linked_rec, &span)
            .expect_err("long LinkField chain near MAX_UNIFY_STEPS must error");
        assert!(
            chain_err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            chain_err.reason()
        );
    }

    #[test]
    fn r12_a_high_2_unify_record_named_metering_and_budget_bounds() {
        use crate::common::{FieldRow, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::interface::PortableTypeExpr;
        use crate::compiler::unify::{RecordDef, TypeDef, MAX_UNIFY_STEPS};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let register_record = |u: &mut Unifier, name: &str, count: usize| {
            let fields: Vec<(String, PortableTypeExpr)> = (0..count)
                .map(|i| (format!("f{}", i), PortableTypeExpr::Int))
                .collect();
            let def = TypeDef::Record(RecordDef {
                name: name.to_string(),
                qualified_name: name.to_string(),
                param_count: 0,
                fields,
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            });
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
        };

        register_record(&mut u, "Big", 600);
        register_record(&mut u, "Huge", TRAIT_REP_WALK_BUDGET + 256);

        let open_tail = RowVarId(0);
        let big_ty = Ty::Named("Big".to_string(), Vec::new());
        let huge_ty = Ty::Named("Huge".to_string(), Vec::new());

        // 1. 1-field open record linear scan against `Big` meters every entry.
        let mut one_missing = BTreeMap::new();
        one_missing.insert("missing".to_string(), Ty::Int);
        let open_one_missing = Ty::Record(FieldRow::from_fields(one_missing, Some(open_tail)));

        u.limits.unify_steps = 0;
        let res_one_missing = u
            .canonical_eq_impl_overlaps_target(&open_one_missing, &big_ty, &span)
            .expect("1-field open record check against Big must succeed");
        assert!(!res_one_missing, "missing field must reject overlap");
        assert!(
            u.limits.unify_steps >= 600,
            "R12-A-HIGH-2 1-field scan must meter all 600 fields of Big, spent {}",
            u.limits.unify_steps
        );

        let mut one_match = BTreeMap::new();
        one_match.insert("f599".to_string(), Ty::Int);
        let open_one_match = Ty::Record(FieldRow::from_fields(one_match, Some(open_tail)));
        u.limits.unify_steps = 0;
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_one_match, &big_ty, &span)
                .expect("matching 1-field open record must succeed"),
            "R12-A-HIGH-2 matching 1-field open record must overlap Big"
        );

        // 1-field linear scan exhausting `ctx.budget` vs `MAX_UNIFY_STEPS` against `Huge`.
        u.limits.unify_steps = 0;
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_one_missing, &huge_ty, &span)
                .expect("1-field scan exhausting ctx.budget must fail closed"),
            "R12-A-HIGH-2 1-field scan exhausting ctx.budget must return conservative Ok(true)"
        );
        u.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let err_one = u
            .canonical_eq_impl_overlaps_target(&open_one_missing, &huge_ty, &span)
            .expect_err("1-field scan near MAX_UNIFY_STEPS must return complexity error");
        assert!(
            err_one.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            err_one.reason()
        );

        // 2. Multi-field open record pre-charges `rdef.fields` and uses HashMap index.
        let mut multi_missing = BTreeMap::new();
        multi_missing.insert("f0".to_string(), Ty::Int);
        multi_missing.insert("missing".to_string(), Ty::Int);
        let open_multi_missing = Ty::Record(FieldRow::from_fields(multi_missing, Some(open_tail)));

        u.limits.unify_steps = 0;
        let res_multi_missing = u
            .canonical_eq_impl_overlaps_target(&open_multi_missing, &big_ty, &span)
            .expect("multi-field open record check against Big must succeed");
        assert!(!res_multi_missing, "multi-field missing key must reject overlap");
        assert!(
            u.limits.unify_steps >= 600,
            "R12-A-HIGH-2 multi-field index build must pre-charge all 600 fields of Big, spent {}",
            u.limits.unify_steps
        );

        let mut multi_match = BTreeMap::new();
        multi_match.insert("f0".to_string(), Ty::Int);
        multi_match.insert("f599".to_string(), Ty::Int);
        let open_multi_match = Ty::Record(FieldRow::from_fields(multi_match, Some(open_tail)));
        u.limits.unify_steps = 0;
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_multi_match, &big_ty, &span)
                .expect("matching multi-field open record must succeed"),
            "R12-A-HIGH-2 matching multi-field open record must overlap Big"
        );

        let mut multi_ty_mismatch = BTreeMap::new();
        multi_ty_mismatch.insert("f0".to_string(), Ty::Int);
        multi_ty_mismatch.insert("f599".to_string(), Ty::String);
        let open_multi_mismatch =
            Ty::Record(FieldRow::from_fields(multi_ty_mismatch, Some(open_tail)));
        u.limits.unify_steps = 0;
        assert!(
            !u.canonical_eq_impl_overlaps_target(&open_multi_mismatch, &big_ty, &span)
                .expect("type-mismatched multi-field open record must succeed"),
            "R12-A-HIGH-2 field type mismatch must reject overlap"
        );

        // Multi-field pre-charge exhausting `ctx.budget` vs `MAX_UNIFY_STEPS` against `Huge`.
        u.limits.unify_steps = 0;
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_multi_missing, &huge_ty, &span)
                .expect("multi-field pre-charge exhausting ctx.budget must fail closed"),
            "R12-A-HIGH-2 multi-field pre-charge exhausting ctx.budget must return conservative Ok(true)"
        );
        u.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let err_multi = u
            .canonical_eq_impl_overlaps_target(&open_multi_missing, &huge_ty, &span)
            .expect_err("multi-field pre-charge near MAX_UNIFY_STEPS must return complexity error");
        assert!(
            err_multi.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            err_multi.reason()
        );
    }

    #[test]
    fn r14_b_high_1_stateless_linear_set_theoretic_eq_overlap() {
        use crate::common::{Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::unify::{RecordDef, TypeDef};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let pair_def = TypeDef::Record(RecordDef {
            name: "Pair".to_string(),
            qualified_name: "Pair".to_string(),
            param_count: 2,
            fields: vec![
                ("fst".to_string(), PortableTypeExpr::Var(0)),
                ("snd".to_string(), PortableTypeExpr::Var(1)),
            ],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        u.scopes
            .canonical_type_defs
            .insert("Pair".to_string(), pair_def.clone());
        u.scopes.type_defs.insert("Pair".to_string(), pair_def);
        u.scopes.variance_epoch += 1;

        let pair_aa = Ty::Named(
            "Pair".to_string(),
            vec![Ty::Var(TyVarId(0)), Ty::Var(TyVarId(0))],
        );
        let pair_int_str = Ty::Named("Pair".to_string(), vec![Ty::Int, Ty::String]);
        let pair_str_int = Ty::Named("Pair".to_string(), vec![Ty::String, Ty::Int]);
        let pair_a_int = Ty::Named("Pair".to_string(), vec![Ty::Var(TyVarId(0)), Ty::Int]);

        // 1. [R14-B-HIGH-1] Repeated `Ty::Var` acts as an independent linear wildcard
        //    so union upcast (Direction A), polymorphic bypass (Direction B), and
        //    union-occurs instantiations are all detected as overlapping in both directions.
        assert!(
            u.canonical_eq_impl_overlaps_target(&pair_aa, &pair_int_str, &span)
                .expect("Direction A overlap check must succeed"),
            "R14-B-HIGH-1 Pair[a, a] must overlap Pair[Int, String] under union subtyping"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&pair_int_str, &pair_aa, &span)
                .expect("Direction B overlap check must succeed"),
            "R14-B-HIGH-1 Pair[Int, String] must overlap Pair[a, a] under union subtyping"
        );
        let pair_a_list_a = Ty::Named(
            "Pair".to_string(),
            vec![Ty::Var(TyVarId(0)), Ty::List(Box::new(Ty::Var(TyVarId(0))))],
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&pair_aa, &pair_a_list_a, &span)
                .expect("union-occurs overlap check must succeed"),
            "R14-B-HIGH-1 Pair[a, a] must overlap Pair[a, List[a]] under union subtyping"
        );
        let pair_inter = Ty::Named(
            "Pair".to_string(),
            vec![
                Ty::Var(TyVarId(0)),
                Ty::Intersection(vec![
                    Ty::Var(TyVarId(0)),
                    Ty::Neg(Box::new(Ty::String)),
                ]),
            ],
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&pair_aa, &pair_inter, &span)
                .expect("intersection overlap check must succeed"),
            "R14-B-HIGH-1 Pair[a, a] must overlap Pair[a, a & not String]"
        );

        // 2. Genuinely disjoint concrete positions remain disjoint.
        assert!(
            !u.canonical_eq_impl_overlaps_target(&pair_int_str, &pair_str_int, &span)
                .expect("disjoint concrete pair check must succeed"),
            "Pair[Int, String] and Pair[String, Int] must remain disjoint"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&pair_a_int, &pair_int_str, &span)
                .expect("disjoint second-slot pair check must succeed"),
            "Pair[a, Int] and Pair[Int, String] must remain disjoint"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&pair_a_int, &pair_str_int, &span)
                .expect("matching second-slot pair check must succeed"),
            "Pair[a, Int] and Pair[String, Int] must overlap"
        );

        // 3. Unions, intersections, negations, and widened singletons (`R14-B-MED-1` part 2).
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Int,
                &Ty::Union(vec![Ty::String, Ty::Bool]),
                &span,
            )
            .expect("disjoint union check must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Int,
                &Ty::Union(vec![Ty::String, Ty::Int]),
                &span,
            )
            .expect("overlapping union check must succeed")
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Int,
                &Ty::Intersection(vec![Ty::String, Ty::Neg(Box::new(Ty::singleton_str("a")))]),
                &span,
            )
            .expect("disjoint intersection check must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Int,
                &Ty::Intersection(vec![Ty::Int, Ty::Neg(Box::new(Ty::singleton_int(0)))]),
                &span,
            )
            .expect("overlapping intersection check must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&Ty::Int, &Ty::Intersection(Vec::new()), &span)
                .expect("empty intersection check must succeed")
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Int,
                &Ty::Neg(Box::new(Ty::Neg(Box::new(Ty::String)))),
                &span,
            )
            .expect("double negation disjoint check must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&Ty::Int, &Ty::Neg(Box::new(Ty::String)), &span)
                .expect("single negation fail-closed check must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::singleton_int(1),
                &Ty::singleton_int(2),
                &span,
            )
            .expect("widened singleton overlap check must succeed"),
            "R14-B-MED-1 distinct Int singletons must widen to Int and overlap"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::singleton_int(1),
                &Ty::singleton_str("1"),
                &span,
            )
            .expect("cross-base singleton overlap check must succeed"),
            "Int singleton and String singleton must widen to disjoint base types"
        );
    }

    #[test]
    fn r14_stateless_depth_bound_and_linear_tuple_scaling() {
        use crate::common::{Source, Span};
        use crate::compiler::hoist::HoistMeta;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // 1. Concrete nesting exceeding `depth > 32` fails closed conservatively (`Ok(true)`),
        //    while moderate nesting (10 levels) still detects disjoint inner leaves (`Ok(false)`).
        let wrap_tuples = |leaf: Ty, n: usize| {
            let mut cur = leaf;
            for _ in 0..n {
                cur = Ty::Tuple(vec![cur]);
            }
            cur
        };
        let shallow_int = wrap_tuples(Ty::Int, 10);
        let shallow_str = wrap_tuples(Ty::String, 10);
        assert!(
            !u.canonical_eq_impl_overlaps_target(&shallow_int, &shallow_str, &span)
                .expect("10-level nested tuple check must succeed"),
            "10-level (((Int))) vs (((String))) must be disjoint"
        );
        let deep_int = wrap_tuples(Ty::Int, 34);
        let deep_str = wrap_tuples(Ty::String, 34);
        assert!(
            u.canonical_eq_impl_overlaps_target(&deep_int, &deep_str, &span)
                .expect("34-level nested tuple check must fail closed"),
            "nesting beyond depth 32 must fail closed conservatively to Ok(true)"
        );

        // 2. Large-arity linear tuples with repeated `Ty::Var` complete in O(N) without
        //    substitution tables or chain truncation hazards.
        let mut lhs = vec![Ty::Var(TyVarId(0)); 128];
        lhs.push(Ty::Int);
        let mut rhs = vec![Ty::Var(TyVarId(1)); 128];
        rhs.push(Ty::String);
        u.limits.unify_steps = 0;
        assert!(
            !u.canonical_eq_impl_overlaps_target(&Ty::Tuple(lhs), &Ty::Tuple(rhs), &span)
                .expect("large linear tuple disjoint tail check must succeed"),
            "final concrete Int vs String slot must still detect disjointness linearly"
        );
    }

    #[test]
    fn r13_b_low_1_stateless_row_flattening_deduplicates_shadowed_labels() {
        use crate::common::{FieldRow, Source, Span};
        use crate::compiler::hoist::HoistMeta;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Outermost `Extend("x", Int, ...)` shadows inner `Extend("x", Var(0), Empty)`.
        // Comparing against `{ x: String }` must see only the active `x: Int` and return disjoint.
        let shadowed_var_row = FieldRow::Extend {
            label: "x".to_string(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Extend {
                label: "x".to_string(),
                ty: Box::new(Ty::Var(TyVarId(0))),
                tail: Box::new(FieldRow::Empty),
            }),
        };
        let mut x_str = BTreeMap::new();
        x_str.insert("x".to_string(), Ty::String);
        let x_str_row = FieldRow::from_fields(x_str, None);

        let unshadowed_var_row = FieldRow::Extend {
            label: "x".to_string(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Extend {
                label: "y".to_string(),
                ty: Box::new(Ty::Var(TyVarId(0))),
                tail: Box::new(FieldRow::Empty),
            }),
        };
        let mut xy_row_fields = BTreeMap::new();
        xy_row_fields.insert("x".to_string(), Ty::Int);
        xy_row_fields.insert("y".to_string(), Ty::String);
        let xy_str_row = FieldRow::from_fields(xy_row_fields, None);

        for (kind, shadowed_ty, x_str_ty, unshadowed_ty, xy_str_ty) in [
            (
                "Record",
                Ty::Record(shadowed_var_row.clone()),
                Ty::Record(x_str_row.clone()),
                Ty::Record(unshadowed_var_row.clone()),
                Ty::Record(xy_str_row.clone()),
            ),
            (
                "Variant",
                Ty::Variant(shadowed_var_row),
                Ty::Variant(x_str_row),
                Ty::Variant(unshadowed_var_row),
                Ty::Variant(xy_str_row),
            ),
        ] {
            assert!(
                !u.canonical_eq_impl_overlaps_target(&shadowed_ty, &x_str_ty, &span)
                    .expect("shadowed row disjointness check must succeed"),
                "R13-B-LOW-1 shadowed {} Extend(\"x\", Int, Extend(\"x\", Var(0), Empty)) must ignore shadowed Var(0) against x: String",
                kind
            );
            assert!(
                !u.canonical_eq_impl_overlaps_target(&x_str_ty, &shadowed_ty, &span)
                    .expect("symmetric shadowed row disjointness check must succeed"),
                "R13-B-LOW-1 symmetric shadowed {} must remain disjoint against x: String",
                kind
            );
            assert!(
                u.canonical_eq_impl_overlaps_target(&unshadowed_ty, &xy_str_ty, &span)
                    .expect("unshadowed Var(0) row overlap check must succeed"),
                "R13-B-LOW-1 unshadowed {} Extend(\"x\", Int, Extend(\"y\", Var(0), Empty)) must overlap {{ x: Int, y: String }}",
                kind
            );
        }
    }

    #[test]
    fn r13_a_low_1_zero_clone_row_tail_and_borrowed_flattening() {
        use crate::common::{FieldRow, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::unify::RowVarState;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Build a large 13-step doubled payload (`16,383` nodes) inside an open row
        // (both direct open tail and `LinkField`-chained open tail) plus a closed
        // `LinkField`-chained row.
        let mut big_payload = Ty::Int;
        for _ in 0..13 {
            big_payload = Ty::Tuple(vec![big_payload.clone(), big_payload]);
        }

        let open_rv = u.fresh_field_row_var();
        let linked_open_rv = u.fresh_field_row_var();
        u.arena.row_vars[linked_open_rv.0] = RowVarState::LinkField(FieldRow::Var(open_rv));

        let closed_tail_rv = u.fresh_field_row_var();
        u.arena.row_vars[closed_tail_rv.0] = RowVarState::LinkField(FieldRow::Extend {
            label: "b".to_string(),
            ty: Box::new(Ty::Int),
            tail: Box::new(FieldRow::Empty),
        });

        let open_direct_row = FieldRow::Extend {
            label: "big".to_string(),
            ty: Box::new(big_payload.clone()),
            tail: Box::new(FieldRow::Var(open_rv)),
        };
        let open_linked_row = FieldRow::Extend {
            label: "big".to_string(),
            ty: Box::new(big_payload),
            tail: Box::new(FieldRow::Var(linked_open_rv)),
        };
        let closed_linked_row = FieldRow::Extend {
            label: "a".to_string(),
            ty: Box::new(Ty::String),
            tail: Box::new(FieldRow::Var(closed_tail_rv)),
        };

        assert!(u.field_row_is_open(&open_direct_row));
        assert!(u.field_row_is_open(&open_linked_row));
        assert!(!u.field_row_is_open(&closed_linked_row));

        for (label, row) in [
            ("direct open", &open_direct_row),
            ("linked open", &open_linked_row),
        ] {
            let rec = Ty::Record(row.clone());
            let var = Ty::Variant(row.clone());
            assert!(
                u.solve_constraint("Eq", &rec, None, None, EqSigFilter::CanonicalOnly, &span, 0)
                    .expect("open record Eq solve must not error")
                    .is_none(),
                "R13-A-LOW-1 {} record must return None without cloning",
                label
            );
            assert!(
                u.solve_constraint("Eq", &var, None, None, EqSigFilter::CanonicalOnly, &span, 0)
                    .expect("open variant Eq solve must not error")
                    .is_none(),
                "R13-A-LOW-1 {} variant must return None without cloning",
                label
            );
            assert!(
                !u.has_potential_impl_resolved("Eq", &rec, 0, EqSigFilter::CanonicalOnly),
                "R13-A-LOW-1 {} record has_potential_impl_resolved must return false",
                label
            );
            assert!(
                !u.has_potential_impl_resolved("Eq", &var, 0, EqSigFilter::CanonicalOnly),
                "R13-A-LOW-1 {} variant has_potential_impl_resolved must return false",
                label
            );
            let rec_err = u.make_eq_rejection_error(&rec, &span);
            assert!(
                rec_err.to_string().contains("open record rows"),
                "R13-A-LOW-1 {} record hint missing, got: {}",
                label,
                rec_err
            );
            let var_err = u.make_eq_rejection_error(&var, &span);
            assert!(
                var_err.to_string().contains("open variant rows"),
                "R13-A-LOW-1 {} variant hint missing, got: {}",
                label,
                var_err
            );
        }

        // Closed `LinkField`-chained record and variant still solve to `CanonicalEq`
        // and report `has_potential_impl_resolved == true`.
        let closed_rec = Ty::Record(closed_linked_row.clone());
        let closed_var = Ty::Variant(closed_linked_row);
        assert!(matches!(
            u.solve_constraint(
                "Eq",
                &closed_rec,
                None,
                None,
                EqSigFilter::CanonicalOnly,
                &span,
                0,
            )
            .expect("closed linked record Eq solve must succeed"),
            Some((DictExpr::CanonicalEq, SolveSinkKind::None))
        ));
        assert!(matches!(
            u.solve_constraint(
                "Eq",
                &closed_var,
                None,
                None,
                EqSigFilter::CanonicalOnly,
                &span,
                0,
            )
            .expect("closed linked variant Eq solve must succeed"),
            Some((DictExpr::CanonicalEq, SolveSinkKind::None))
        ));
        assert!(u.has_potential_impl_resolved("Eq", &closed_rec, 0, EqSigFilter::CanonicalOnly));
        assert!(u.has_potential_impl_resolved("Eq", &closed_var, 0, EqSigFilter::CanonicalOnly));
    }

    #[test]
    fn r15_a_metering_eq_head_scan_open_interface_and_forbidden_walk() {
        use crate::common::{Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::interface::{ModuleId, ModuleInterface};
        use crate::compiler::unify::{
            ModuleExports, ModuleExportsData, ModuleOrigin, TypeDef, MAX_UNIFY_STEPS,
        };

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // 1. [R15-A-HIGH-1] `eq_head_scan_cost` scales linearly with `Ty::Named`
        //    head lengths, and `find_overlapping_canonical_eq_impl_from` charges it.
        let prefix = "R".repeat(4096);
        let long_a = Ty::Named(format!("{}A", prefix), Vec::new());
        let long_b = Ty::Named(format!("{}B", prefix), Vec::new());
        let short_a = Ty::Named("A".to_string(), Vec::new());
        let short_b = Ty::Named("B".to_string(), Vec::new());
        assert_eq!(Unifier::eq_head_scan_cost(&Ty::Int, &Ty::String), 1);
        assert_eq!(Unifier::eq_head_scan_cost(&short_a, &short_b), 3);
        assert!(
            Unifier::eq_head_scan_cost(&long_a, &long_b) >= 128,
            "R15-A-HIGH-1 eq_head_scan_cost must scale linearly with both head lengths, got {}",
            Unifier::eq_head_scan_cost(&long_a, &long_b)
        );

        let mut u = Unifier::new(&meta);
        for i in 0..80 {
            let name = format!("{}_{}", prefix, i);
            u.push_impl_def(Arc::new(ImplDef {
                trait_name: "Eq".to_string(),
                target_template: Ty::Named(name.clone(), Vec::new()),
                param_count: 0,
                effect_param_count: 0,
                effect_tags: Vec::new(),
                effect_tail_var: None,
                constraints: Vec::new(),
                access: DictAccess::Local(UniqueSymbol(100 + i)),
                dict_field_name: format!("__eq_{}", i),
                origin: (ModuleId::LOCAL, format!("__eq_{}", i)),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: true,
            }));
        }
        let target_long = Ty::Named(format!("{}_target", prefix), Vec::new());
        u.limits.unify_steps = 0;
        let found = u
            .find_overlapping_canonical_eq_impl_from(&target_long, 0, &span)
            .expect("80 long disjoint heads should fit within fresh budget");
        assert!(found.is_none());
        assert!(
            u.limits.unify_steps >= 80 * 128,
            "R15-A-HIGH-1 find_overlapping_canonical_eq_impl_from must charge eq_head_scan_cost per impl, spent {}",
            u.limits.unify_steps
        );
        u.limits.unify_steps = MAX_UNIFY_STEPS - 200;
        let scan_err = u
            .find_overlapping_canonical_eq_impl_from(&target_long, 0, &span)
            .expect_err("long head scan near MAX_UNIFY_STEPS must fail closed");
        assert!(
            scan_err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            scan_err.reason()
        );

        // 2. [R15-A-MED-1] `open_interface_top_level` charges `unify_steps` across
        //    both `ModuleId::LOCAL` deep-template `same_origin` equality and coherence loops.
        let mut u_iface = Unifier::new(&meta);
        let mut deep_ty = Ty::Int;
        for _ in 0..9 {
            deep_ty = Ty::Tuple(vec![deep_ty.clone(), deep_ty]);
        }
        let local_dup_imp = Arc::new(ImplDef {
            trait_name: "Show".to_string(),
            target_template: deep_ty.clone(),
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(1)),
            dict_field_name: "__show_deep".to_string(),
            origin: (ModuleId::LOCAL, "__show_deep".to_string()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        u_iface.push_impl_def(Arc::clone(&local_dup_imp));

        let iface = ModuleInterface::empty(ModuleId([7; 32]), "r15_iface", false);
        let make_exports = |impls: Vec<Arc<ImplDef>>| {
            let traits = ModuleTraitExports {
                impls,
                ..Default::default()
            };
            ModuleExports::new(
                ModuleExportsData {
                    schemes: HashMap::new(),
                    traits,
                    nested: HashMap::new(),
                    internal_contracts: Vec::new(),
                    is_pure_init: true,
                    has_module_init_mut: false,
                    init_executes_call: false,
                    has_escaping_mut_factory: false,
                    expose_types_to_outer: false,
                    has_contracts_in_subtree: false,
                    std_map_path_exports: HashMap::new(),
                    has_std_map_path_in_subtree: false,
                    has_opaque_module_ty_in_subtree: false,
                },
                ModuleOrigin::BuiltinOrEnv,
            )
        };
        let dup_exports = make_exports(vec![Arc::clone(&local_dup_imp)]);
        u_iface.limits.unify_steps = 0;
        u_iface
            .open_interface_top_level(&iface, Some(UniqueSymbol(9)), &dup_exports, &span)
            .expect("same_origin LOCAL dedup within budget must succeed");
        assert!(
            u_iface.limits.unify_steps >= 500,
            "R15-A-MED-1 open_interface_top_level must meter deep LOCAL same_origin comparison, spent {}",
            u_iface.limits.unify_steps
        );
        u_iface.limits.unify_steps = MAX_UNIFY_STEPS - 50;
        let dup_err = u_iface
            .open_interface_top_level(&iface, Some(UniqueSymbol(9)), &dup_exports, &span)
            .expect_err("deep LOCAL same_origin near MAX_UNIFY_STEPS must fail closed");
        assert!(
            dup_err.reason().contains("complexity limit"),
            "expected complexity limit error, got: {}",
            dup_err.reason()
        );

        // Coherence loop metering in `open_interface_top_level` for long shared-prefix `Eq` impls.
        let mut u_coh = Unifier::new(&meta);
        u_coh.push_impl_def(Arc::new(ImplDef {
            trait_name: "Eq".to_string(),
            target_template: long_a.clone(),
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(10)),
            dict_field_name: "__eq_a".to_string(),
            origin: (ModuleId([1; 32]), "__eq_a".to_string()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: true,
        }));
        let long_b_imp = Arc::new(ImplDef {
            trait_name: "Eq".to_string(),
            target_template: long_b.clone(),
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(11)),
            dict_field_name: "__eq_b".to_string(),
            origin: (ModuleId([2; 32]), "__eq_b".to_string()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: true,
        });
        let coh_exports = make_exports(vec![long_b_imp]);
        u_coh.limits.unify_steps = 0;
        u_coh
            .open_interface_top_level(&iface, Some(UniqueSymbol(9)), &coh_exports, &span)
            .expect("disjoint long Eq impl in open_interface_top_level must succeed");
        assert!(
            u_coh.limits.unify_steps >= 128,
            "R15-A-MED-1 open_interface_top_level coherence loop must charge eq_head_scan_cost, spent {}",
            u_coh.limits.unify_steps
        );

        // 3. [R15-A-LOW-1] `ty_contains_forbidden_impl_type` shares a single
        //    `RepWalkCtx` budget across recursive alias expansions instead of
        //    re-allocating a fresh budget at every alias node.
        let mut u_forb = Unifier::new(&meta);
        u_forb.scopes.canonical_type_defs.insert(
            "A0".to_string(),
            TypeDef::Alias {
                name: "A0".to_string(),
                qualified_name: "A0".to_string(),
                param_count: 0,
                target: PortableTypeExpr::Int,
            },
        );
        for i in 1..=14 {
            let prev = format!("A{}", i - 1);
            let name = format!("A{}", i);
            u_forb.scopes.canonical_type_defs.insert(
                name.clone(),
                TypeDef::Alias {
                    name: name.clone(),
                    qualified_name: name,
                    param_count: 0,
                    target: PortableTypeExpr::Tuple(vec![
                        PortableTypeExpr::Named(prev.clone(), Vec::new()),
                        PortableTypeExpr::Named(prev, Vec::new()),
                    ]),
                },
            );
        }
        let mut small_ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        let safe_a3 = Ty::Named("A3".to_string(), Vec::new());
        assert!(
            !u_forb.ty_contains_forbidden_impl_type(&safe_a3, &mut small_ctx, 0),
            "small clean alias chain A3 must not be rejected as forbidden"
        );
        assert!(
            small_ctx.consumed_steps(TRAIT_REP_WALK_BUDGET) > 0,
            "R15-A-LOW-1 shared RepWalkCtx must record consumed steps across alias expansion"
        );

        let mut big_ctx = RepWalkCtx::with_budget(FORBIDDEN_IMPL_WALK_BUDGET);
        let huge_a14 = Ty::Named("A14".to_string(), Vec::new());
        assert!(
            u_forb.ty_contains_forbidden_impl_type(&huge_a14, &mut big_ctx, 0),
            "R15-A-LOW-1 2^14 alias doubling chain must exhaust shared RepWalkCtx and fail closed"
        );
        assert!(
            big_ctx.consumed_steps(FORBIDDEN_IMPL_WALK_BUDGET) <= FORBIDDEN_IMPL_WALK_BUDGET * 2,
            "R15-A-LOW-1 shared RepWalkCtx must bound total work strictly"
        );
    }

    #[test]
    fn r15_b_contravariance_callables_inhabitation_variants_and_empty_union() {
        use crate::common::{EffectRow, EffectTag, FieldRow, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::unify::{AdtDef, RecordDef, TypeDef};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let reg = |u: &mut Unifier, name: &str, def: TypeDef| {
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
            u.scopes.variance_epoch += 1;
        };

        // Contravariant types: `Sink[a] = { f :: a -> Int }`, `NotBox[a] = { f :: not a }`.
        reg(
            &mut u,
            "Sink",
            TypeDef::Record(RecordDef {
                name: "Sink".to_string(),
                qualified_name: "Sink".to_string(),
                param_count: 1,
                fields: vec![(
                    "f".to_string(),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(0)),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    },
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );
        reg(
            &mut u,
            "NotBox",
            TypeDef::Record(RecordDef {
                name: "NotBox".to_string(),
                qualified_name: "NotBox".to_string(),
                param_count: 1,
                fields: vec![(
                    "f".to_string(),
                    PortableTypeExpr::Neg(Box::new(PortableTypeExpr::Var(0))),
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );

        // Empty-inhabited vs provably uninhabited-at-Never covariant types.
        let mut opt_ctors = BTreeMap::new();
        opt_ctors.insert("Empty".to_string(), None);
        opt_ctors.insert("Some".to_string(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            "Opt",
            TypeDef::Adt(AdtDef {
                name: "Opt".to_string(),
                qualified_name: "Opt".to_string(),
                param_count: 1,
                constructors: opt_ctors,
                ctor_order: vec!["Empty".to_string(), "Some".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );
        reg(
            &mut u,
            "ListBox",
            TypeDef::Record(RecordDef {
                name: "ListBox".to_string(),
                qualified_name: "ListBox".to_string(),
                param_count: 1,
                fields: vec![(
                    "xs".to_string(),
                    PortableTypeExpr::List(Box::new(PortableTypeExpr::Var(0))),
                )],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );
        let mut either_ctors = BTreeMap::new();
        either_ctors.insert("Left".to_string(), Some(PortableTypeExpr::Var(0)));
        either_ctors.insert("Right".to_string(), Some(PortableTypeExpr::Var(1)));
        reg(
            &mut u,
            "Either",
            TypeDef::Adt(AdtDef {
                name: "Either".to_string(),
                qualified_name: "Either".to_string(),
                param_count: 2,
                constructors: either_ctors,
                ctor_order: vec!["Left".to_string(), "Right".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );
        let mut wrap_ctors = BTreeMap::new();
        wrap_ctors.insert("Wrap".to_string(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            "Wrap",
            TypeDef::Adt(AdtDef {
                name: "Wrap".to_string(),
                qualified_name: "Wrap".to_string(),
                param_count: 1,
                constructors: wrap_ctors,
                ctor_order: vec!["Wrap".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );
        reg(
            &mut u,
            "Pair",
            TypeDef::Record(RecordDef {
                name: "Pair".to_string(),
                qualified_name: "Pair".to_string(),
                param_count: 2,
                fields: vec![
                    ("fst".to_string(), PortableTypeExpr::Var(0)),
                    ("snd".to_string(), PortableTypeExpr::Var(1)),
                ],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );

        // Nominal ADTs (unsealed and sealed) for variant bridging.
        let mut color_ctors = BTreeMap::new();
        color_ctors.insert("Red".to_string(), None);
        color_ctors.insert("Blue".to_string(), None);
        reg(
            &mut u,
            "Color",
            TypeDef::Adt(AdtDef {
                name: "Color".to_string(),
                qualified_name: "Color".to_string(),
                param_count: 0,
                constructors: color_ctors.clone(),
                ctor_order: vec!["Red".to_string(), "Blue".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );
        reg(
            &mut u,
            "SealedColor",
            TypeDef::Adt(AdtDef {
                name: "SealedColor".to_string(),
                qualified_name: "SealedColor".to_string(),
                param_count: 0,
                constructors: color_ctors,
                ctor_order: vec!["Red".to_string(), "Blue".to_string()],
                is_opaque: true,
                sealed: true,
            }),
        );

        // 1. [R15-B-HIGH-1] Contravariant nominal types overlap across disjoint args.
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Sink".to_string(), vec![Ty::Int]),
                &Ty::Named("Sink".to_string(), vec![Ty::String]),
                &span,
            )
            .expect("Sink overlap check must succeed"),
            "R15-B-HIGH-1 Sink[Int] and Sink[String] must overlap via Sink[Int | String]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Named("NotBox".to_string(), vec![Ty::Int]),
                &Ty::Named("NotBox".to_string(), vec![Ty::String]),
                &span,
            )
            .expect("NotBox overlap check must succeed"),
            "R15-B-HIGH-1 NotBox[Int] and NotBox[String] must overlap via NotBox[Int | String]"
        );

        // 2. [R15-B-HIGH-2] Callable Regex, EffectHandle, and bare-label Variant vs Function.
        let fn_str_bool = Ty::Function {
            arg: Box::new(Ty::String),
            ret: Box::new(Ty::Bool),
            effect: EffectRow::Empty,
        };
        let fn_int_bool = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Bool),
            effect: EffectRow::Empty,
        };
        assert!(
            u.canonical_eq_impl_overlaps_target(&Ty::Regex, &fn_str_bool, &span)
                .expect("Regex vs String -> Bool must succeed"),
            "R15-B-HIGH-2 Regex must overlap String -> Bool"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&fn_str_bool, &Ty::Regex, &span)
                .expect("String -> Bool vs Regex must succeed"),
            "R15-B-HIGH-2 String -> Bool must overlap Regex symmetrically"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&Ty::Regex, &fn_int_bool, &span)
                .expect("Regex vs Int -> Bool must succeed"),
            "R15-B-HIGH-2 Regex must remain disjoint from Int -> Bool"
        );

        let ask_handle = Ty::EffectHandle {
            tag: EffectTag::user(100, "Ask"),
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::String),
        };
        let fn_int_str = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::String),
            effect: EffectRow::Empty,
        };
        assert!(
            u.canonical_eq_impl_overlaps_target(&ask_handle, &fn_int_str, &span)
                .expect("EffectHandle vs Int -> String must succeed"),
            "R15-B-HIGH-2 EffectHandle(Int, String) must overlap Int -> String"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&ask_handle, &fn_str_bool, &span)
                .expect("EffectHandle vs String -> Bool must succeed"),
            "R15-B-HIGH-2 EffectHandle(Int, String) must remain disjoint from String -> Bool"
        );

        let bare_wrap = Ty::Variant(FieldRow::Extend {
            label: "Wrap".to_string(),
            ty: Box::new(Ty::Unit),
            tail: Box::new(FieldRow::Var(RowVarId(0))),
        });
        let closed_wrap = Ty::Variant(FieldRow::Extend {
            label: "Wrap".to_string(),
            ty: Box::new(Ty::Unit),
            tail: Box::new(FieldRow::Empty),
        });
        let fn_int_to_wrap_int = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Named("Wrap".to_string(), vec![Ty::Int])),
            effect: EffectRow::Empty,
        };
        let fn_int_to_wrap_str = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Named("Wrap".to_string(), vec![Ty::String])),
            effect: EffectRow::Empty,
        };
        let fn_int_to_open_var = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Variant(FieldRow::Extend {
                label: "Wrap".to_string(),
                ty: Box::new(Ty::Int),
                tail: Box::new(FieldRow::Var(RowVarId(1))),
            })),
            effect: EffectRow::Empty,
        };
        let fn_int_to_other_var = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Variant(FieldRow::Extend {
                label: "Other".to_string(),
                ty: Box::new(Ty::Int),
                tail: Box::new(FieldRow::Empty),
            })),
            effect: EffectRow::Empty,
        };
        assert!(
            u.canonical_eq_impl_overlaps_target(&bare_wrap, &fn_int_to_wrap_int, &span)
                .expect("bare-label vs Int -> Wrap[Int] must succeed"),
            "R15-B-HIGH-2 bare label [Wrap () | r] must overlap Int -> Wrap[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&bare_wrap, &fn_int_to_wrap_str, &span)
                .expect("bare-label vs Int -> Wrap[String] must succeed"),
            "R15-B-HIGH-2 bare label [Wrap () | r] must stay disjoint from Int -> Wrap[String]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&bare_wrap, &fn_int_to_open_var, &span)
                .expect("bare-label vs Int -> [Wrap Int | r] must succeed"),
            "R15-B-HIGH-2 bare label [Wrap () | r] must overlap Int -> [Wrap Int | r]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&bare_wrap, &fn_int_to_other_var, &span)
                .expect("bare-label vs Int -> [Other Int] must succeed"),
            "R16-B-HIGH-2 open variant [Wrap () | r] overlaps Int -> [Other Int] when r instantiates to [Other ()]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&closed_wrap, &fn_int_to_other_var, &span)
                .expect("closed variant vs Int -> [Other Int] must succeed"),
            "R16-B-HIGH-2 closed variant [Wrap ()] stays disjoint from closed [Other Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&closed_wrap, &fn_int_to_open_var, &span)
                .expect("closed variant vs fn must succeed"),
            "R16-B-HIGH-2 closed variant [Wrap ()] overlaps Int -> [Wrap Int | r] after bare-label tail closure"
        );

        // 3. [R15-B-HIGH-3] Empty-inhabited collections and `Never`-inhabited covariant ADTs.
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::List(Box::new(Ty::Int)),
                &Ty::List(Box::new(Ty::String)),
                &span,
            )
            .expect("List overlap must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Set(Box::new(Ty::Int)),
                &Ty::Set(Box::new(Ty::String)),
                &span,
            )
            .expect("Set overlap must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Map(Box::new(Ty::Int), Box::new(Ty::Bool)),
                &Ty::Map(Box::new(Ty::String), Box::new(Ty::Int)),
                &span,
            )
            .expect("Map overlap must succeed")
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Opt".to_string(), vec![Ty::Int]),
                &Ty::Named("Opt".to_string(), vec![Ty::String]),
                &span,
            )
            .expect("Opt overlap must succeed"),
            "R15-B-HIGH-3 Opt[Int] and Opt[String] overlap via Empty"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Named("ListBox".to_string(), vec![Ty::Int]),
                &Ty::Named("ListBox".to_string(), vec![Ty::String]),
                &span,
            )
            .expect("ListBox overlap must succeed"),
            "R15-B-HIGH-3 ListBox[Int] and ListBox[String] overlap via ListBox {{ xs = [] }}"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Either".to_string(), vec![Ty::Int, Ty::Bool]),
                &Ty::Named("Either".to_string(), vec![Ty::String, Ty::Bool]),
                &span,
            )
            .expect("Either overlap must succeed"),
            "R15-B-HIGH-3 Either[Int, Bool] and Either[String, Bool] overlap via Right true"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Either".to_string(), vec![Ty::Int, Ty::Int]),
                &Ty::Named("Either".to_string(), vec![Ty::String, Ty::String]),
                &span,
            )
            .expect("Either disjoint must succeed"),
            "R15-B-HIGH-3 Either[Int, Int] and Either[String, String] are provably disjoint"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Wrap".to_string(), vec![Ty::Int]),
                &Ty::Named("Wrap".to_string(), vec![Ty::String]),
                &span,
            )
            .expect("Wrap disjoint must succeed"),
            "R15-B-HIGH-3 Wrap[Int] and Wrap[String] are provably disjoint"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Named("Pair".to_string(), vec![Ty::Int, Ty::String]),
                &Ty::Named("Pair".to_string(), vec![Ty::String, Ty::Int]),
                &span,
            )
            .expect("Pair disjoint must succeed"),
            "R15-B-HIGH-3 Pair[Int, String] and Pair[String, Int] are provably disjoint"
        );

        // 4. [R15-B-HIGH-4] `(Ty::Variant, Ty::Variant)` sum/width subtyping and
        //    `(Ty::Variant, Ty::Named)` host-enum ADT bridging.
        let mk_var = |pairs: &[(&str, Ty)], open: bool| {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert((*k).to_string(), v.clone());
            }
            Ty::Variant(FieldRow::from_fields(
                map,
                if open { Some(RowVarId(0)) } else { None },
            ))
        };
        let v_a_int = mk_var(&[("A", Ty::Int)], false);
        let v_a_str = mk_var(&[("A", Ty::String)], false);
        let v_b_str = mk_var(&[("B", Ty::String)], false);
        let v_a_int_b_str = mk_var(&[("A", Ty::Int), ("B", Ty::String)], false);
        let v_a_str_b_str = mk_var(&[("A", Ty::String), ("B", Ty::String)], false);
        let v_empty_closed = mk_var(&[], false);

        assert!(
            u.canonical_eq_impl_overlaps_target(&v_a_int, &v_a_int_b_str, &span)
                .expect("variant width subtyping overlap check must succeed"),
            "R15-B-HIGH-4 [A Int] must overlap [A Int, B String]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&v_a_int_b_str, &v_a_str_b_str, &span)
                .expect("shared variant tag overlap check must succeed"),
            "R15-B-HIGH-4 [A Int, B String] must overlap [A String, B String] via B String"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&v_a_int, &v_b_str, &span)
                .expect("disjoint variant tag check must succeed"),
            "R15-B-HIGH-4 [A Int] and [B String] must remain disjoint"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&v_a_int, &v_a_str, &span)
                .expect("disjoint variant payload check must succeed"),
            "R15-B-HIGH-4 [A Int] and [A String] must remain disjoint"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&v_empty_closed, &v_a_int, &span)
                .expect("empty closed variant bottom check must succeed"),
            "R15-B-HIGH-4 empty closed variant [] is bottom and must overlap [A Int]"
        );

        let v_color = mk_var(&[("Red", Ty::Unit), ("Blue", Ty::Unit)], false);
        let v_green = mk_var(&[("Green", Ty::Unit)], false);
        let color_ty = Ty::Named("Color".to_string(), Vec::new());
        let sealed_color_ty = Ty::Named("SealedColor".to_string(), Vec::new());
        let unknown_adt_ty = Ty::Named("UnknownAdt".to_string(), Vec::new());
        assert!(
            u.canonical_eq_impl_overlaps_target(&v_color, &color_ty, &span)
                .expect("host variant vs Color must succeed"),
            "R15-B-HIGH-4 [Red (), Blue ()] must overlap unsealed ADT Color"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&color_ty, &v_color, &span)
                .expect("Color vs host variant must succeed"),
            "R15-B-HIGH-4 unsealed ADT Color must overlap [Red (), Blue ()] symmetrically"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&v_green, &color_ty, &span)
                .expect("disjoint host variant vs Color must succeed"),
            "R15-B-HIGH-4 [Green ()] must stay disjoint from Color"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&v_color, &sealed_color_ty, &span)
                .expect("host variant vs sealed ADT must succeed"),
            "R15-B-HIGH-4 [Red (), Blue ()] must stay disjoint from sealed opaque SealedColor"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&v_color, &unknown_adt_ty, &span)
                .expect("host variant vs unknown ADT must fail closed"),
            "R15-B-HIGH-4 unknown ADT must fail closed to overlapping against Ty::Variant"
        );

        // 5. [R15-B-LOW-1] Empty `Ty::Union(vec![])` is bottom (`Never`) and overlaps everything.
        assert!(
            u.canonical_eq_impl_overlaps_target(&Ty::Union(Vec::new()), &Ty::Int, &span)
                .expect("empty lhs union overlap must succeed"),
            "R15-B-LOW-1 empty Ty::Union([]) on lhs must overlap Ty::Int"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&Ty::Int, &Ty::Union(Vec::new()), &span)
                .expect("empty rhs union overlap must succeed"),
            "R15-B-LOW-1 empty Ty::Union([]) on rhs must overlap Ty::Int"
        );
    }

    #[test]
    fn r16_b_set_vs_fn_and_variant_adt_vs_fn_overlap() {
        use crate::common::{EffectRow, FieldRow, RowVarId, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::unify::{AdtDef, RecordDef, TypeDef};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let reg = |u: &mut Unifier, name: &str, def: TypeDef| {
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
            u.scopes.variance_epoch += 1;
        };

        let mut wrap_ctors = BTreeMap::new();
        wrap_ctors.insert("Wrap".to_string(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            "Wrap",
            TypeDef::Adt(AdtDef {
                name: "Wrap".to_string(),
                qualified_name: "Wrap".to_string(),
                param_count: 1,
                constructors: wrap_ctors,
                ctor_order: vec!["Wrap".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );

        let mut color_ctors = BTreeMap::new();
        color_ctors.insert("Red".to_string(), None);
        color_ctors.insert("Blue".to_string(), None);
        reg(
            &mut u,
            "Color",
            TypeDef::Adt(AdtDef {
                name: "Color".to_string(),
                qualified_name: "Color".to_string(),
                param_count: 0,
                constructors: color_ctors.clone(),
                ctor_order: vec!["Red".to_string(), "Blue".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );
        reg(
            &mut u,
            "SealedColor",
            TypeDef::Adt(AdtDef {
                name: "SealedColor".to_string(),
                qualified_name: "SealedColor".to_string(),
                param_count: 0,
                constructors: color_ctors,
                ctor_order: vec!["Red".to_string(), "Blue".to_string()],
                is_opaque: true,
                sealed: true,
            }),
        );
        reg(
            &mut u,
            "BoxRec",
            TypeDef::Record(RecordDef {
                name: "BoxRec".to_string(),
                qualified_name: "BoxRec".to_string(),
                param_count: 1,
                fields: vec![("v".to_string(), PortableTypeExpr::Var(0))],
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: false,
                sealed: false,
                contract: None,
            }),
        );

        // 1. [R16-B-HIGH-1] Set[Int] <: Set[Int | String] <: (Int | String) -> Bool <: String -> Bool.
        let set_int = Ty::Set(Box::new(Ty::Int));
        let fn_str_bool = Ty::Function {
            arg: Box::new(Ty::String),
            ret: Box::new(Ty::Bool),
            effect: EffectRow::Empty,
        };
        let fn_str_int = Ty::Function {
            arg: Box::new(Ty::String),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Empty,
        };
        assert!(
            u.canonical_eq_impl_overlaps_target(&set_int, &fn_str_bool, &span)
                .expect("Set[Int] vs String -> Bool must succeed"),
            "R16-B-HIGH-1 Set[Int] must overlap String -> Bool"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&fn_str_bool, &set_int, &span)
                .expect("String -> Bool vs Set[Int] must succeed"),
            "R16-B-HIGH-1 String -> Bool must overlap Set[Int] symmetrically"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&set_int, &fn_str_int, &span)
                .expect("Set[Int] vs String -> Int must succeed"),
            "R16-B-HIGH-1 Set[Int] must stay disjoint from String -> Int"
        );

        // 2. [R16-B-HIGH-2] Closed, multi-tag, open variants and unit-compatible ADTs vs Function.
        let mk_var = |pairs: &[(&str, Ty)], open: bool| {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert((*k).to_string(), v.clone());
            }
            Ty::Variant(FieldRow::from_fields(
                map,
                if open { Some(RowVarId(0)) } else { None },
            ))
        };
        let fn_int_to_wrap_int = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Named("Wrap".to_string(), vec![Ty::Int])),
            effect: EffectRow::Empty,
        };
        let fn_int_to_int = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Int),
            effect: EffectRow::Empty,
        };
        let fn_int_to_red_int = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(mk_var(&[("Red", Ty::Int)], false)),
            effect: EffectRow::Empty,
        };
        let fn_int_to_other_int = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(mk_var(&[("Other", Ty::Int)], false)),
            effect: EffectRow::Empty,
        };

        let closed_wrap = mk_var(&[("Wrap", Ty::Unit)], false);
        let multi_tag = mk_var(&[("Wrap", Ty::Unit), ("Other", Ty::Int)], false);
        let open_other = mk_var(&[("Other", Ty::Int)], true);
        let open_wrap_str = mk_var(&[("Wrap", Ty::String)], true);
        let empty_closed = mk_var(&[], false);

        assert!(
            u.canonical_eq_impl_overlaps_target(&closed_wrap, &fn_int_to_wrap_int, &span)
                .expect("closed [Wrap ()] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 closed [Wrap ()] must overlap Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&multi_tag, &fn_int_to_wrap_int, &span)
                .expect("[Wrap (), Other Int] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 multi-tag [Wrap (), Other Int] must overlap Int -> Wrap[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&multi_tag, &fn_int_to_other_int, &span)
                .expect("[Wrap (), Other Int] vs Int -> [Other Int] must succeed"),
            "R16-B-HIGH-2 [Wrap (), Other Int] must stay disjoint from Int -> [Other Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_other, &fn_int_to_wrap_int, &span)
                .expect("[Other Int | r] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 open [Other Int | r] must overlap Int -> Wrap[Int] via unseen Wrap"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&open_other, &fn_int_to_int, &span)
                .expect("[Other Int | r] vs Int -> Int must succeed"),
            "R16-B-HIGH-2 open [Other Int | r] must stay disjoint from Int -> Int"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&open_wrap_str, &fn_int_to_wrap_int, &span)
                .expect("[Wrap String | r] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 open [Wrap String | r] must stay disjoint from Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&empty_closed, &fn_int_to_int, &span)
                .expect("empty closed variant vs Int -> Int must succeed"),
            "R16-B-HIGH-2 empty closed variant is bottom and must overlap Int -> Int"
        );

        // Unit-compatible ADT vs Function (symmetric) and negative controls.
        let wrap_unit = Ty::Named("Wrap".to_string(), vec![Ty::Unit]);
        let wrap_int = Ty::Named("Wrap".to_string(), vec![Ty::Int]);
        let color_ty = Ty::Named("Color".to_string(), Vec::new());
        let sealed_color_ty = Ty::Named("SealedColor".to_string(), Vec::new());
        let box_unit = Ty::Named("BoxRec".to_string(), vec![Ty::Unit]);
        let secret_ty = Ty::Named("Secret-Bytes".to_string(), Vec::new());
        let userdata_ty = Ty::Named("UserData".to_string(), Vec::new());
        let unknown_ty = Ty::Named("UnknownHostAdt".to_string(), Vec::new());

        assert!(
            u.canonical_eq_impl_overlaps_target(&wrap_unit, &fn_int_to_wrap_int, &span)
                .expect("Wrap[Unit] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 Wrap[Unit] must overlap Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&fn_int_to_wrap_int, &wrap_unit, &span)
                .expect("Int -> Wrap[Int] vs Wrap[Unit] must succeed"),
            "R16-B-HIGH-2 Int -> Wrap[Int] must overlap Wrap[Unit] symmetrically"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&wrap_int, &fn_int_to_wrap_int, &span)
                .expect("Wrap[Int] vs Int -> Wrap[Int] must succeed"),
            "R16-B-HIGH-2 Wrap[Int] must stay disjoint from Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&color_ty, &fn_int_to_red_int, &span)
                .expect("Color vs Int -> [Red Int] must succeed"),
            "R16-B-HIGH-2 nullary ADT Color must overlap Int -> [Red Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&sealed_color_ty, &fn_int_to_red_int, &span)
                .expect("SealedColor vs Int -> [Red Int] must succeed"),
            "R16-B-HIGH-2 sealed opaque SealedColor must stay disjoint from Int -> [Red Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&box_unit, &fn_int_to_wrap_int, &span)
                .expect("record BoxRec vs fn must succeed"),
            "R16-B-HIGH-2 record BoxRec must stay disjoint from Int -> Wrap[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&secret_ty, &fn_int_to_red_int, &span)
                .expect("Secret-Bytes vs fn must succeed"),
            "R16-B-HIGH-2 Secret-Bytes must stay disjoint from Int -> [Red Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&userdata_ty, &fn_int_to_red_int, &span)
                .expect("UserData vs fn must succeed"),
            "R16-B-HIGH-2 UserData must stay disjoint from Int -> [Red Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&unknown_ty, &fn_int_to_red_int, &span)
                .expect("unknown ADT vs fn must fail closed"),
            "R16-B-HIGH-2 unknown nominal ADT must fail closed against Int -> [Red Int]"
        );
    }

    #[test]
    fn r16_a_metering_nested_named_coherence_variance_ref_and_custom_eq_count() {
        use crate::common::{EffectTag, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::interface::{ModuleId, ModuleInterface};
        use crate::compiler::unify::{
            AdtDef, ModuleExports, ModuleExportsData, ModuleOrigin, RecordDef, TypeDef,
            MAX_UNIFY_STEPS,
        };

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // 1. [R16-A-HIGH-1] Single-side Named/EffectHandle eq_head_scan_cost and nested
        //    long Ty::Named metering in types_overlap_eq, named_is_provably_uninhabited,
        //    normalize_target_for_eq_overlap, and ty_contains_forbidden_impl_type.
        let long_prefix = "L".repeat(4096);
        let long_a = Ty::Named(format!("{}A", long_prefix), Vec::new());
        let long_b = Ty::Named(format!("{}B", long_prefix), Vec::new());
        let long_eff = Ty::EffectHandle {
            tag: EffectTag::user(42, format!("{}Eff", long_prefix)),
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Bool),
        };
        assert!(
            Unifier::eq_head_scan_cost(&long_a, &Ty::Int) >= 65,
            "R16-A-HIGH-1 eq_head_scan_cost must charge str_cost for single-side Ty::Named"
        );
        assert!(
            Unifier::eq_head_scan_cost(&long_eff, &Ty::Int) >= 65,
            "R16-A-HIGH-1 eq_head_scan_cost must charge str_cost for single-side Ty::EffectHandle"
        );

        let mut u = Unifier::new(&meta);
        let tuple_a = Ty::Tuple(vec![long_a.clone(), long_a.clone()]);
        let tuple_b = Ty::Tuple(vec![long_b.clone(), long_b.clone()]);
        u.limits.unify_steps = 0;
        assert!(
            !u.canonical_eq_impl_overlaps_target(&tuple_a, &tuple_b, &span)
                .expect("nested long tuple overlap must succeed"),
            "distinct long named heads in 2-tuple should be disjoint"
        );
        assert!(
            u.limits.unify_steps >= 128,
            "R16-A-HIGH-1 nested long Ty::Named inside 2-tuple must charge str_cost in types_overlap_eq, spent {}",
            u.limits.unify_steps
        );

        // `normalize_target_for_eq_overlap` charges str_cost for nested long Named and EffectHandle.
        u.limits.unify_steps = 0;
        let _ = u
            .normalize_target_for_eq_overlap(&Ty::Tuple(vec![long_a.clone(), long_eff.clone()]), &span)
            .expect("normalize nested long Named + EffectHandle must succeed");
        assert!(
            u.limits.unify_steps >= 128,
            "R16-A-HIGH-1 normalize_target_for_eq_overlap must charge str_cost for Named and EffectHandle, spent {}",
            u.limits.unify_steps
        );

        // `named_is_provably_uninhabited` charges str_cost for long covariant ADT name/qname.
        let long_adt_name = format!("{}Cov", long_prefix);
        let mut long_cov_ctors = BTreeMap::new();
        long_cov_ctors.insert("Mk".to_string(), Some(PortableTypeExpr::Var(0)));
        let long_cov_def = TypeDef::Adt(AdtDef {
            name: long_adt_name.clone(),
            qualified_name: long_adt_name.clone(),
            param_count: 1,
            constructors: long_cov_ctors,
            ctor_order: vec!["Mk".to_string()],
            is_opaque: false,
            sealed: false,
        });
        u.scopes
            .canonical_type_defs
            .insert(long_adt_name.clone(), long_cov_def.clone());
        u.scopes.type_defs.insert(long_adt_name.clone(), long_cov_def);
        u.scopes.variance_epoch += 1;
        let _ = u.ensure_variance_table();
        u.limits.unify_steps = 0;
        assert!(
            !u.canonical_eq_impl_overlaps_target(
                &Ty::Named(long_adt_name.clone(), vec![Ty::Int]),
                &Ty::Named(long_adt_name.clone(), vec![Ty::String]),
                &span,
            )
            .expect("long covariant ADT overlap check must succeed"),
            "disjoint covariant ADT must stay disjoint"
        );
        assert!(
            u.limits.unify_steps >= 256,
            "R16-A-HIGH-1 named_is_provably_uninhabited must charge str_cost for name and qname, spent {}",
            u.limits.unify_steps
        );

        // `ty_contains_forbidden_impl_type` debits str_cost for long Named from RepWalkCtx.budget.
        let mut forb_ctx = RepWalkCtx::with_budget(32);
        assert!(
            u.ty_contains_forbidden_impl_type(&long_a, &mut forb_ctx, 0),
            "R16-A-HIGH-1 ty_contains_forbidden_impl_type must fail closed when str_cost exceeds budget"
        );
        let mut big_forb_ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        assert!(
            !u.ty_contains_forbidden_impl_type(&long_a, &mut big_forb_ctx, 0),
            "clean long Named within budget must not be rejected"
        );
        assert!(
            big_forb_ctx.consumed_steps(TRAIT_REP_WALK_BUDGET) >= 65,
            "R16-A-HIGH-1 ty_contains_forbidden_impl_type must debit str_cost(name), consumed {}",
            big_forb_ctx.consumed_steps(TRAIT_REP_WALK_BUDGET)
        );

        // 2. [R16-A-MED-1] Long trait_name and origin.1 / dict_field_name metering in
        //    open_interface_top_level and import_module_impls.
        let long_trait = format!("T{}", "X".repeat(4096));
        let long_origin_a = format!("{}__a", "O".repeat(4096));
        let long_origin_b = format!("{}__b", "O".repeat(4096));
        let make_exports = |impls: Vec<Arc<ImplDef>>| {
            let traits = ModuleTraitExports {
                impls,
                ..Default::default()
            };
            ModuleExports::new(
                ModuleExportsData {
                    schemes: HashMap::new(),
                    traits,
                    nested: HashMap::new(),
                    internal_contracts: Vec::new(),
                    is_pure_init: true,
                    has_module_init_mut: false,
                    init_executes_call: false,
                    has_escaping_mut_factory: false,
                    expose_types_to_outer: false,
                    has_contracts_in_subtree: false,
                    std_map_path_exports: HashMap::new(),
                    has_std_map_path_in_subtree: false,
                    has_opaque_module_ty_in_subtree: false,
                },
                ModuleOrigin::BuiltinOrEnv,
            )
        };
        let imp_existing = Arc::new(ImplDef {
            trait_name: long_trait.clone(),
            target_template: Ty::Int,
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(1)),
            dict_field_name: long_origin_a.clone(),
            origin: (ModuleId([3; 32]), long_origin_a.clone()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });
        let imp_incoming = Arc::new(ImplDef {
            trait_name: long_trait.clone(),
            target_template: Ty::String,
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(2)),
            dict_field_name: long_origin_b.clone(),
            origin: (ModuleId([3; 32]), long_origin_b.clone()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: false,
        });

        let mut u_open = Unifier::new(&meta);
        u_open.push_impl_def(Arc::clone(&imp_existing));
        let iface = ModuleInterface::empty(ModuleId([9; 32]), "r16_iface", false);
        let exports = make_exports(vec![Arc::clone(&imp_incoming)]);
        u_open.limits.unify_steps = 0;
        u_open
            .open_interface_top_level(&iface, Some(UniqueSymbol(99)), &exports, &span)
            .expect("open_interface_top_level disjoint long trait impl must succeed");
        assert!(
            u_open.limits.unify_steps >= 190,
            "R16-A-MED-1 open_interface_top_level must charge str_cost for trait_name and origin.1, spent {}",
            u_open.limits.unify_steps
        );

        let mut u_imp = Unifier::new(&meta);
        u_imp.push_impl_def(Arc::clone(&imp_existing));
        let mut backing_names: HashSet<String> = HashSet::new();
        u_imp.limits.unify_steps = 0;
        u_imp
            .import_module_impls(&exports.traits, None, &[], &mut backing_names, &span)
            .expect("import_module_impls disjoint long trait impl must succeed");
        assert!(
            u_imp.limits.unify_steps >= 190,
            "R16-A-MED-1 import_module_impls must charge str_cost for trait_name and origin.1, spent {}",
            u_imp.limits.unify_steps
        );

        // 3. [R16-A-MED-2] Zero-clone adt_param_variances_cached_ref, metered contravariant
        //    multi-param Sink[a0..aN], and binary_search on never_overflow (> 64 params).
        let mut u_var = Unifier::new(&meta);
        let sink_params = 128usize;
        let sink_fields: Vec<(String, PortableTypeExpr)> = (0..sink_params)
            .map(|i| {
                (
                    format!("f{}", i),
                    PortableTypeExpr::Function {
                        arg: Box::new(PortableTypeExpr::Var(i as u32)),
                        ret: Box::new(PortableTypeExpr::Int),
                        effects: None,
                    },
                )
            })
            .collect();
        let sink_def = TypeDef::Record(RecordDef {
            name: "WideSink".to_string(),
            qualified_name: "WideSink".to_string(),
            param_count: sink_params,
            fields: sink_fields,
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        u_var
            .scopes
            .canonical_type_defs
            .insert("WideSink".to_string(), sink_def.clone());
        u_var.scopes.type_defs.insert("WideSink".to_string(), sink_def);

        // BigCov has 72 covariant params; sole constructor carries Var(70) (index >= 64).
        let big_cov_params = 72usize;
        let mut big_cov_ctors = BTreeMap::new();
        big_cov_ctors.insert(
            "Hold".to_string(),
            Some(PortableTypeExpr::Tuple(
                (0..big_cov_params)
                    .map(|i| PortableTypeExpr::Var(i as u32))
                    .collect(),
            )),
        );
        let big_cov_def = TypeDef::Adt(AdtDef {
            name: "BigCov".to_string(),
            qualified_name: "BigCov".to_string(),
            param_count: big_cov_params,
            constructors: big_cov_ctors,
            ctor_order: vec!["Hold".to_string()],
            is_opaque: false,
            sealed: false,
        });
        u_var
            .scopes
            .canonical_type_defs
            .insert("BigCov".to_string(), big_cov_def.clone());
        u_var
            .scopes
            .type_defs
            .insert("BigCov".to_string(), big_cov_def);
        u_var.scopes.variance_epoch += 1;
        let _ = u_var.ensure_variance_table();

        // Pointer identity confirms zero-clone borrow from variance_cache.
        let ref_a = u_var
            .adt_param_variances_cached_ref("WideSink")
            .expect("WideSink variances must be cached");
        let ref_b = u_var
            .adt_param_variances_cached_ref("WideSink")
            .expect("WideSink variances must be cached");
        assert!(
            core::ptr::eq(ref_a.as_ptr(), ref_b.as_ptr()) && ref_a.len() == sink_params,
            "R16-A-MED-2 adt_param_variances_cached_ref must borrow directly without cloning"
        );

        let sink_lhs = Ty::Named("WideSink".to_string(), vec![Ty::Int; sink_params]);
        let sink_rhs = Ty::Named("WideSink".to_string(), vec![Ty::String; sink_params]);
        u_var.limits.unify_steps = 0;
        assert!(
            u_var
                .canonical_eq_impl_overlaps_target(&sink_lhs, &sink_rhs, &span)
                .expect("WideSink overlap must succeed"),
            "contravariant WideSink must overlap across disjoint args"
        );
        assert!(
            u_var.limits.unify_steps >= sink_params,
            "R16-A-MED-2 contravariant multi-param loop must charge a1.len() steps, spent {}",
            u_var.limits.unify_steps
        );

        // Overflow (> 64) covariant disjoint slot exercises never_overflow.binary_search(&70).
        let big_lhs = Ty::Named("BigCov".to_string(), vec![Ty::Int; big_cov_params]);
        let mut big_rhs_args = vec![Ty::Int; big_cov_params];
        big_rhs_args[70] = Ty::String;
        let big_rhs = Ty::Named("BigCov".to_string(), big_rhs_args);
        assert!(
            !u_var
                .canonical_eq_impl_overlaps_target(&big_lhs, &big_rhs, &span)
                .expect("BigCov overflow slot check must succeed"),
            "R16-A-MED-2 BigCov with disjoint covariant slot 70 (> 64) must be provably disjoint via binary_search"
        );

        // 4. [R16-A-LOW-1] O(1) custom_canonical_eq_count exits with zero steps when only
        //    shadowed non-canonical Eq impls and prelude canonical Eq impls are in scope,
        //    and meters every bucket entry once a custom canonical impl Eq is pushed.
        let mut u_cnt = Unifier::new(&meta);
        u_cnt.push_impl_def(Arc::new(ImplDef {
            trait_name: "Eq".to_string(),
            target_template: Ty::Int,
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(1)),
            dict_field_name: "__eq_prelude_int".to_string(),
            origin: (ModuleId::LOCAL, "__eq_prelude_int".to_string()),
            has_escape_sink: false,
            is_canonical_eq: true,
            has_canonical_eq_sig: true,
        }));
        for i in 0..400usize {
            u_cnt.push_impl_def(Arc::new(ImplDef {
                trait_name: "Eq".to_string(),
                target_template: Ty::Named(format!("Shadow{}", i), Vec::new()),
                param_count: 0,
                effect_param_count: 0,
                effect_tags: Vec::new(),
                effect_tail_var: None,
                constraints: Vec::new(),
                access: DictAccess::Local(UniqueSymbol(10 + i)),
                dict_field_name: format!("__shadow_eq_{}", i),
                origin: (ModuleId::LOCAL, format!("__shadow_eq_{}", i)),
                has_escape_sink: false,
                is_canonical_eq: false,
                has_canonical_eq_sig: false,
            }));
        }
        assert_eq!(u_cnt.traits.custom_canonical_eq_count, 0);
        u_cnt.limits.unify_steps = 0;
        assert!(
            u_cnt
                .find_overlapping_canonical_eq_impl_from(&Ty::Int, 0, &span)
                .expect("zero custom canonical Eq check must succeed")
                .is_none()
        );
        assert_eq!(
            u_cnt.limits.unify_steps, 0,
            "R16-A-LOW-1 custom_canonical_eq_count == 0 must exit in O(1) with 0 steps"
        );

        let before_custom_len = u_cnt.traits.impl_defs.len();
        u_cnt.push_impl_def(Arc::new(ImplDef {
            trait_name: "Eq".to_string(),
            target_template: Ty::Named("CustomEqTarget".to_string(), Vec::new()),
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(900)),
            dict_field_name: "__custom_eq".to_string(),
            origin: (ModuleId::LOCAL, "__custom_eq".to_string()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: true,
        }));
        assert_eq!(u_cnt.traits.custom_canonical_eq_count, 1);
        u_cnt.limits.unify_steps = 0;
        assert!(
            u_cnt
                .find_overlapping_canonical_eq_impl_from(&Ty::Int, 0, &span)
                .expect("custom canonical Eq scan must succeed")
                .is_none()
        );
        assert!(
            u_cnt.limits.unify_steps >= 402,
            "R16-A-LOW-1 when custom canonical Eq exists, every bucket entry must be metered, spent {}",
            u_cnt.limits.unify_steps
        );

        // Rollback via split_off_impl_defs and truncate_impl_defs keeps count exact.
        let popped = u_cnt.split_off_impl_defs(before_custom_len);
        assert_eq!(popped.len(), 1);
        assert_eq!(u_cnt.traits.custom_canonical_eq_count, 0);
        u_cnt.push_impl_def(Arc::clone(&popped[0]));
        assert_eq!(u_cnt.traits.custom_canonical_eq_count, 1);
        u_cnt.truncate_impl_defs(before_custom_len);
        assert_eq!(u_cnt.traits.custom_canonical_eq_count, 0);
        u_cnt.limits.unify_steps = MAX_UNIFY_STEPS;
        assert!(
            u_cnt
                .find_overlapping_canonical_eq_impl_from(&Ty::Int, 0, &span)
                .expect("after rollback custom_canonical_eq_count == 0 must exit in O(1)")
                .is_none()
        );
    }

    #[test]
    fn r17_curried_bare_label_sealed_opaque_adt_and_zero_alloc_overlap() {
        use crate::common::{EffectTag, Source, Span};
        use crate::compiler::hoist::HoistMeta;
        use crate::compiler::interface::ModuleId;
        use crate::compiler::unify::{AdtDef, TypeDef};

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let reg = |u: &mut Unifier, name: &str, def: TypeDef| {
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
            u.scopes.variance_epoch += 1;
        };

        // Unsealed Wrap[a] = | Wrap a
        let mut wrap_ctors = BTreeMap::new();
        wrap_ctors.insert("Wrap".to_string(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            "Wrap",
            TypeDef::Adt(AdtDef {
                name: "Wrap".to_string(),
                qualified_name: "Wrap".to_string(),
                param_count: 1,
                constructors: wrap_ctors,
                ctor_order: vec!["Wrap".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );

        // Same-file sealed opaque Secret[a] = | Wrap a (constructors retained)
        let mut secret_ctors = BTreeMap::new();
        secret_ctors.insert("Wrap".to_string(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            "Secret@m",
            TypeDef::Adt(AdtDef {
                name: "Secret".to_string(),
                qualified_name: "Secret@m".to_string(),
                param_count: 1,
                constructors: secret_ctors,
                ctor_order: vec!["Wrap".to_string()],
                is_opaque: true,
                sealed: true,
            }),
        );
        reg(
            &mut u,
            "SecretAlias",
            TypeDef::Alias {
                name: "SecretAlias".to_string(),
                qualified_name: "SecretAlias".to_string(),
                param_count: 1,
                target: PortableTypeExpr::Named(
                    "Secret@m".to_string(),
                    vec![PortableTypeExpr::Var(0)],
                ),
            },
        );

        // Same-file sealed opaque nullary SealedColor = | Red | Blue
        let mut sealed_color_ctors = BTreeMap::new();
        sealed_color_ctors.insert("Red".to_string(), None);
        sealed_color_ctors.insert("Blue".to_string(), None);
        reg(
            &mut u,
            "SealedColor@m",
            TypeDef::Adt(AdtDef {
                name: "SealedColor".to_string(),
                qualified_name: "SealedColor@m".to_string(),
                param_count: 0,
                constructors: sealed_color_ctors,
                ctor_order: vec!["Red".to_string(), "Blue".to_string()],
                is_opaque: true,
                sealed: true,
            }),
        );

        // Separate-compilation sealed opaque ErasedSecret (constructors erased)
        reg(
            &mut u,
            "ErasedSecret@ext",
            TypeDef::Adt(AdtDef {
                name: "ErasedSecret".to_string(),
                qualified_name: "ErasedSecret@ext".to_string(),
                param_count: 0,
                constructors: BTreeMap::new(),
                ctor_order: Vec::new(),
                is_opaque: true,
                sealed: true,
            }),
        );

        // Distinct unrelated ADT OtherAdt = | Other Int
        let mut other_ctors = BTreeMap::new();
        other_ctors.insert("Other".to_string(), Some(PortableTypeExpr::Int));
        reg(
            &mut u,
            "OtherAdt",
            TypeDef::Adt(AdtDef {
                name: "OtherAdt".to_string(),
                qualified_name: "OtherAdt".to_string(),
                param_count: 0,
                constructors: other_ctors,
                ctor_order: vec!["Other".to_string()],
                is_opaque: false,
                sealed: false,
            }),
        );

        let mk_fn = |a: Ty, r: Ty| Ty::Function {
            arg: Box::new(a),
            ret: Box::new(r),
            effect: EffectRow::Empty,
        };
        let mk_var = |pairs: &[(&str, Ty)], open: bool| {
            let mut map = BTreeMap::new();
            for (k, v) in pairs {
                map.insert((*k).to_string(), v.clone());
            }
            Ty::Variant(FieldRow::from_fields(
                map,
                if open { Some(RowVarId(0)) } else { None },
            ))
        };

        // 1. [R17-B-HIGH-1] Curried bare-label constructor functions.
        let closed_wrap = mk_var(&[("Wrap", Ty::Unit)], false);
        let open_other = mk_var(&[("Other", Ty::Int)], true);
        let wrap_unit = Ty::Named("Wrap".to_string(), vec![Ty::Unit]);
        let wrap_int = Ty::Named("Wrap".to_string(), vec![Ty::Int]);
        let curried_unit_wrap = mk_fn(Ty::Unit, mk_fn(Ty::Int, wrap_int.clone()));
        let curried_var_wrap = mk_fn(Ty::Var(TyVarId(0)), mk_fn(Ty::Int, wrap_int.clone()));
        let curried_unit_int = mk_fn(Ty::Unit, mk_fn(Ty::Int, Ty::Int));
        let curried_int_wrap = mk_fn(Ty::Int, mk_fn(Ty::Int, wrap_int.clone()));

        assert!(
            u.canonical_eq_impl_overlaps_target(&closed_wrap, &curried_unit_wrap, &span)
                .expect("[Wrap ()] vs () -> Int -> Wrap[Int] must succeed"),
            "R17-B-HIGH-1 [Wrap ()] must overlap () -> Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&curried_unit_wrap, &closed_wrap, &span)
                .expect("() -> Int -> Wrap[Int] vs [Wrap ()] must succeed"),
            "R17-B-HIGH-1 () -> Int -> Wrap[Int] must overlap [Wrap ()] symmetrically"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&closed_wrap, &curried_var_wrap, &span)
                .expect("[Wrap ()] vs a -> Int -> Wrap[Int] must succeed"),
            "R17-B-HIGH-1 [Wrap ()] must overlap a -> Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&wrap_unit, &curried_unit_wrap, &span)
                .expect("Wrap[()] vs () -> Int -> Wrap[Int] must succeed"),
            "R17-B-HIGH-1 Wrap[()] must overlap () -> Int -> Wrap[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&open_other, &curried_unit_wrap, &span)
                .expect("[Other Int | r] vs () -> Int -> Wrap[Int] must succeed"),
            "R17-B-HIGH-1 [Other Int | r] must overlap () -> Int -> Wrap[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&closed_wrap, &curried_unit_int, &span)
                .expect("[Wrap ()] vs () -> Int -> Int must succeed"),
            "R17-B-HIGH-1 [Wrap ()] must stay disjoint from () -> Int -> Int"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&closed_wrap, &curried_int_wrap, &span)
                .expect("[Wrap ()] vs Int -> Int -> Wrap[Int] must succeed"),
            "R17-B-HIGH-1 [Wrap ()] must stay disjoint from Int -> Int -> Wrap[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&open_other, &curried_unit_int, &span)
                .expect("[Other Int | r] vs () -> Int -> Int must succeed"),
            "R17-B-HIGH-1 [Other Int | r] must stay disjoint from () -> Int -> Int"
        );

        // 2. [R17-B-HIGH-2] Sealed opaque ADT vs its own unapplied payload constructor.
        let secret_unit = Ty::Named("Secret@m".to_string(), vec![Ty::Unit]);
        let secret_int = Ty::Named("Secret@m".to_string(), vec![Ty::Int]);
        let secret_str = Ty::Named("Secret@m".to_string(), vec![Ty::String]);
        let secret_alias_int = Ty::Named("SecretAlias".to_string(), vec![Ty::Int]);
        let sealed_color = Ty::Named("SealedColor@m".to_string(), Vec::new());
        let erased_secret = Ty::Named("ErasedSecret@ext".to_string(), Vec::new());
        let other_adt = Ty::Named("OtherAdt".to_string(), Vec::new());

        let fn_int_to_secret_int = mk_fn(Ty::Int, secret_int.clone());
        let fn_curried_secret_int = mk_fn(Ty::Unit, mk_fn(Ty::Int, secret_int.clone()));
        let fn_int_to_var = mk_fn(Ty::Int, Ty::Var(TyVarId(0)));
        let fn_int_to_secret_alias = mk_fn(Ty::Int, secret_alias_int);
        let fn_int_to_secret_str = mk_fn(Ty::Int, secret_str);
        let fn_int_to_red_int = mk_fn(Ty::Int, mk_var(&[("Red", Ty::Int)], false));
        let fn_int_to_sealed_color = mk_fn(Ty::Int, sealed_color.clone());
        let fn_unit_to_erased = mk_fn(Ty::Unit, erased_secret.clone());
        let fn_curried_erased = mk_fn(Ty::Unit, mk_fn(Ty::Int, erased_secret.clone()));
        let fn_int_to_int = mk_fn(Ty::Int, Ty::Int);
        let fn_int_to_other = mk_fn(Ty::Int, other_adt);

        assert!(
            u.canonical_eq_impl_overlaps_target(&secret_unit, &fn_int_to_secret_int, &span)
                .expect("Secret[()] vs Int -> Secret[Int] must succeed"),
            "R17-B-HIGH-2 sealed opaque Secret[()] must overlap Int -> Secret[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&fn_int_to_secret_int, &secret_unit, &span)
                .expect("Int -> Secret[Int] vs Secret[()] must succeed"),
            "R17-B-HIGH-2 Int -> Secret[Int] must overlap Secret[()] symmetrically"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&secret_unit, &fn_curried_secret_int, &span)
                .expect("Secret[()] vs () -> Int -> Secret[Int] must succeed"),
            "R17-B-HIGH-2 sealed opaque Secret[()] must overlap () -> Int -> Secret[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&secret_unit, &fn_int_to_var, &span)
                .expect("Secret[()] vs Int -> a must succeed"),
            "R17-B-HIGH-2 sealed opaque Secret[()] must overlap Int -> a"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&secret_unit, &fn_int_to_secret_alias, &span)
                .expect("Secret[()] vs Int -> SecretAlias[Int] must succeed"),
            "R17-B-HIGH-2 sealed opaque Secret[()] must overlap alias Int -> SecretAlias[Int]"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&erased_secret, &fn_unit_to_erased, &span)
                .expect("ErasedSecret vs () -> ErasedSecret must succeed"),
            "R17-B-HIGH-2 erased-ctor sealed opaque ErasedSecret must overlap () -> ErasedSecret"
        );
        assert!(
            u.canonical_eq_impl_overlaps_target(&erased_secret, &fn_curried_erased, &span)
                .expect("ErasedSecret vs () -> Int -> ErasedSecret must succeed"),
            "R17-B-HIGH-2 erased-ctor sealed opaque ErasedSecret must overlap () -> Int -> ErasedSecret"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&sealed_color, &fn_int_to_red_int, &span)
                .expect("SealedColor vs Int -> [Red Int] must succeed"),
            "R17-B-HIGH-2 nullary SealedColor must stay disjoint from Int -> [Red Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&sealed_color, &fn_int_to_sealed_color, &span)
                .expect("SealedColor vs Int -> SealedColor must succeed"),
            "R17-B-HIGH-2 nullary SealedColor must stay disjoint from Int -> SealedColor"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&secret_int, &fn_int_to_secret_int, &span)
                .expect("Secret[Int] vs Int -> Secret[Int] must succeed"),
            "R17-B-HIGH-2 Secret[Int] must stay disjoint from Int -> Secret[Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&secret_unit, &fn_int_to_secret_str, &span)
                .expect("Secret[()] vs Int -> Secret[String] must succeed"),
            "R17-B-HIGH-2 Secret[()] must stay disjoint from Int -> Secret[String]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&erased_secret, &fn_int_to_int, &span)
                .expect("ErasedSecret vs Int -> Int must succeed"),
            "R17-B-HIGH-2 erased-ctor ErasedSecret must stay disjoint from Int -> Int"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&erased_secret, &fn_int_to_red_int, &span)
                .expect("ErasedSecret vs Int -> [Red Int] must succeed"),
            "R17-B-HIGH-2 erased-ctor ErasedSecret must stay disjoint from Int -> [Red Int]"
        );
        assert!(
            !u.canonical_eq_impl_overlaps_target(&erased_secret, &fn_int_to_other, &span)
                .expect("ErasedSecret vs Int -> OtherAdt must succeed"),
            "R17-B-HIGH-2 erased-ctor ErasedSecret must stay disjoint from Int -> OtherAdt"
        );

        // Long-name metering in `ty_overlaps_sealed_adt_ctor`.
        let long_sec_name = format!("{}Sec@m", "S".repeat(4096));
        let long_ctor_name = format!("{}Ctor", "C".repeat(4096));
        let mut long_sec_ctors = BTreeMap::new();
        long_sec_ctors.insert(long_ctor_name.clone(), Some(PortableTypeExpr::Var(0)));
        reg(
            &mut u,
            &long_sec_name,
            TypeDef::Adt(AdtDef {
                name: long_sec_name.clone(),
                qualified_name: long_sec_name.clone(),
                param_count: 1,
                constructors: long_sec_ctors,
                ctor_order: vec![long_ctor_name],
                is_opaque: true,
                sealed: true,
            }),
        );
        let long_sec_unit = Ty::Named(long_sec_name.clone(), vec![Ty::Unit]);
        let long_sec_int = Ty::Named(long_sec_name, vec![Ty::Int]);
        let fn_int_to_long_sec = mk_fn(Ty::Int, long_sec_int);
        u.limits.unify_steps = 0;
        assert!(
            u.canonical_eq_impl_overlaps_target(&long_sec_unit, &fn_int_to_long_sec, &span)
                .expect("long sealed opaque ADT overlap must succeed"),
            "R17-B-HIGH-2 long sealed opaque ADT must overlap its own unapplied ctor"
        );
        assert!(
            u.limits.unify_steps >= 256,
            "R17-B-HIGH-2 ty_overlaps_sealed_adt_ctor must charge str_cost for long owner, target, and ctor names, spent {}",
            u.limits.unify_steps
        );

        // 3. [R17-A-MED-1] `normalize_target_for_eq_overlap` strips `Ty::Function.effect`
        //    to `EffectRow::Empty` in O(1) regardless of effect row size.
        let mut big_tags = BTreeSet::new();
        for i in 0..512u64 {
            big_tags.insert(EffectTag::user(i, format!("EffTag{}", i)));
        }
        let fn_big_eff = Ty::Function {
            arg: Box::new(Ty::Int),
            ret: Box::new(Ty::Bool),
            effect: EffectRow::from_tags(big_tags, None),
        };
        u.limits.unify_steps = 0;
        let (norm_fn, _) = u
            .normalize_target_for_eq_overlap(&fn_big_eff, &span)
            .expect("normalizing function with large EffectRow must succeed");
        match norm_fn {
            Ty::Function { arg, ret, effect } => {
                assert_eq!(*arg, Ty::Int);
                assert_eq!(*ret, Ty::Bool);
                assert_eq!(
                    effect,
                    EffectRow::Empty,
                    "R17-A-MED-1 normalized Ty::Function must strip effect row to EffectRow::Empty"
                );
            }
            other => panic!("expected Ty::Function after normalization, got {:?}", other),
        }
        assert!(
            u.limits.unify_steps <= 4,
            "R17-A-MED-1 normalizing Ty::Function must be O(1) regardless of EffectRow size, spent {}",
            u.limits.unify_steps
        );

        // 4. [R17-A-LOW-1] `find_overlapping_canonical_eq_impl_from` returns `Some(Arc<ImplDef>)`
        //    directly without cloning `target_template`.
        let custom_imp = Arc::new(ImplDef {
            trait_name: "Eq".to_string(),
            target_template: Ty::Named("Wrap".to_string(), vec![Ty::Int]),
            param_count: 0,
            effect_param_count: 0,
            effect_tags: Vec::new(),
            effect_tail_var: None,
            constraints: Vec::new(),
            access: DictAccess::Local(UniqueSymbol(777)),
            dict_field_name: "__r17_eq_wrap_int".to_string(),
            origin: (ModuleId::LOCAL, "__r17_eq_wrap_int".to_string()),
            has_escape_sink: false,
            is_canonical_eq: false,
            has_canonical_eq_sig: true,
        });
        u.push_impl_def(Arc::clone(&custom_imp));
        let found_imp = u
            .find_overlapping_canonical_eq_impl_from(&wrap_int, 0, &span)
            .expect("find_overlapping_canonical_eq_impl_from must succeed")
            .expect("Wrap[Int] must overlap custom impl Eq for Wrap[Int]");
        assert!(
            Arc::ptr_eq(&found_imp, &custom_imp),
            "R17-A-LOW-1 find_overlapping_canonical_eq_impl_from must return the Arc<ImplDef> without cloning target_template"
        );
    }
}
