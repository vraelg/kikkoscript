//! Static single-parameter traits (`trait` / `impl`) and compile-time
//! dictionary constraint solving for KikkoScript's Hybrid B type system.
//!
//! At runtime every trait dictionary is a plain immutable KikkoScript record
//! of functions (`{ describe: x -> ... }`) — zero new VM opcodes and zero
//! global mutable dispatch tables.

use crate::{
    common::{
        Span, Spanned,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Scheme, TraitBound, Ty,
        TyVarId, VarKind,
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

use super::{hybrid::RepWalkCtx, Unifier};

const MAX_IMPL_SEARCH_DEPTH: usize = 16;
const TRAIT_REP_WALK_BUDGET: usize = 4_096;
const MAX_SINK_SEARCH_STEPS: usize = 4_096;

struct ReduceCtx<'a> {
    gen_set: &'a HashSet<TyVarId>,
    gen_row_set: &'a HashSet<RowVarId>,
    allow_abstract: bool,
    allow_existing_abstract: bool,
    abstracted: &'a mut Vec<(TraitBound, UniqueSymbol)>,
    used_abstracted: bool,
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
    /// Statically verified alphabetical slot indices (`RecordData::Small`
    /// index) for closed/nominal record field accesses (`Base::Field`) and
    /// `Pattern::Record` subpatterns, used by `Compiler` to emit guarded
    /// `Opcode::FieldAt` / `Opcode::LoadFieldAt`.
    pub field_slots: HashMap<crate::common::SpanKey, u16>,
    /// Spans of `Base::NominalRecord` constructions and `Pattern::Record`
    /// patterns targeting an ADT variant declared with an inline record payload
    /// (e.g. `Parse-Node { alias, rule }`, `Circle { radius = 5.0 }`).
    pub struct_variant_ctors: HashSet<crate::common::SpanKey>,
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
            && self.struct_variant_ctors.is_empty()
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
    /// Required sub-constraints `(required_trait_name, ty_param_indices, effect_spec)`.
    pub constraints: Vec<(String, Vec<usize>, ConstraintEffect)>,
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
}

/// Local given dictionary available inside a constrained `impl` or explicitly
/// constrained function (`Describe a => ...` or `Render a can e => ...`).
#[derive(Debug, Clone)]
pub(super) struct GivenDict {
    pub trait_name: String,
    pub target_ty: Ty,
    pub effect: Option<EffectRow>,
    pub expr: DictExpr,
}

/// Active self-impl context allowing direct zero-allocation recursive calls to
/// the current `impl`'s own methods.
#[derive(Debug, Clone)]
pub(super) struct ActiveSelfImpl {
    pub trait_name: String,
    pub skolem_target: Ty,
    pub effect: Option<EffectRow>,
    pub method_syms: HashMap<String, UniqueSymbol>,
}

/// Unsolved trait constraint recorded during expression inference.
#[derive(Debug, Clone)]
pub(super) struct WantedConstraint {
    pub id: usize,
    pub trait_name: String,
    pub ty: Ty,
    pub effect: Option<EffectRow>,
    pub span: Span,
    pub method_name: Option<String>,
    /// Instantiated method/call-site type so escape-sink propagation also
    /// covers extra method-level type/effect parameters.
    pub method_ty: Option<Ty>,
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

/// Trait, impl, type, and boundary-contract exports collected when inferring a `mod do ... end` or file module.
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
    pub impls: Vec<ImplDef>,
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
                            let resolved_ty = u.resolve_ty(&wc.ty);
                            return match &wc.effect {
                                Some(e) => {
                                    let resolved_eff = u.resolve_effect_row(e);
                                    (
                                        format!(
                                            "{}<{:?} / {:?}>",
                                            wc.trait_name, resolved_ty, resolved_eff
                                        ),
                                        format!(
                                            "{}<{} can {:?}>",
                                            wc.trait_name, resolved_ty, resolved_eff
                                        ),
                                    )
                                }
                                None => (
                                    format!("{}<{:?}>", wc.trait_name, resolved_ty),
                                    format!("{}<{}>", wc.trait_name, resolved_ty),
                                ),
                            };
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
            DictExpr::ImplRef(_) | DictExpr::SelfImplMethod(_) => {}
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
        mut pending: Vec<DeferredTupleIndex>,
    ) -> Result<Vec<DeferredTupleIndex>, Syntax> {
        if pending.is_empty() {
            return Ok(pending);
        }
        for _ in 0..64 {
            let mut any_changed = false;
            let mut next_pending = Vec::with_capacity(pending.len());
            for ti in pending {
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
            if !any_changed || pending.is_empty() {
                break;
            }
        }
        Ok(pending)
    }

    /// Opportunistically drains all concrete deferred tuple-index constraints
    /// across active stack frames.
    ///
    /// When `trail_depth == 0`, solved entries are removed directly from their
    /// frames. When `trail_depth > 0` (speculative backtracking), outer frames
    /// are never mutated; solved IDs are recorded in `solved_tuple_indices`
    /// (`TrailMap`) so `rollback_trail` restores every constraint losslessly.
    pub(super) fn drain_active_tuple_indices(&mut self, span: &Span) -> Result<(), Syntax> {
        if !self.has_pending_tuple_indices() {
            return Ok(());
        }
        self.charge_pending_tuple_indices_cost(span)?;
        if self.arena.trail_depth == 0 {
            for _ in 0..64 {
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
                if !any_changed || !self.has_pending_tuple_indices() {
                    break;
                }
            }
        } else {
            for _ in 0..64 {
                let mut any_changed = false;
                let frame_count = self.traits.tuple_index_stack.len();
                for idx in (0..frame_count).rev() {
                    let len = self.traits.tuple_index_stack[idx].len();
                    for pos in 0..len {
                        let ti_id = self.traits.tuple_index_stack[idx][pos].id;
                        if self.traits.solved_tuple_indices.contains_key(&ti_id) {
                            continue;
                        }
                        let ti = self.traits.tuple_index_stack[idx][pos].clone();
                        if self.try_solve_single_tuple_index(&ti)? {
                            self.traits.solved_tuple_indices.insert(ti_id, ());
                            any_changed = true;
                        }
                    }
                }
                if !any_changed || !self.has_pending_tuple_indices() {
                    break;
                }
            }
        }
        Ok(())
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

    /// Drains any concrete deferred smartmatches across all active
    /// `smartmatch_stack` frames into their corresponding `wanted_stack` frames
    /// when outside speculative backtracking (`trail_depth == 0`).
    /// Never call destructively when `trail_depth > 0`; callers inside a
    /// speculative trail must use a non-destructive probe instead.
    pub(super) fn drain_all_concrete_smartmatches(&mut self, span: &Span) -> Result<(), Syntax> {
        debug_assert_eq!(self.arena.trail_depth, 0);
        self.drain_active_tuple_indices(span)?;
        let total_pending: usize = self.traits.smartmatch_stack.iter().map(Vec::len).sum();
        if total_pending == 0 {
            return Ok(());
        }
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
            let remaining = self.drain_resolved_smartmatches(items, &mut wanted, true);
            if idx < self.traits.wanted_stack.len() {
                self.traits.wanted_stack[idx] = wanted;
            }
            let still_pending = remaining?;
            self.traits.smartmatch_stack[idx] = still_pending;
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
            for (idx, imp) in self.traits.impl_defs.iter().enumerate() {
                if imp.trait_name == "Accepts" {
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

    pub(super) fn push_wanted_constraint(
        &mut self,
        trait_name: String,
        ty: Ty,
        effect: Option<EffectRow>,
        span: Span,
        method_name: Option<String>,
        method_ty: Option<Ty>,
    ) -> usize {
        self.push_wanted_constraint_full(
            trait_name,
            ty,
            effect,
            span,
            method_name,
            method_ty,
            None,
        )
    }

    pub(super) fn push_wanted_constraint_to(
        &mut self,
        trait_name: String,
        ty: Ty,
        effect: Option<EffectRow>,
        span: Span,
        method_name: Option<String>,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
    ) -> usize {
        self.push_wanted_constraint_full(
            trait_name,
            ty,
            effect,
            span,
            method_name,
            None,
            wanted_out,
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
        wanted_out: Option<&mut Vec<WantedConstraint>>,
    ) -> usize {
        let id = self.alloc_constraint_id();
        let wc = WantedConstraint {
            id,
            trait_name,
            ty,
            effect,
            span,
            method_name,
            method_ty,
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
            if !scheme
                .trait_bounds
                .iter()
                .any(|b| b.trait_name == decl.name && b.ty_vars == param_var_ids)
            {
                scheme.trait_bounds.push(TraitBound {
                    trait_name: decl.name.clone(),
                    ty_vars: param_var_ids,
                    eff_var: eff_var_id,
                });
            }
            let param_syms: Vec<SharedSymbol> = decl.params.iter().map(|(s, _)| *s).collect();
            let eff_sym = decl.effect_param.as_ref().map(|(s, _)| *s);
            let portable_sig = self.qualify_portable_type_expr(
                PortableTypeExpr::from_type_expr(&m.ty.item, &param_syms, eff_sym),
                ("", ""),
                &m.ty.span,
            )?;
            bound_schemes.push((m.sym.item, m.name.clone(), scheme));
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
        self.insert_scoped_trait_def(decl.name.clone(), tdef);
        // Bind the trait name marker as `()` so `mod { trait Describe a = ... }`
        // exports `"Describe"` cleanly for `use m.{ Describe, describe }`.
        self.note_non_module_binding(decl.sym.item);
        self.scopes.env.insert(decl.sym.item, Scheme::mono(Ty::Unit));
        for (m_sym, m_name, scheme) in bound_schemes {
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
        let mut template_constraints: Vec<(String, Vec<usize>, ConstraintEffect)> =
            Vec::with_capacity(decl.constraints.len());
        for c in &decl.constraints {
            let Some((c_param_count, c_has_effect_param, c_trait_canonical_name)) = self
                .traits
                .trait_defs
                .get(&c.trait_name)
                .map(|td| (td.param_count, td.has_effect_param, td.name.clone()))
            else {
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
            template_constraints.push((c_trait_canonical_name, p_idxs, c_eff));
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

        // Static coherence check: reject duplicate or overlapping impls in scope.
        for existing in &self.traits.impl_defs {
            if existing.trait_name == trait_def.name
                && self.impl_targets_overlap(
                    &existing.target_template,
                    existing.param_count,
                    &target_template,
                    param_syms.len(),
                )
            {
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
            };
            self.traits.impl_defs.push(new_impl);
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
            for (c_trait, p_idxs, c_eff) in &template_constraints {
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
                });
            }
            self.traits.active_self_impls.push(ActiveSelfImpl {
                trait_name: trait_def.name.clone(),
                skolem_target: skolem_target.clone(),
                effect: impl_skolem_eff.clone(),
                method_syms: method_syms_map,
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
                            imp.has_escape_sink = true;
                        }
                    }
                }

                // Solve every wanted constraint, deferred smartmatch, and deferred tuple index emitted inside the impl body.
                let (mut wanted, smartmatches, tuple_indices) = self.pop_wanted_frame();
                self.default_fractional_vars_above(outer_level);
                let mut pending_ti = self.drain_resolved_tuple_indices(tuple_indices)?;
                let pending_sm =
                    self.drain_resolved_smartmatches(smartmatches, &mut wanted, false)?;
                pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
                for sm in pending_sm {
                    let has_outer_var = self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before)
                        || self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before);
                    if has_outer_var && !self.traits.smartmatch_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                        self.push_deferred_smartmatch(sm);
                    } else {
                        self.clear_smartmatch_site(sm.span.key());
                        let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                        let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                        self.unify(&w_lt, &w_rt, &sm.span)?;
                    }
                }
                pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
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
                                imp.has_escape_sink = true;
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
                        } else if self.has_potential_impl_for(&wc.trait_name, &target, 0) {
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
                        imp.has_escape_sink = true;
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
                let (solved, used_abstracted) = self.solve_constraint_reducing(
                    &wc.trait_name,
                    &target,
                    wc.effect.as_ref(),
                    wc.method_name.as_deref(),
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

                if !is_top_level
                    && self.ty_has_unbound_var(&target)
                    && !self.traits.wanted_stack.is_empty()
                {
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
                    && self.has_potential_impl_for(&wc.trait_name, &target, 0)
                {
                    return Err(Syntax::error(
                        &format!(
                            "Ambiguous type `{}` for trait `{}` (add a type annotation to select an `impl`)",
                            target, wc.trait_name
                        ),
                        &wc.span,
                    ));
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
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        if depth > MAX_IMPL_SEARCH_DEPTH {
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
            let mut found = None;
            for active in self.traits.active_self_impls.iter().rev() {
                if active.trait_name == trait_name && active.skolem_target == *target {
                    if let Some(&local_sym) = active.method_syms.get(m_name) {
                        found = Some((local_sym, active.effect.clone()));
                        break;
                    }
                }
            }
            if let Some((local_sym, active_eff)) = found {
                if let (Some(a_eff), Some(w_eff)) = (&active_eff, wanted_eff) {
                    self.check_effect_subtype(a_eff, w_eff, span)?;
                }
                return Ok(Some((
                    DictExpr::SelfImplMethod(local_sym),
                    SolveSinkKind::LocalOnly,
                )));
            }
        }

        // 2. Local given dictionaries (constrained `impl` or `Trait a => ...`).
        let mut found_given = None;
        for g_idx in (0..self.traits.given_dicts.len()).rev() {
            if self.traits.given_dicts[g_idx].trait_name != trait_name {
                continue;
            }
            let given_ty = self.traits.given_dicts[g_idx].target_ty.clone();
            if self.resolve_ty_metered(&given_ty, span)? == *target {
                let given = &self.traits.given_dicts[g_idx];
                found_given = Some((g_idx, given.expr.clone(), given.effect.clone()));
                break;
            }
        }
        if let Some((g_idx, expr, given_eff)) = found_given {
            if let (Some(g_eff), Some(w_eff)) = (&given_eff, wanted_eff) {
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
                        && (self
                            .traits
                            .lookup_any(trait_name)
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
                        .find(|(b, _)| b.trait_name == trait_name && b.ty_vars == v_ids)
                        .cloned()
                    {
                        if let (Some(ev), Some(w_eff)) = (bound.eff_var, wanted_eff) {
                            self.check_effect_subtype(&EffectRow::Var(ev), w_eff, span)?;
                        }
                        r.used_abstracted = true;
                        return Ok(Some((DictExpr::LocalParam(p_sym), SolveSinkKind::None)));
                    }
                    if r.allow_abstract {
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
                        r.abstracted.push((
                            TraitBound {
                                trait_name: trait_name.to_string(),
                                ty_vars: v_ids,
                                eff_var,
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

        // 4. In-scope `impl` declarations (search most-recent lexical scope first).
        let impl_count = self.traits.impl_defs.len();
        for idx in (0..impl_count).rev() {
            if self.traits.impl_defs[idx].trait_name != trait_name {
                continue;
            }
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
                let access = self.traits.impl_defs[idx].access.clone();
                let dict_field_name = self.traits.impl_defs[idx].dict_field_name.clone();
                let is_local_origin = self.traits.impl_defs[idx].origin.0
                    == crate::compiler::interface::ModuleId::LOCAL;
                let constraints = self.traits.impl_defs[idx].constraints.clone();
                let eff_tags = self.traits.impl_defs[idx].effect_tags.clone();
                let eff_param_count = self.traits.impl_defs[idx].effect_param_count;
                let eff_tail_var = self.traits.impl_defs[idx].effect_tail_var;
                let mut uses_sink = if self.traits.impl_defs[idx].has_escape_sink {
                    SolveSinkKind::Full
                } else if self.traits.active_impl_indices.contains(&idx) {
                    SolveSinkKind::LocalOnly
                } else {
                    SolveSinkKind::None
                };

                let mut eff_rows = Vec::with_capacity(eff_param_count);
                for slot in matched_effs {
                    eff_rows
                        .push(slot.unwrap_or_else(|| EffectRow::Var(self.fresh_effect_row_var())));
                }

                let saved_abs_state = reduce
                    .as_ref()
                    .map(|r| (r.abstracted.len(), r.used_abstracted));
                let mut sub_dicts = Vec::with_capacity(constraints.len());
                let mut all_ok = true;
                for (sub_trait, p_idxs, sub_eff_spec) in &constraints {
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
                    if let Some((sub_dict, sub_sink)) = self.solve_constraint_inner(
                        sub_trait,
                        &sub_target,
                        sub_eff.as_ref(),
                        None,
                        reduce.as_deref_mut(),
                        span,
                        depth + 1,
                    )? {
                        uses_sink = uses_sink.join(sub_sink);
                        sub_dicts.push(sub_dict);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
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
                        for tag in &eff_tags {
                            self.record_session_effect_tag_lookup(tag);
                        }
                        if is_local_origin {
                            if let Some(captured) =
                                self.scopes.session_impl_deps.get(&dict_field_name)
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
                            eff_tags,
                            eff_tail_var.map(|i| &eff_rows[i]),
                            self,
                        );
                        self.check_effect_subtype(&impl_eff, w_eff, span)?;
                    }
                    let expr = if sub_dicts.is_empty() {
                        DictExpr::ImplRef(access)
                    } else {
                        DictExpr::ImplApp(access, sub_dicts)
                    };
                    return Ok(Some((expr, uses_sink)));
                }
                if let (Some(r), Some((saved_len, saved_used))) =
                    (reduce.as_deref_mut(), saved_abs_state)
                {
                    r.abstracted.truncate(saved_len);
                    r.used_abstracted = saved_used;
                }
            }
        }

        Ok(None)
    }

    #[allow(clippy::too_many_arguments)]
    fn solve_constraint_reducing(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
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
        let res = self.solve_constraint_inner(
            trait_name,
            ty,
            wanted_eff,
            method_name,
            Some(&mut ctx),
            span,
            depth,
        )?;
        Ok((res, ctx.used_abstracted))
    }

    /// Attempts to construct a [`DictExpr`] proving `trait_name` holds for `ty`
    /// using local givens, active self-impls, and in-scope `impl` declarations.
    /// Returns `(dict, sink_kind)` so callers propagate dynamic escape sinks
    /// across concrete, transitive, self-impl, and given selections.
    pub(super) fn solve_constraint(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        span: &Span,
        depth: usize,
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        self.solve_constraint_inner(trait_name, ty, wanted_eff, method_name, None, span, depth)
    }

    /// Attempts to resolve a `lhs ~~ rhs` smartmatch expression via an in-scope
    /// static `Accepts pat val [can e]` trait `impl` or local given dictionary.
    /// Performs unique-candidate improvement when `pat` is concrete and `val` is
    /// still an unbound type variable.
    pub(super) fn try_resolve_smartmatch_accepts_into_wanted(
        &mut self,
        lhs_ty: &Ty,
        rhs_ty: &Ty,
        eff: &EffectRow,
        _lhs_span: &Span,
        span: &Span,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
    ) -> Result<bool, Syntax> {
        let Some((_, accepts_has_eff)) = self.accepts_trait_arity_and_eff() else {
            return Ok(false);
        };

        let mut pat = self.resolve_ty(&self.widen_singleton_or_refinement(rhs_ty));
        let mut val = self.resolve_ty(&self.widen_singleton_or_refinement(lhs_ty));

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
            let wanted_eff = accepts_has_eff.then(|| eff.clone());
            let cid = self.push_wanted_constraint_to(
                "Accepts".to_string(),
                Ty::Tuple(vec![pat, val]),
                wanted_eff,
                span.clone(),
                Some("accepts".to_string()),
                wanted_out,
            );
            self.record_smartmatch_site(span.key(), DictExpr::Deferred(cid));
            return Ok(true);
        }

        // 2. If `(pat, val)` contains any unbound `Ty::Var` and at least one
        //    side has a concrete outer constructor (e.g. `Spec (Option Int)` vs
        //    `Option ?a`, `Regex` vs `?x`, or `Spec (Option ?a)` vs `Option Int`),
        //    check for a strictly unique matching `impl Accepts` and unify its
        //    instantiated template with `(pat, val)`.
        let target_pre = Ty::Tuple(vec![pat.clone(), val.clone()]);
        if !matches!(pat, Ty::Var(_))
            && self.try_improve_unique_multi_param_impl("Accepts", &target_pre, span)?
        {
            pat = self.resolve_ty(&self.widen_singleton_or_refinement(rhs_ty));
            val = self.resolve_ty(&self.widen_singleton_or_refinement(lhs_ty));
        }

        // 3. Check whether any in-scope `impl Accepts` matches `(pat, val)`.
        let target_tuple = Ty::Tuple(vec![pat.clone(), val.clone()]);
        let mut matched_canon_deps = Vec::new();
        let capture_deps = !self.scopes.session_dep_capture_stack.is_empty();
        let matches_any_impl = self.traits.impl_defs.iter().any(|imp| {
            if imp.trait_name != "Accepts" {
                return false;
            }
            matched_canon_deps.clear();
            self.match_impl_target_inner(
                &imp.target_template,
                imp.param_count,
                imp.effect_param_count,
                &target_tuple,
                capture_deps.then_some(&mut matched_canon_deps),
            )
            .is_some()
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

        let wanted_eff = accepts_has_eff.then(|| eff.clone());
        let cid = self.push_wanted_constraint_to(
            "Accepts".to_string(),
            target_tuple,
            wanted_eff,
            span.clone(),
            Some("accepts".to_string()),
            wanted_out,
        );
        self.record_smartmatch_site(span.key(), DictExpr::Deferred(cid));
        Ok(true)
    }

    /// Resolves a `lhs ~~ rhs` smartmatch whose `rhs` is concrete (not a bare
    /// `Ty::Var`). Returns `Ok(true)` when resolved, or `Ok(false)` when `rhs`
    /// is a compound type containing an unbound variable with ambiguous potential
    /// `Accepts` impls and `allow_defer_compound` is `true`.
    pub(super) fn resolve_concrete_smartmatch_into_wanted(
        &mut self,
        sm: &DeferredSmartMatch,
        wanted_out: Option<&mut Vec<WantedConstraint>>,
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
                    &sm.lhs_ty,
                    &sm.rhs_ty,
                    &sm.eff,
                    &sm.lhs_span,
                    &sm.span,
                    wanted_out,
                )? {
                    return Ok(true);
                }
                if allow_defer_compound
                    && (self.ty_has_unbound_var(&other) || self.ty_has_unbound_var(&sm.lhs_ty))
                {
                    let pat = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.rhs_ty));
                    let val = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.lhs_ty));
                    if self.has_potential_impl_for("Accepts", &Ty::Tuple(vec![pat, val]), 0) {
                        return Ok(false);
                    }
                }
                self.clear_smartmatch_site(sm.span.key());
                let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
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
        let impl_count = self.traits.impl_defs.len();
        for idx in 0..impl_count {
            if self.traits.impl_defs[idx].trait_name != "Accepts" {
                continue;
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
        mut pending: Vec<DeferredSmartMatch>,
        wanted: &mut Vec<WantedConstraint>,
        allow_defer_compound: bool,
    ) -> Result<Vec<DeferredSmartMatch>, Syntax> {
        if pending.is_empty() {
            return Ok(pending);
        }
        let has_accepts_given = self
            .traits
            .given_dicts
            .iter()
            .any(|g| g.trait_name == "Accepts");
        for _ in 0..8 {
            self.improve_wanted_slice(wanted)?;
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
                let is_var_rhs = matches!(self.prune_ty_ref(&sm.rhs_ty), Ty::Var(_));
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
                            Some(wanted),
                        );
                        self.record_smartmatch_site(sm.span.key(), DictExpr::Deferred(cid));
                        any_changed = true;
                    } else {
                        next_pending.push(sm);
                    }
                }
            }
            pending = next_pending;
            if !any_changed || pending.is_empty() {
                break;
            }
        }
        Ok(pending)
    }

    /// Finalizes all deferred `~~` smartmatches and tuple-index projections at
    /// program top-level: resolves concrete tuple indices and RHSs, defaults
    /// unconstrained `Fractional` variables to `Rat`, re-runs resolution, falls
    /// back to value-equality unification for any still-unconstrained `~~` RHS,
    /// and rejects any remaining unresolved tuple-index constraint.
    pub(super) fn finalize_top_level_deferred(
        &mut self,
        smartmatches: Vec<DeferredSmartMatch>,
        tuple_indices: Vec<DeferredTupleIndex>,
        wanted: &mut Vec<WantedConstraint>,
    ) -> Result<(), Syntax> {
        let mut pending_ti = self.drain_resolved_tuple_indices(tuple_indices)?;
        let pending_sm = self.drain_resolved_smartmatches(smartmatches, wanted, false)?;
        pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
        self.default_fractional_vars_above(0);
        let remaining_sm = self.drain_resolved_smartmatches(pending_sm, wanted, false)?;
        for sm in remaining_sm {
            self.clear_smartmatch_site(sm.span.key());
            let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
            let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
            self.unify(&w_lt, &w_rt, &sm.span)?;
        }
        self.improve_wanted_slice(wanted)?;
        pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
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
    /// `Ty`, any explicit [`TraitBound`]s in order, and any `TyVarId`s explicitly
    /// named on the LHS of `r has { ... }` constraints.
    ///
    /// Iteratively peels nested `TypeExpr::Constrained` layers in O(1) native
    /// stack frames while enforcing the cumulative `MAX_CONSTRAINTS_PER_DECL`
    /// cap across all layers.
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
                let Some((t_param_count, t_has_effect_param, t_canonical_name, t_unpersisted)) =
                    self.traits.trait_defs.get(&c.trait_name).map(|td| {
                        (
                            td.param_count,
                            td.has_effect_param,
                            td.name.clone(),
                            td.is_unpersisted_session_trait(),
                        )
                    })
                else {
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
                bounds.push(TraitBound {
                    trait_name: t_canonical_name,
                    ty_vars: v_ids,
                    eff_var,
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
        | TypeExpr::Wildcard => {}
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
        | TypeExpr::Var(_) => {}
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
    pub(super) fn has_potential_impl_for(&self, trait_name: &str, target: &Ty, depth: usize) -> bool {
        let resolved = self.resolve_ty(target);
        self.has_potential_impl_resolved(trait_name, &resolved, depth)
    }

    /// Operates strictly on an already-resolved type tree where every remaining
    /// `Ty::Var(_)` is an unbound wildcard and is NEVER looked up in `arena.ty_vars`.
    fn has_potential_impl_resolved(&self, trait_name: &str, resolved: &Ty, depth: usize) -> bool {
        if depth > MAX_IMPL_SEARCH_DEPTH {
            return true;
        }
        if matches!(resolved, Ty::Var(_)) {
            return self
                .traits
                .given_dicts
                .iter()
                .any(|g| g.trait_name == trait_name)
                || self
                    .traits
                    .impl_defs
                    .iter()
                    .any(|imp| imp.trait_name == trait_name);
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
            if given.trait_name == trait_name {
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

        for imp in &self.traits.impl_defs {
            if imp.trait_name != trait_name {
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
                let sub_ok = imp.constraints.iter().all(|(sub_trait, p_idxs, _)| {
                    // Safe: `has_potential_impl_resolved` never looks up `Ty::Var` in
                    // `self.arena.ty_vars`, treating every `Ty::Var` purely as a wildcard.
                    let wildcard = Ty::Var(TyVarId(usize::MAX));
                    let sub_target = if p_idxs.len() == 1 {
                        bindings[p_idxs[0]].clone().unwrap_or(wildcard)
                    } else {
                        Ty::Tuple(
                            p_idxs
                                .iter()
                                .map(|&i| bindings[i].clone().unwrap_or_else(|| wildcard.clone()))
                                .collect(),
                        )
                    };
                    self.has_potential_impl_resolved(sub_trait, &sub_target, depth + 1)
                });
                if sub_ok {
                    return true;
                }
            }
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
        self.try_improve_unique_multi_param_impl_resolved(trait_name, &resolved, span)
    }

    fn try_improve_unique_multi_param_impl_resolved(
        &mut self,
        trait_name: &str,
        resolved: &Ty,
        span: &Span,
    ) -> Result<bool, Syntax> {
        let Ty::Tuple(ref elems) = resolved else {
            return Ok(false);
        };
        if elems.len() < 2
            || !self.ty_has_unbound_var(resolved)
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
            if self.traits.given_dicts[idx].trait_name != trait_name {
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
        let impl_count = self.traits.impl_defs.len();
        for idx in 0..impl_count {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while improving trait constraints",
                    span,
                ));
            }
            if self.traits.impl_defs[idx].trait_name != trait_name {
                continue;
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
        if wanted.is_empty() {
            return Ok(());
        }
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
                    &wc.span,
                )? {
                    any_changed = true;
                }
            }
            if !any_changed {
                break;
            }
        }
        Ok(())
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
        if !self
            .traits
            .impl_defs
            .iter()
            .any(|imp| imp.trait_name == wc.trait_name)
        {
            return true;
        }
        let mut resolve_budget = TRAIT_REP_WALK_BUDGET;
        let target = self.resolve_ty_bounded(&wc.ty, &mut resolve_budget);
        if resolve_budget == 0 {
            return true;
        }
        let mut steps = 0usize;
        let mut rep_ctx = RepWalkCtx::with_budget(TRAIT_REP_WALK_BUDGET);
        let mut visited_false: HashSet<(String, String)> = HashSet::new();
        self.wanted_may_hit_escape_sink_impl_resolved(
            &wc.trait_name,
            &target,
            0,
            &mut steps,
            &mut rep_ctx,
            &mut visited_false,
        )
    }

    fn wanted_may_hit_escape_sink_impl_resolved(
        &self,
        trait_name: &str,
        resolved: &Ty,
        depth: usize,
        steps: &mut usize,
        rep_ctx: &mut RepWalkCtx,
        visited_false: &mut HashSet<(String, String)>,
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
            if visited_false.contains(&(trait_name.to_string(), key_buf.clone())) {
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
            if active.trait_name == trait_name {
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
            if given.trait_name == trait_name {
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
        for (idx, imp) in self.traits.impl_defs.iter().enumerate() {
            *steps = steps.saturating_add(1);
            if *steps > MAX_SINK_SEARCH_STEPS || rep_ctx.budget == 0 {
                return true;
            }
            if imp.trait_name != trait_name {
                continue;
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
                let sub_hits_sink = imp.constraints.iter().any(|(sub_trait, p_idxs, _)| {
                    let wildcard = Ty::Var(TyVarId(usize::MAX));
                    let sub_target = if p_idxs.len() == 1 {
                        bindings[p_idxs[0]].clone().unwrap_or(wildcard)
                    } else {
                        Ty::Tuple(
                            p_idxs
                                .iter()
                                .map(|&i| bindings[i].clone().unwrap_or_else(|| wildcard.clone()))
                                .collect(),
                        )
                    };
                    self.wanted_may_hit_escape_sink_impl_resolved(
                        sub_trait,
                        &sub_target,
                        depth + 1,
                        steps,
                        rep_ctx,
                        visited_false,
                    )
                });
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

        // Only return `false` when a finalized non-sink `impl` (and all its
        // sub-constraints) conclusively matches `resolved`; otherwise a future
        // `impl` declared outside this scope could be a sink.
        if !matched_conclusive_impl {
            return true;
        }
        if let Some(k) = memo_key {
            visited_false.insert((trait_name.to_string(), k));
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
}
