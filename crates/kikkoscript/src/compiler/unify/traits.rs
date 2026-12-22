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

/// Escape-sink propagation level returned by [`Unifier::solve_constraint`] and
/// [`Unifier::solve_constraint_reducing`] (`R21-B-C3`).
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
    fn triggers_local_note(self) -> bool {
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
    pub contract_ascribe_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    /// Maps `pat.span.key()` of a `Base::Assign` node to RHS boundary checks.
    pub contract_assign_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    /// Maps `span.key()` of a `Base::Call(Label, arg)` ADT constructor site to arg boundary checks.
    pub contract_ctor_arg_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    /// Maps `span.key()` of a first-class `Base::Label` ADT constructor value to arg boundary checks.
    pub contract_ctor_fn_sites: HashMap<crate::common::SpanKey, (String, Vec<(String, DictAccess)>)>,
    /// Maps `span.key()` of an `SST::ScopedLambda` node to return-value boundary checks.
    pub contract_return_sites: HashMap<crate::common::SpanKey, Vec<(String, DictAccess)>>,
    /// Maps a bound parameter or pattern `UniqueSymbol` to its entry boundary checks.
    pub contract_param_checks: HashMap<UniqueSymbol, Vec<(String, DictAccess)>>,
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
    /// Monotonic declaration identity (`0` when deserialized without a local ID)
    /// used to skip redundant clones on duplicate `use` imports (`R19-A-C3`).
    pub origin_id: u64,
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
    /// `k.restart`, `k.try-restart`, or a sink helper/trait) (`R20-B-C1`).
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
    /// covers extra method-level type/effect parameters (`R20-B-C1`).
    pub method_ty: Option<Ty>,
}

/// Deferred `lhs ~~ rhs` smartmatch constraint recorded when `rhs` is an
/// unresolved type variable (or compound type with ambiguous potential
/// `Accepts` impls), solved once enclosing unification or generalization
/// resolves `rhs`.
#[derive(Debug, Clone)]
pub(super) struct DeferredSmartMatch {
    pub lhs_ty: Ty,
    pub rhs_ty: Ty,
    pub eff: EffectRow,
    pub lhs_span: Span,
    pub rhs_span: Span,
    pub span: Span,
}

/// Trait, impl, type, and boundary-contract exports collected when inferring a `mod do ... end` or file module.
#[derive(Debug, Clone, Default)]
pub(super) struct ModuleTraitExports {
    pub traits: HashMap<String, TraitDef>,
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
    }

    pub(super) fn pop_wanted_frame(&mut self) -> (Vec<WantedConstraint>, Vec<DeferredSmartMatch>) {
        let wanted = self.traits.wanted_stack.pop().unwrap_or_default();
        let smartmatches = self.traits.smartmatch_stack.pop().unwrap_or_default();
        (wanted, smartmatches)
    }

    pub(super) fn push_deferred_smartmatch(&mut self, sm: DeferredSmartMatch) {
        if let Some(frame) = self.traits.smartmatch_stack.last_mut() {
            frame.push(sm);
        } else {
            self.traits.smartmatch_stack.push(vec![sm]);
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

    /// Computes the string-weighted clone/scan cost of a [`DeferredSmartMatch`]
    /// capped at `cap`, charging `lhs_ty`, `rhs_ty`, and `eff` tag names.
    pub(super) fn smartmatch_clone_cost_capped(sm: &DeferredSmartMatch, cap: usize) -> usize {
        if cap == 0 {
            return 0;
        }
        let mut cost = 1usize;
        if cost >= cap {
            return cap;
        }
        cost = cost.saturating_add(Self::ty_instantiate_cost_capped(
            &sm.lhs_ty,
            cap.saturating_sub(cost),
        ));
        if cost >= cap {
            return cap;
        }
        cost = cost.saturating_add(Self::ty_instantiate_cost_capped(
            &sm.rhs_ty,
            cap.saturating_sub(cost),
        ));
        if cost >= cap {
            return cap;
        }
        let mut er = &sm.eff;
        while let EffectRow::Extend { tag, tail } = er {
            cost = cost.saturating_add(Self::ty_str_cost(&tag.name));
            if cost >= cap {
                return cap;
            }
            er = tail;
        }
        cost.min(cap)
    }

    /// Charges the cumulative string-weighted cost of all pending
    /// `DeferredSmartMatch` entries across `smartmatch_stack` against
    /// `self.limits.unify_steps`, failing closed at `MAX_UNIFY_STEPS` before
    /// cloning or scanning.
    pub(super) fn charge_pending_smartmatches_cost(&mut self, span: &Span) -> Result<(), Syntax> {
        for frame in &self.traits.smartmatch_stack {
            for sm in frame {
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cost = Self::smartmatch_clone_cost_capped(sm, rem.saturating_add(1));
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(cost);
                if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit while resolving smartmatches",
                        span,
                    ));
                }
            }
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

    /// Returns `Some((2, has_effect_param))` when the 2-parameter `Accepts`
    /// smartmatch trait (or at least one `impl Accepts` / given `Accepts` dict)
    /// is in lexical scope.
    pub(super) fn accepts_trait_arity_and_eff(&self) -> Option<(usize, bool)> {
        if let Some(td) = self.traits.trait_defs.get("Accepts") {
            (td.param_count == 2).then_some((2, td.has_effect_param))
        } else if self
            .traits
            .impl_defs
            .iter()
            .any(|i| i.trait_name == "Accepts")
            || self
                .traits
                .given_dicts
                .iter()
                .any(|g| g.trait_name == "Accepts")
        {
            Some((2, true))
        } else {
            None
        }
    }

    pub(super) fn is_ty_var_above_level(&self, id: TyVarId, outer_level: usize) -> bool {
        matches!(
            self.arena.ty_vars.get(id.0),
            Some(super::TyVarState::Unbound { level, .. }) if *level > outer_level
        )
    }

    pub(super) fn ty_has_var_below_idx(&self, ty: &Ty, idx: usize) -> bool {
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_has_var_below_idx_inner(ty, idx, &mut visited, &mut visited_row, 0)
    }

    fn ty_has_var_below_idx_inner(
        &self,
        ty: &Ty,
        idx: usize,
        visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH {
            return true;
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target)) => {
                            return self.ty_has_var_below_idx_inner(
                                target,
                                idx,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        _ => return cur_id.0 < idx,
                    }
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs
                .iter()
                .any(|x| self.ty_has_var_below_idx_inner(x, idx, visited, visited_row, depth + 1)),
            Ty::Neg(inner) => {
                self.ty_has_var_below_idx_inner(inner, idx, visited, visited_row, depth + 1)
            }
            Ty::List(e) | Ty::Set(e) => {
                self.ty_has_var_below_idx_inner(e, idx, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_has_var_below_idx_inner(k, idx, visited, visited_row, depth + 1)
                    || self.ty_has_var_below_idx_inner(v, idx, visited, visited_row, depth + 1)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_var_below_idx_inner(arg, idx, visited, visited_row, depth + 1)
                    || self.ty_has_var_below_idx_inner(ret, idx, visited, visited_row, depth + 1)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_has_var_below_idx_inner(
                                v,
                                idx,
                                visited,
                                visited_row,
                                depth + 1,
                            ) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(super::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_has_var_below_idx_inner(
                                        hom,
                                        idx,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    );
                                }
                                _ => return false,
                            }
                        }
                    }
                }
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_has_var_below_idx_inner(a, idx, visited, visited_row, depth + 1)),
            _ => false,
        }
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
    pub(super) fn infer_trait(&mut self, decl: &TraitDecl<UniqueSymbol>) -> Result<(), Syntax> {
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
            // parameter into that dynamic escape channel (`R20-B-C1`).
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
        let origin_id = self.traits.next_trait_origin_id;
        self.traits.next_trait_origin_id = self.traits.next_trait_origin_id.saturating_add(1);
        self.insert_scoped_trait_def(
            decl.name.clone(),
            TraitDef {
                name: decl.name.clone(),
                param_count: decl.params.len(),
                has_effect_param: decl.effect_param.is_some(),
                methods: method_defs,
                origin_id,
            },
        );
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
    ) -> Result<(), Syntax> {
        // Validate method names match the trait definition 1-to-1 while
        // borrowing `self.traits.trait_defs`, and debit the clone cost before
        // copying `TraitDef` (`R18-A-H2`).
        let trait_clone_cost = {
            let td = self.traits.trait_defs.get(&decl.trait_name).ok_or_else(|| {
                Syntax::error(
                    &format!(
                        "Unknown trait `{}` in `impl` (declare `trait {} a = do ... end` or import it with `use` first)",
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
                    "Unknown trait `{}` in `impl` (declare `trait {} a = do ... end` or import it with `use` first)",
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

        // Reject bare type-variable target (`impl Describe a`) which would overlap everything.
        if trait_def.param_count > 1 {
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
                            "Trait `{}` takes {} type parameters; write `impl {} for (T1, T2, ...)`",
                            decl.trait_name,
                            trait_def.param_count,
                            decl.trait_name
                        ),
                        &decl.target.span,
                    ));
                }
            }
        } else {
            if matches!(decl.target.item, TypeExpr::Var(_) | TypeExpr::Wildcard) {
                return Err(Syntax::error(
                    &format!(
                        "Blanket `impl {}` over an unconstrained type variable is not permitted; implement for a concrete or parametric type (e.g. `Int`, `[a]`, `Tree a`)",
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
                        "Trait `{}` is not effect-parameterized; remove `can ...` from `impl` or declare `trait {} a can e`",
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
                                "Constraint `{}` must specify a pure, concrete, or named effect variable (e.g. `{} a can e`)",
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
                        self.format_template_ty(&target_template)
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
                    // declaration + effect scope (`R18-C3`) so nested `impl`,
                    // `trait`, `type`, and `effect` declarations inside a
                    // method body can never leak across methods or out of the
                    // enclosing `impl` declaration.
                    let mut method_has_sink = false;
                    self.with_decl_scope_and_effects_unit(&Ty::Unit, eff, &m_expr.span, |u| {
                        let pre_payloads_len = u.effects.escape_payloads.len();
                        let res = if u.ty_needs_bidirectional(&expected_ty) {
                            u.check_expr(m_expr, &expected_ty, eff)
                        } else {
                            let impl_ty = u.infer(m_expr, eff)?;
                            if u.ty_needs_bidirectional(&impl_ty) {
                                u.check_subtype(&impl_ty, &expected_ty, &m_expr.span)
                            } else {
                                u.unify(&impl_ty, &expected_ty, &m_expr.span)
                            }
                        };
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

                // Solve every wanted constraint and deferred smartmatch emitted inside the impl body.
                let (mut wanted, smartmatches) = self.pop_wanted_frame();
                self.default_fractional_vars_above(outer_level);
                let pending_sm =
                    self.drain_resolved_smartmatches(smartmatches, &mut wanted, false)?;
                for sm in pending_sm {
                    let has_outer_var = self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before)
                        || self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before);
                    if has_outer_var && !self.traits.smartmatch_stack.is_empty() {
                        self.push_deferred_smartmatch(sm);
                    } else {
                        self.clear_smartmatch_site(sm.span.key());
                        let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                        let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                        self.unify(&w_lt, &w_rt, &sm.span)?;
                    }
                }
                for wc in wanted {
                    let target = self.resolve_ty(&wc.ty);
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
                self.traits.impl_defs.truncate(pre_impl_len);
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

    /// Solves or generalizes the wanted constraints popped for a `let`-binding
    /// (or final top-level check when `binding_sym` is `None`).
    pub(super) fn resolve_wanted_for_scope(
        &mut self,
        wanted: Vec<WantedConstraint>,
        binding_sym: Option<UniqueSymbol>,
        gen_ty_vars: &[(TyVarId, VarKind)],
        gen_row_vars: &[RowVarId],
        explicit_bounds: Option<&[(TraitBound, UniqueSymbol)]>,
        is_top_level: bool,
    ) -> Result<Vec<TraitBound>, Syntax> {
        let gen_set: HashSet<TyVarId> = gen_ty_vars.iter().map(|(id, _)| *id).collect();
        let gen_row_set: HashSet<RowVarId> = gen_row_vars.iter().copied().collect();
        let mut abstracted: Vec<(TraitBound, UniqueSymbol)> = Vec::new();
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
                                &wanted
                                    .first()
                                    .map(|w| w.span.clone())
                                    .unwrap_or_else(|| Span::point(&crate::common::Source::source(""), 0)),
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
                                &wanted
                                    .first()
                                    .map(|w| w.span.clone())
                                    .unwrap_or_else(|| Span::point(&crate::common::Source::source(""), 0)),
                            ));
                        }
                    }
                } else {
                    None
                };
                abstracted.push((
                    TraitBound {
                        trait_name: bound.trait_name.clone(),
                        ty_vars: resolved_ids,
                        eff_var: resolved_eff,
                    },
                    *psym,
                ));
            }
        }

        let allow_abstract = !is_top_level && explicit_bounds.is_none();

        self.improve_wanted_slice(&wanted)?;

        let first_wanted_span = wanted.first().map(|w| w.span.clone());
        for wc in wanted {
            let target = self.resolve_ty(&wc.ty);
            if let Some((dict, uses_sink)) = self.solve_constraint_reducing(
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
            )? {
                if uses_sink.triggers_local_note() {
                    self.note_wanted_escape_sink(&wc, &target)?;
                }
                self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
                continue;
            }

            let mentions_gen =
                !gen_set.is_empty() && self.ty_mentions_any_var_in_set(&target, &gen_set);
            if !is_top_level && explicit_bounds.is_some() && mentions_gen {
                return Err(Syntax::error(
                    &format!(
                        "Missing trait constraint `{}` in explicit type annotation",
                        wc.trait_name
                    ),
                    &wc.span,
                )
                .with_hint(format!(
                    "add `{} ... =>` before the type signature, or omit the annotation to infer constraints",
                    wc.trait_name
                )));
            }

            if !is_top_level && !mentions_gen && self.ty_has_unbound_var(&target) {
                // Deferring `wc` upward leaves it out of this binding's
                // `trait_bounds` while `wc.method_ty` may still mention
                // type/row variables being generalized into the binding's
                // scheme (e.g. `g = x -> boom tag x` inside a constrained fn);
                // mark escape-sink vars now so every future instantiation of
                // the binding stays tracked (`R21-B-C3`).
                if self.wanted_may_hit_escape_sink_impl(&wc) {
                    self.note_wanted_escape_sink(&wc, &target)?;
                }
                if let Some(parent) = self.traits.wanted_stack.last_mut() {
                    parent.push(wc);
                    continue;
                }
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
                    wc.trait_name, target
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

        if abstracted.len() > super::MAX_CONSTRAINTS_PER_DECL {
            let err_span = first_wanted_span
                .unwrap_or_else(|| Span::point(&crate::common::Source::source(""), 0));
            return Err(Syntax::error(
                &format!(
                    "Too many trait constraints in type signature ({}, maximum is {})",
                    abstracted.len(),
                    super::MAX_CONSTRAINTS_PER_DECL
                ),
                &err_span,
            ));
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
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        if depth > MAX_IMPL_SEARCH_DEPTH {
            return Ok(None);
        }
        let target = self.resolve_ty(ty);

        // 1. Direct zero-allocation self-impl shortcut.
        if let Some(m_name) = method_name {
            let mut found = None;
            for active in self.traits.active_self_impls.iter().rev() {
                if active.trait_name == trait_name && active.skolem_target == target {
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

        // 2. Local given dictionaries.
        let mut found_given = None;
        for (g_idx, given) in self.traits.given_dicts.iter().enumerate().rev() {
            if given.trait_name == trait_name && self.resolve_ty(&given.target_ty) == target {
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

        // 3. Bare generalized type variable(s): reuse or abstract into a dictionary param.
        let abstractable_vars: Option<Vec<TyVarId>> = match &target {
            Ty::Var(v_id) if gen_set.contains(v_id) => Some(vec![*v_id]),
            Ty::Tuple(elems)
                if elems.len() > 1
                    && (self
                        .traits
                        .trait_defs
                        .get(trait_name)
                        .is_some_and(|td| td.param_count == elems.len())
                        || (trait_name == "Accepts"
                            && self
                                .accepts_trait_arity_and_eff()
                                .is_some_and(|(arity, _)| arity == elems.len())))
                    && elems
                        .iter()
                        .all(|e| matches!(e, Ty::Var(v_id) if gen_set.contains(v_id))) =>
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
            if allow_existing_abstract {
                if let Some((bound, p_sym)) = abstracted
                    .iter()
                    .find(|(b, _)| b.trait_name == trait_name && b.ty_vars == v_ids)
                    .cloned()
                {
                    if let (Some(ev), Some(w_eff)) = (bound.eff_var, wanted_eff) {
                        self.check_effect_subtype(&EffectRow::Var(ev), w_eff, span)?;
                    }
                    return Ok(Some((DictExpr::LocalParam(p_sym), SolveSinkKind::None)));
                }
                if allow_abstract {
                    if abstracted.len() >= super::MAX_CONSTRAINTS_PER_DECL {
                        return Err(Syntax::error(
                            &format!(
                                "Too many inferred trait constraints on a single binding (maximum is {})",
                                super::MAX_CONSTRAINTS_PER_DECL
                            ),
                            span,
                        ));
                    }
                    let eff_var = if let Some(w_eff) = wanted_eff {
                        let (_, tail) = self.flatten_effect_row(w_eff);
                        tail.filter(|rv| gen_row_set.contains(rv))
                    } else {
                        None
                    };
                    let p_sym = UniqueSymbol(self.traits.next_synthetic_sym);
                    self.traits.next_synthetic_sym += 1;
                    abstracted.push((
                        TraitBound {
                            trait_name: trait_name.to_string(),
                            ty_vars: v_ids,
                            eff_var,
                        },
                        p_sym,
                    ));
                    return Ok(Some((DictExpr::LocalParam(p_sym), SolveSinkKind::None)));
                }
            }
            return Ok(None);
        }

        // 4. In-scope `impl` declarations (with recursive context reduction).
        let impl_count = self.traits.impl_defs.len();
        for idx in (0..impl_count).rev() {
            if self.traits.impl_defs[idx].trait_name != trait_name {
                continue;
            }
            let matched = self.match_impl_target(
                &self.traits.impl_defs[idx].target_template,
                self.traits.impl_defs[idx].param_count,
                self.traits.impl_defs[idx].effect_param_count,
                &target,
            );
            if let Some((bindings, matched_effs)) = matched {
                let access = self.traits.impl_defs[idx].access.clone();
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
                    eff_rows.push(slot.unwrap_or_else(|| EffectRow::Var(self.fresh_effect_row_var())));
                }

                let saved_abs_len = abstracted.len();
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
                    if let Some((sub_dict, sub_sink)) = self.solve_constraint_reducing(
                        sub_trait,
                        &sub_target,
                        sub_eff.as_ref(),
                        None,
                        gen_set,
                        gen_row_set,
                        allow_abstract,
                        allow_existing_abstract,
                        abstracted,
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
                abstracted.truncate(saved_abs_len);
            }
        }

        Ok(None)
    }

    /// Attempts to construct a [`DictExpr`] proving `trait_name` holds for `ty`
    /// using local givens, active self-impls, and in-scope `impl` declarations.
    /// Returns `(dict, sink_kind)` so callers propagate dynamic escape sinks
    /// across concrete, transitive, self-impl, and given selections (`R20-B-C1`, `R21-B-C3`).
    pub(super) fn solve_constraint(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        span: &Span,
        depth: usize,
    ) -> Result<Option<(DictExpr, SolveSinkKind)>, Syntax> {
        if depth > MAX_IMPL_SEARCH_DEPTH {
            return Ok(None);
        }
        let target = self.resolve_ty(ty);

        // 1. Direct zero-allocation self-impl shortcut (recursive / mutual methods).
        if let Some(m_name) = method_name {
            let mut found = None;
            for active in self.traits.active_self_impls.iter().rev() {
                if active.trait_name == trait_name && active.skolem_target == target {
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
        for (g_idx, given) in self.traits.given_dicts.iter().enumerate().rev() {
            if given.trait_name == trait_name && self.resolve_ty(&given.target_ty) == target {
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

        // Never eagerly pick an `impl` for an unconstrained bare type variable.
        if matches!(target, Ty::Var(_)) {
            return Ok(None);
        }

        // 3. In-scope `impl` declarations (search most-recent lexical scope first).
        let impl_count = self.traits.impl_defs.len();
        for idx in (0..impl_count).rev() {
            if self.traits.impl_defs[idx].trait_name != trait_name {
                continue;
            }
            if let Some((bindings, matched_effs)) = self.match_impl_target(
                &self.traits.impl_defs[idx].target_template,
                self.traits.impl_defs[idx].param_count,
                self.traits.impl_defs[idx].effect_param_count,
                &target,
            ) {
                let access = self.traits.impl_defs[idx].access.clone();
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
                    eff_rows.push(slot.unwrap_or_else(|| EffectRow::Var(self.fresh_effect_row_var())));
                }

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
                    if let Some((sub_dict, sub_sink)) = self.solve_constraint(
                        sub_trait,
                        &sub_target,
                        sub_eff.as_ref(),
                        None,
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
            }
        }

        Ok(None)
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
        let matches_any_impl = self.traits.impl_defs.iter().any(|imp| {
            imp.trait_name == "Accepts"
                && self
                    .match_impl_target(
                        &imp.target_template,
                        imp.param_count,
                        imp.effect_param_count,
                        &target_tuple,
                    )
                    .is_some()
        });
        if !matches_any_impl {
            return Ok(false);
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
                            "pass a value of type {} on the left of `~~`, or define `impl Accepts for ({}, {})`",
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

    /// Finalizes all deferred `~~` smartmatches at program top-level: resolves
    /// concrete RHSs, defaults unconstrained `Fractional` variables to `Rat`,
    /// re-runs concrete resolution, and falls back to value-equality unification
    /// for any still-unconstrained `Ty::Var` RHS.
    pub(super) fn finalize_top_level_smartmatches(
        &mut self,
        smartmatches: Vec<DeferredSmartMatch>,
        wanted: &mut Vec<WantedConstraint>,
    ) -> Result<(), Syntax> {
        let pending = self.drain_resolved_smartmatches(smartmatches, wanted, false)?;
        self.default_fractional_vars_above(0);
        let remaining = self.drain_resolved_smartmatches(pending, wanted, false)?;
        for sm in remaining {
            self.clear_smartmatch_site(sm.span.key());
            let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
            let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
            self.unify(&w_lt, &w_rt, &sm.span)?;
        }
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
                let inst_eff = self.instantiated_bound_effect(bound, &row_subst);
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
                    let inst_eff = self.instantiated_bound_effect(bound, &row_subst);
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
        &self,
        bound: &TraitBound,
        row_subst: &HashMap<RowVarId, RowVarId>,
    ) -> Option<EffectRow> {
        if let Some(ev) = bound.eff_var {
            let mapped = row_subst.get(&ev).copied().unwrap_or(ev);
            Some(EffectRow::Var(mapped))
        } else if self
            .traits
            .trait_defs
            .get(&bound.trait_name)
            .is_some_and(|td| td.has_effect_param)
            || (bound.trait_name == "Accepts"
                && self
                    .accepts_trait_arity_and_eff()
                    .is_some_and(|(_, has_eff)| has_eff))
        {
            Some(EffectRow::Empty)
        } else {
            None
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
    /// cap across all layers (`R19-A-C2`).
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
                let Some((t_param_count, t_has_effect_param, t_canonical_name)) = self
                    .traits
                    .trait_defs
                    .get(&c.trait_name)
                    .map(|td| (td.param_count, td.has_effect_param, td.name.clone()))
                else {
                    return Err(Syntax::error(
                        &format!("Unknown trait `{}` in type constraint", c.trait_name),
                        &c.span,
                    ));
                };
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
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_mentions_var_inner(ty, target, &mut visited, &mut visited_row, 0)
    }

    fn ty_mentions_var_inner(
        &self,
        ty: &Ty,
        target: TyVarId,
        visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH {
            return true;
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target_ty)) => {
                            return self.ty_mentions_var_inner(
                                target_ty,
                                target,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        Some(super::TyVarState::Unbound { record, .. }) => {
                            if cur_id == target {
                                return true;
                            }
                            if let Some(rc) = record {
                                if rc.fields.values().any(|v| {
                                    self.ty_mentions_var_inner(
                                        v,
                                        target,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    )
                                }) {
                                    return true;
                                }
                                if let Some(ref hom) = rc.homogeneous {
                                    if self.ty_mentions_var_inner(
                                        hom,
                                        target,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                            return false;
                        }
                        None => return cur_id == target,
                    }
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs
                .iter()
                .any(|x| self.ty_mentions_var_inner(x, target, visited, visited_row, depth + 1)),
            Ty::Neg(inner) => {
                self.ty_mentions_var_inner(inner, target, visited, visited_row, depth + 1)
            }
            Ty::List(e) | Ty::Set(e) => {
                self.ty_mentions_var_inner(e, target, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_mentions_var_inner(k, target, visited, visited_row, depth + 1)
                    || self.ty_mentions_var_inner(v, target, visited, visited_row, depth + 1)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_mentions_var_inner(arg, target, visited, visited_row, depth + 1)
                    || self.ty_mentions_var_inner(ret, target, visited, visited_row, depth + 1)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_mentions_var_inner(
                                v,
                                target,
                                visited,
                                visited_row,
                                depth + 1,
                            ) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(super::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_mentions_var_inner(
                                        hom,
                                        target,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    );
                                }
                                _ => return false,
                            }
                        }
                    }
                }
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_mentions_var_inner(a, target, visited, visited_row, depth + 1)),
            _ => false,
        }
    }

    pub(super) fn ty_mentions_any_var_in_set(&self, ty: &Ty, set: &HashSet<TyVarId>) -> bool {
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_mentions_any_var_in_set_inner(ty, set, &mut visited, &mut visited_row, 0)
    }

    fn ty_mentions_any_var_in_set_inner(
        &self,
        ty: &Ty,
        set: &HashSet<TyVarId>,
        visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH {
            return true;
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target_ty)) => {
                            return self.ty_mentions_any_var_in_set_inner(
                                target_ty,
                                set,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        Some(super::TyVarState::Unbound { record, .. }) => {
                            if set.contains(&cur_id) {
                                return true;
                            }
                            if let Some(rc) = record {
                                if rc.fields.values().any(|v| {
                                    self.ty_mentions_any_var_in_set_inner(
                                        v,
                                        set,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    )
                                }) {
                                    return true;
                                }
                                if let Some(ref hom) = rc.homogeneous {
                                    if self.ty_mentions_any_var_in_set_inner(
                                        hom,
                                        set,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                            return false;
                        }
                        None => return set.contains(&cur_id),
                    }
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs.iter().any(|x| {
                self.ty_mentions_any_var_in_set_inner(x, set, visited, visited_row, depth + 1)
            }),
            Ty::Neg(inner) => {
                self.ty_mentions_any_var_in_set_inner(inner, set, visited, visited_row, depth + 1)
            }
            Ty::List(e) | Ty::Set(e) => {
                self.ty_mentions_any_var_in_set_inner(e, set, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_mentions_any_var_in_set_inner(k, set, visited, visited_row, depth + 1)
                    || self.ty_mentions_any_var_in_set_inner(
                        v,
                        set,
                        visited,
                        visited_row,
                        depth + 1,
                    )
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_mentions_any_var_in_set_inner(arg, set, visited, visited_row, depth + 1)
                    || self.ty_mentions_any_var_in_set_inner(
                        ret,
                        set,
                        visited,
                        visited_row,
                        depth + 1,
                    )
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_mentions_any_var_in_set_inner(
                                v,
                                set,
                                visited,
                                visited_row,
                                depth + 1,
                            ) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(super::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_mentions_any_var_in_set_inner(
                                        hom,
                                        set,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    );
                                }
                                _ => return false,
                            }
                        }
                    }
                }
            }
            Ty::Named(_, args) => args.iter().any(|a| {
                self.ty_mentions_any_var_in_set_inner(a, set, visited, visited_row, depth + 1)
            }),
            _ => false,
        }
    }

    fn ty_has_unbound_var(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_has_unbound_var_inner(ty, &mut visited, &mut visited_row, 0)
    }

    fn ty_has_unbound_var_inner(
        &self,
        ty: &Ty,
        visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH {
            return true;
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target)) => {
                            return self.ty_has_unbound_var_inner(
                                target,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        _ => return true,
                    }
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs
                .iter()
                .any(|x| self.ty_has_unbound_var_inner(x, visited, visited_row, depth + 1)),
            Ty::Neg(inner) => self.ty_has_unbound_var_inner(inner, visited, visited_row, depth + 1),
            Ty::List(e) | Ty::Set(e) => {
                self.ty_has_unbound_var_inner(e, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_has_unbound_var_inner(k, visited, visited_row, depth + 1)
                    || self.ty_has_unbound_var_inner(v, visited, visited_row, depth + 1)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_unbound_var_inner(arg, visited, visited_row, depth + 1)
                    || self.ty_has_unbound_var_inner(ret, visited, visited_row, depth + 1)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_has_unbound_var_inner(v, visited, visited_row, depth + 1) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(super::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_has_unbound_var_inner(
                                        hom,
                                        visited,
                                        visited_row,
                                        depth + 1,
                                    );
                                }
                                _ => return false,
                            }
                        }
                    }
                }
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_has_unbound_var_inner(a, visited, visited_row, depth + 1)),
            _ => false,
        }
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

    fn format_template_ty(&self, ty: &Ty) -> String {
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
                        is_opaque,
                        ..
                    } if *param_count == resolved.len() => {
                        if *is_opaque {
                            Some(Ty::Named(qualified_name.clone(), resolved))
                        } else {
                            if ctx.visited.contains(qualified_name) {
                                return None;
                            }
                            ctx.visited.insert(qualified_name.clone());
                            let res =
                                self.resolve_portable_ty_pure(target, &resolved, depth + 1, ctx);
                            ctx.visited.remove(qualified_name);
                            res
                        }
                    }
                    super::TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base,
                        is_opaque,
                        ..
                    } if *param_count == resolved.len() => {
                        if *is_opaque {
                            Some(Ty::Named(qualified_name.clone(), resolved))
                        } else {
                            if ctx.visited.contains(qualified_name) {
                                return None;
                            }
                            ctx.visited.insert(qualified_name.clone());
                            let res =
                                self.resolve_portable_ty_pure(base, &resolved, depth + 1, ctx);
                            ctx.visited.remove(qualified_name);
                            res
                        }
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
                | (Ty::Neg(a), Ty::Neg(b)) => go(u, a, b, bindings, eff_bindings, ctx),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    go(u, k1, k2, bindings, eff_bindings, ctx)
                        && go(u, v1, v2, bindings, eff_bindings, ctx)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx)),
                (Ty::Union(xs), Ty::Union(ys)) => {
                    match_unordered_set(u, xs, ys, true, bindings, eff_bindings, ctx)
                }
                (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                    match_unordered_set(u, xs, ys, false, bindings, eff_bindings, ctx)
                }
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx))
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
                        if !go(u, v1, &v2, bindings, eff_bindings, ctx) {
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
                        if !go(u, v1, v2, bindings, eff_bindings, ctx) {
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
                    if !go(u, a1, a2, bindings, eff_bindings, ctx)
                        || !go(u, r1, r2, bindings, eff_bindings, ctx)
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

        fn match_unordered_set(
            u: &Unifier,
            xs: &[Ty],
            ys: &[Ty],
            is_union: bool,
            bindings: &mut [Option<Ty>],
            eff_bindings: &mut [Option<EffectRow>],
            ctx: &mut RepWalkCtx,
        ) -> bool {
            if xs.len() > 8 || ys.len() > 8 {
                return xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings, ctx));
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
                for j in 0..ys.len() {
                    if used[j] {
                        continue;
                    }
                    if go(u, fixed_xs[fi], &ys[j], bindings, eff_bindings, ctx) {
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
                        ) {
                            return true;
                        }
                        used[j] = false;
                    }
                    bindings.clone_from_slice(&saved_b);
                    eff_bindings.clone_from_slice(&saved_e);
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
            )
        }

        if !go(self, template, target, &mut bindings, &mut eff_bindings, &mut ctx) {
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
    fn has_potential_impl_for(&self, trait_name: &str, target: &Ty, depth: usize) -> bool {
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
        match self.traits.trait_defs.get(trait_name) {
            Some(td) => td.param_count >= 2,
            None => true,
        }
    }

    /// Resolves `ty` using `resolve_ty_bounded` metered against the remaining
    /// `self.limits.unify_steps` budget, failing closed if the budget runs out.
    fn resolve_ty_metered(&mut self, ty: &Ty, span: &Span) -> Result<Ty, Syntax> {
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        if rem == 0 {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while improving trait constraints",
                span,
            ));
        }
        let mut budget = rem;
        let resolved = self.resolve_ty_bounded(ty, &mut budget);
        let consumed = rem.saturating_sub(budget);
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(consumed);
        if budget == 0 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while improving trait constraints",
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
            let ok = self.unify(&inst, resolved, span).is_ok();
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
    /// (`warn`) effect tag in any reachable effect row or handle (`R20-B-C1`).
    /// Fails closed (`true`) if the iterative traversal exceeds `MAX_UNIFY_STEPS`.
    fn ty_mentions_condition_or_warning(&self, ty: &Ty) -> bool {
        let mut ty_stack: Vec<&Ty> = vec![ty];
        let mut eff_stack: Vec<&EffectRow> = Vec::new();
        let mut field_stack: Vec<&FieldRow> = Vec::new();
        let mut visited_ty: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        let mut steps: usize = 0;

        while !ty_stack.is_empty() || !eff_stack.is_empty() || !field_stack.is_empty() {
            if let Some(cur) = ty_stack.pop() {
                steps += 1;
                if steps > super::MAX_UNIFY_STEPS {
                    return true;
                }
                match cur {
                    Ty::Var(id) => {
                        if !visited_ty.insert(*id) {
                            continue;
                        }
                        match self.arena.ty_vars.get(id.0) {
                            Some(super::TyVarState::Link(next)) => ty_stack.push(next),
                            Some(super::TyVarState::Unbound {
                                record: Some(rc), ..
                            }) => {
                                for fty in rc.fields.values() {
                                    ty_stack.push(fty);
                                }
                                if let Some(ref hom) = rc.homogeneous {
                                    ty_stack.push(hom);
                                }
                            }
                            _ => {}
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        eff_stack.push(effect);
                    }
                    Ty::EffectHandle { tag, arg, ret } => {
                        if tag.is_condition() || tag.is_warning() {
                            return true;
                        }
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                    }
                    Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => ty_stack.push(e),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Tuple(xs) | Ty::Named(_, xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) => field_stack.push(row),
                    _ => {}
                }
                continue;
            }
            if let Some(mut er) = eff_stack.pop() {
                loop {
                    steps += 1;
                    if steps > super::MAX_UNIFY_STEPS {
                        return true;
                    }
                    match er {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tag, tail } => {
                            if tag.is_condition() || tag.is_warning() {
                                return true;
                            }
                            er = tail;
                        }
                        EffectRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkEffect(next)) => er = next,
                                _ => break,
                            }
                        }
                    }
                }
                continue;
            }
            if let Some(mut fr) = field_stack.pop() {
                loop {
                    steps += 1;
                    if steps > super::MAX_UNIFY_STEPS {
                        return true;
                    }
                    match fr {
                        FieldRow::Empty => break,
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            ty_stack.push(fty);
                            fr = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkField(next)) => fr = next,
                                Some(super::RowVarState::UnboundField {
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
            }
        }
        false
    }

    /// Iterative worklist checking whether any reachable type, effect row, or
    /// field row mentions a rigid skolem belonging to the current `impl`
    /// (`R20-B-C1`). Fails closed (`true`) on step limit overflow.
    fn payload_worklist_mentions_impl_skolems<'a>(
        &'a self,
        mut ty_stack: Vec<&'a Ty>,
        mut eff_stack: Vec<&'a EffectRow>,
        mut field_stack: Vec<&'a FieldRow>,
        pre_impl_skolem_id: u64,
        pre_impl_row_vars: usize,
        skolem_eff_tags: &[EffectTag],
    ) -> bool {
        let skolem_eff_ids: HashSet<u64> = skolem_eff_tags.iter().map(|t| t.id).collect();
        let mut visited_ty: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        let mut steps: usize = 0;

        while !ty_stack.is_empty() || !eff_stack.is_empty() || !field_stack.is_empty() {
            if let Some(cur) = ty_stack.pop() {
                steps += 1;
                if steps > super::MAX_UNIFY_STEPS {
                    return true;
                }
                match cur {
                    Ty::Skolem(id, _) if *id >= pre_impl_skolem_id => return true,
                    Ty::Var(id) => {
                        if !visited_ty.insert(*id) {
                            continue;
                        }
                        match self.arena.ty_vars.get(id.0) {
                            Some(super::TyVarState::Link(next)) => ty_stack.push(next),
                            Some(super::TyVarState::Unbound {
                                record: Some(rc), ..
                            }) => {
                                for fty in rc.fields.values() {
                                    ty_stack.push(fty);
                                }
                                if let Some(ref hom) = rc.homogeneous {
                                    ty_stack.push(hom);
                                }
                            }
                            _ => {}
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                        eff_stack.push(effect);
                    }
                    Ty::EffectHandle { tag, arg, ret } => {
                        if skolem_eff_ids.contains(&tag.id) {
                            return true;
                        }
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                    }
                    Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => ty_stack.push(e),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Tuple(xs) | Ty::Named(_, xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) => field_stack.push(row),
                    _ => {}
                }
                continue;
            }
            if let Some(mut er) = eff_stack.pop() {
                loop {
                    steps += 1;
                    if steps > super::MAX_UNIFY_STEPS {
                        return true;
                    }
                    match er {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tag, tail } => {
                            if skolem_eff_ids.contains(&tag.id) {
                                return true;
                            }
                            er = tail;
                        }
                        EffectRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::LinkEffect(next)) => er = next,
                                _ => break,
                            }
                        }
                    }
                }
                continue;
            }
            if let Some(mut fr) = field_stack.pop() {
                loop {
                    steps += 1;
                    if steps > super::MAX_UNIFY_STEPS {
                        return true;
                    }
                    match fr {
                        FieldRow::Empty => break,
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            ty_stack.push(fty);
                            fr = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(super::RowVarState::SkolemField { .. })
                                    if rv.0 >= pre_impl_row_vars =>
                                {
                                    return true;
                                }
                                Some(super::RowVarState::LinkField(next)) => fr = next,
                                Some(super::RowVarState::UnboundField {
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
            }
        }
        false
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
    /// solved via an escape-sink `impl` (`R20-B-C1`).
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

    /// Conservative fail-closed check used at local-effect scope exit to
    /// decide whether a still-pending `WantedConstraint` in `wanted_stack` may
    /// resolve to an active self-impl, a local given dictionary, a future
    /// not-yet-declared `impl`, or an in-scope `impl` with `has_escape_sink == true`
    /// (directly or through a sub-constraint) (`R20-B-C1`, `R21-A-C2`, `R21-B-C3`).
    pub(super) fn wanted_may_hit_escape_sink_impl(&self, wc: &WantedConstraint) -> bool {
        // Check for unbound type/field-row vars directly on the DAG-shared
        // `&wc.ty` BEFORE resolving so huge binary-tuple DAGs (e.g. `R16-C6`
        // `t13` with 16,384 leaves) return `true` in O(depth) without
        // exponentially flattening `wc.ty` (`R21-A-C2`, `R21-B-C3`).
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
        // a later-declared sink `impl`, so fail closed immediately in O(1)
        // (`R21-A-C2`, `R21-B-C3`).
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
        // `impl` declared outside this scope could be a sink (`R21-B-C3`).
        if !matched_conclusive_impl {
            return true;
        }
        if let Some(k) = memo_key {
            visited_false.insert((trait_name.to_string(), k));
        }
        false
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
