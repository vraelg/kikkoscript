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

use super::Unifier;

const MAX_IMPL_SEARCH_DEPTH: usize = 16;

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

    /// Drains any concrete deferred smartmatches across all active
    /// `smartmatch_stack` frames into their corresponding `wanted_stack` frames
    /// when outside speculative backtracking (`trail_depth == 0`).
    /// Never call destructively when `trail_depth > 0`; callers inside a
    /// speculative trail must use a non-destructive probe instead.
    pub(super) fn drain_all_concrete_smartmatches(&mut self) -> Result<(), Syntax> {
        debug_assert_eq!(self.arena.trail_depth, 0);
        let frame_count = self.traits.smartmatch_stack.len();
        for idx in (0..frame_count).rev() {
            let items = core::mem::take(&mut self.traits.smartmatch_stack[idx]);
            if items.is_empty() {
                continue;
            }
            let backup = items.clone();
            let mut wanted = if idx < self.traits.wanted_stack.len() {
                core::mem::take(&mut self.traits.wanted_stack[idx])
            } else {
                Vec::new()
            };
            let remaining = self.drain_resolved_smartmatches(items, &mut wanted, true);
            if idx < self.traits.wanted_stack.len() {
                self.traits.wanted_stack[idx] = wanted;
            }
            match remaining {
                Ok(still_pending) => {
                    self.traits.smartmatch_stack[idx] = still_pending;
                }
                Err(err) => {
                    self.traits.smartmatch_stack[idx] = backup;
                    return Err(err);
                }
            }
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
        match self.prune_ty(ty) {
            Ty::Var(id) => id.0 < idx,
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                xs.iter().any(|x| self.ty_has_var_below_idx(x, idx))
            }
            Ty::Neg(inner) => self.ty_has_var_below_idx(&inner, idx),
            Ty::List(e) | Ty::Set(e) => self.ty_has_var_below_idx(&e, idx),
            Ty::Map(k, v) => {
                self.ty_has_var_below_idx(&k, idx) || self.ty_has_var_below_idx(&v, idx)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_var_below_idx(&arg, idx) || self.ty_has_var_below_idx(&ret, idx)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields
                    .values()
                    .any(|v| self.ty_has_var_below_idx(v, idx))
            }
            Ty::Named(_, args) => args.iter().any(|a| self.ty_has_var_below_idx(a, idx)),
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
    ) -> usize {
        self.push_wanted_constraint_to(trait_name, ty, effect, span, method_name, None)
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
        let id = self.alloc_constraint_id();
        let wc = WantedConstraint {
            id,
            trait_name,
            ty,
            effect,
            span,
            method_name,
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
                if let Some(eff_scope) = self.scopes.ann_eff_scopes.last_mut() {
                    eff_scope.insert(*eff_sym, ev);
                }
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
            let portable_sig =
                PortableTypeExpr::from_type_expr(&m.ty.item, &param_syms, eff_sym);
            bound_schemes.push((m.sym.item, m.name.clone(), scheme));
            method_defs.push((m.name.clone(), portable_sig));
        }

        if self.scopes.decl_scope_depth == 0 {
            if let Some(frame) = self.scopes.local_declared_traits_stack.last_mut() {
                frame.insert(decl.name.clone());
            }
        }
        self.insert_scoped_trait_def(
            decl.name.clone(),
            TraitDef {
                name: decl.name.clone(),
                param_count: decl.params.len(),
                has_effect_param: decl.effect_param.is_some(),
                methods: method_defs,
            },
        );
        // Bind the trait name marker as `()` so `mod { trait Describe a = ... }`
        // exports `"Describe"` cleanly for `use m.{ Describe, describe }`.
        self.scopes.env.insert(decl.sym.item, Scheme::mono(Ty::Unit));
        for (m_sym, m_name, scheme) in bound_schemes {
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
        let trait_def = self.traits.trait_defs.get(&decl.trait_name).cloned().ok_or_else(|| {
            Syntax::error(
                &format!(
                    "Unknown trait `{}` in `impl` (declare `trait {} a = do ... end` or import it with `use` first)",
                    decl.trait_name, decl.trait_name
                ),
                &decl.trait_span,
            )
        })?;

        // Validate method names match the trait definition 1-to-1.
        let sig_map: HashMap<&str, &PortableTypeExpr> = trait_def
            .methods
            .iter()
            .map(|(n, te)| (n.as_str(), te))
            .collect();
        let mut provided: HashSet<&str> = HashSet::new();
        for (m_name, m_span, _) in &decl.methods {
            if !sig_map.contains_key(m_name.as_str()) {
                let mut err = Syntax::error(
                    &format!("Trait `{}` has no method `{}`", trait_def.name, m_name),
                    m_span,
                );
                if let Some(best) = crate::compiler::syntax::closest_ident_suggestion(
                    m_name,
                    sig_map.keys().copied(),
                ) {
                    err = err.with_hint(format!("did you mean `{}`?", best));
                }
                return Err(err);
            }
            provided.insert(m_name.as_str());
        }
        let missing: Vec<String> = trait_def
            .methods
            .iter()
            .filter(|(req_name, _)| !provided.contains(req_name.as_str()))
            .map(|(req_name, _)| format!("`{}`", req_name))
            .collect();
        if !missing.is_empty() {
            let msg = if missing.len() == 1 {
                format!(
                    "Missing implementation of method {} in `impl {}`",
                    missing[0], trait_def.name
                )
            } else {
                format!(
                    "Missing implementation of methods {} in `impl {}`",
                    missing.join(", "),
                    trait_def.name
                )
            };
            return Err(Syntax::error(&msg, span));
        }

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
        let (impl_eff_tags, eff_param_syms, effect_tail_var): (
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

        // Collect free lowercase type variables in `decl.target` in deterministic order.
        let mut param_syms: Vec<SharedSymbol> = Vec::new();
        collect_type_expr_vars(&decl.target.item, &mut param_syms);

        // Validate every `impl` constraint (`TraitC v1 [v2 ...] [can ...]`).
        let mut template_constraints: Vec<(String, Vec<usize>, ConstraintEffect)> =
            Vec::with_capacity(decl.constraints.len());
        for c in &decl.constraints {
            let Some(c_trait_def) = self.traits.trait_defs.get(&c.trait_name).cloned() else {
                return Err(Syntax::error(
                    &format!("Unknown trait `{}` in `impl` constraint", c.trait_name),
                    &c.span,
                ));
            };
            if c.type_vars.len() != c_trait_def.param_count {
                return Err(Syntax::error(
                    &format!(
                        "Trait `{}` in `impl` constraint takes {} type parameter(s), found {}",
                        c.trait_name,
                        c_trait_def.param_count,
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
            let c_eff = match (c_trait_def.has_effect_param, &c.effect) {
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
            template_constraints.push((c_trait_def.name.clone(), p_idxs, c_eff));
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
            if let Some(eff_scope) = self.scopes.ann_eff_scopes.last_mut() {
                eff_scope.insert(ev_sym, rv);
            }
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

        // Create rigid Skolem effect tags for any quantified effect parameter in the
        // `impl` header BEFORE resolving `skolem_target` so function-typed targets
        // referencing `can e` share the exact same rigid Skolem effect row.
        let mut skolem_eff_rows: Vec<EffectRow> = Vec::with_capacity(eff_param_syms.len());
        let mut skolem_eff_tags: Vec<EffectTag> = Vec::with_capacity(eff_param_syms.len());
        for idx in 0..eff_param_syms.len() {
            let sk_tag = self.fresh_effect_tag(format!("e{}", idx));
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
            self.set_row_var(
                bound_rv,
                super::RowVarState::LinkEffect(skolem_eff_rows[idx].clone()),
            );
            if let Some(eff_scope) = self.scopes.ann_eff_scopes.last_mut() {
                eff_scope.insert(ev_sym, bound_rv);
            }
        }
        let prev_open_as_row = self.limits.resolve_open_record_as_row;
        self.limits.resolve_open_record_as_row = true;
        let skolem_target_res = self.resolve_type_expr(&decl.target);
        self.limits.resolve_open_record_as_row = prev_open_as_row;
        self.pop_ann_scope();
        let skolem_target_raw = self.resolve_ty(&skolem_target_res?);
        let skolem_target = match skolem_target_raw {
            Ty::Record(ref row) => {
                let (fields, tail) = self.flatten_field_row(row);
                if tail.is_some() {
                    let sk_row = self.fresh_skolem_field_row("Record");
                    let mut out = sk_row;
                    for (k, v) in fields.into_iter().rev() {
                        out = FieldRow::Extend {
                            label: k,
                            ty: Box::new(v),
                            tail: Box::new(out),
                        };
                    }
                    Ty::Record(out)
                } else {
                    skolem_target_raw
                }
            }
            other => other,
        };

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
        let wanted_depth_before = self.traits.wanted_stack.len();
        let ty_vars_before = self.arena.ty_vars.len();
        self.push_wanted_frame();

        let check_res: Result<(), Syntax> = (|| {
            for (m_name, m_span, m_expr) in &decl.methods {
                let sig_pte = sig_map[m_name.as_str()];
                let param_tys: Vec<Ty> = if trait_def.param_count == 1 {
                    vec![skolem_target.clone()]
                } else if let Ty::Tuple(ref elems) = skolem_target {
                    elems.clone()
                } else {
                    Vec::new()
                };
                let eff_rv = impl_skolem_eff.as_ref().map(|sk_eff| {
                    let bound_eff_rv = self.fresh_effect_row_var();
                    self.set_row_var(
                        bound_eff_rv,
                        super::RowVarState::LinkEffect(sk_eff.clone()),
                    );
                    bound_eff_rv
                });
                let expected_ty =
                    self.resolve_portable_type_expr(sig_pte, &param_tys, eff_rv, m_span)?;

                if self.ty_needs_bidirectional(&expected_ty) {
                    self.check_expr(m_expr, &expected_ty, eff)?;
                } else {
                    let impl_ty = self.infer(m_expr, eff)?;
                    if self.ty_needs_bidirectional(&impl_ty) {
                        self.check_subtype(&impl_ty, &expected_ty, &m_expr.span)?;
                    } else {
                        self.unify(&impl_ty, &expected_ty, &m_expr.span)?;
                    }
                }
            }

            // Solve every wanted constraint and deferred smartmatch emitted inside the impl body.
            let (mut wanted, smartmatches) = self.pop_wanted_frame();
            self.default_fractional_vars_above(self.arena.level);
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
                if let Some(dict) = self.solve_constraint(
                    &wc.trait_name,
                    &target,
                    wc.effect.as_ref(),
                    wc.method_name.as_deref(),
                    &wc.span,
                    0,
                )? {
                    self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
                } else if self.ty_has_unbound_var(&target) {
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
            Ok(())
        })();

        self.traits.active_self_impls.pop();
        self.traits.given_dicts.truncate(prev_givens_len);
        if check_res.is_err() {
            self.traits.impl_defs.pop();
            // Ensure wanted_stack and smartmatch_stack are balanced on early error.
            while self.traits.wanted_stack.len() > wanted_depth_before {
                self.pop_wanted_frame();
            }
            return check_res;
        }

        self.traits.trait_plan.impl_info.insert(
            decl.dict_sym,
            ImplElabInfo {
                param_syms: impl_param_syms,
                method_syms: method_syms_vec,
            },
        );
        // Bind `dict_sym` as a unit-typed internal marker so module records include it.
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

        for wc in wanted {
            let target = self.resolve_ty(&wc.ty);
            if let Some(dict) = self.solve_constraint_reducing(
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
    ) -> Result<Option<DictExpr>, Syntax> {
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
                return Ok(Some(DictExpr::SelfImplMethod(local_sym)));
            }
        }

        // 2. Local given dictionaries.
        let mut found_given = None;
        for given in self.traits.given_dicts.iter().rev() {
            if given.trait_name == trait_name && self.resolve_ty(&given.target_ty) == target {
                found_given = Some((given.expr.clone(), given.effect.clone()));
                break;
            }
        }
        if let Some((expr, given_eff)) = found_given {
            if let (Some(g_eff), Some(w_eff)) = (&given_eff, wanted_eff) {
                self.check_effect_subtype(g_eff, w_eff, span)?;
            }
            return Ok(Some(expr));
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
                    return Ok(Some(DictExpr::LocalParam(p_sym)));
                }
                if allow_abstract {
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
                    return Ok(Some(DictExpr::LocalParam(p_sym)));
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
                    if let Some(sub_dict) = self.solve_constraint_reducing(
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
                    return Ok(Some(if sub_dicts.is_empty() {
                        DictExpr::ImplRef(access)
                    } else {
                        DictExpr::ImplApp(access, sub_dicts)
                    }));
                }
                abstracted.truncate(saved_abs_len);
            }
        }

        Ok(None)
    }

    /// Attempts to construct a [`DictExpr`] proving `trait_name` holds for `ty`
    /// using local givens, active self-impls, and in-scope `impl` declarations.
    pub(super) fn solve_constraint(
        &mut self,
        trait_name: &str,
        ty: &Ty,
        wanted_eff: Option<&EffectRow>,
        method_name: Option<&str>,
        span: &Span,
        depth: usize,
    ) -> Result<Option<DictExpr>, Syntax> {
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
                return Ok(Some(DictExpr::SelfImplMethod(local_sym)));
            }
        }

        // 2. Local given dictionaries (constrained `impl` or `Trait a => ...`).
        let mut found_given = None;
        for given in self.traits.given_dicts.iter().rev() {
            if given.trait_name == trait_name && self.resolve_ty(&given.target_ty) == target {
                found_given = Some((given.expr.clone(), given.effect.clone()));
                break;
            }
        }
        if let Some((expr, given_eff)) = found_given {
            if let (Some(g_eff), Some(w_eff)) = (&given_eff, wanted_eff) {
                self.check_effect_subtype(g_eff, w_eff, span)?;
            }
            return Ok(Some(expr));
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
                    if let Some(sub_dict) = self.solve_constraint(
                        sub_trait,
                        &sub_target,
                        sub_eff.as_ref(),
                        None,
                        span,
                        depth + 1,
                    )? {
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
                    return Ok(Some(if sub_dicts.is_empty() {
                        DictExpr::ImplRef(access)
                    } else {
                        DictExpr::ImplApp(access, sub_dicts)
                    }));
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
                        let widened = self.widen_set_types_deep(&sm.lhs_ty);
                        self.check_subtype(&widened, &arg, &sm.lhs_span)?;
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
        for _ in 0..8 {
            self.improve_wanted_slice(wanted)?;
            let mut any_changed = false;
            let mut next_pending = Vec::with_capacity(pending.len());
            for sm in pending {
                let pruned_rhs = self.prune_ty(&sm.rhs_ty);
                if !matches!(pruned_rhs, Ty::Var(_)) {
                    if self.resolve_concrete_smartmatch_into_wanted(
                        &sm,
                        Some(wanted),
                        allow_defer_compound,
                    )? {
                        any_changed = true;
                    } else {
                        next_pending.push(sm);
                    }
                } else {
                    // Check whether a local `GivenDict` (`Accepts p v => ...`) matches directly.
                    let pat = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.rhs_ty));
                    let val = self.resolve_ty(&self.widen_singleton_or_refinement(&sm.lhs_ty));
                    let has_given = self.traits.given_dicts.iter().any(|g| {
                        g.trait_name == "Accepts"
                            && matches!(
                                self.resolve_ty(&g.target_ty),
                                Ty::Tuple(ref elems) if elems.len() == 2 && elems[0] == pat && elems[1] == val
                            )
                    });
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
        if scheme.ty_vars.is_empty() && scheme.row_vars.is_empty() && scheme.trait_bounds.is_empty()
        {
            return Ok(scheme.ty.clone());
        }
        let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &scheme.ty_vars {
            ty_subst.insert(id, self.fresh_ty_var(kind));
        }
        let mut row_subst: HashMap<crate::common::RowVarId, crate::common::RowVarId> =
            HashMap::new();
        for &rv in &scheme.row_vars {
            let fresh = match self.arena.row_vars[rv.0] {
                super::RowVarState::UnboundField { .. }
                | super::RowVarState::LinkField(_)
                | super::RowVarState::SkolemField { .. } => self.fresh_field_row_var(),
                super::RowVarState::UnboundEffect { .. } | super::RowVarState::LinkEffect(_) => {
                    self.fresh_effect_row_var()
                }
            };
            row_subst.insert(rv, fresh);
        }
        let mut budget = super::MAX_RESOLVE_NODES;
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
                if let super::RowVarState::UnboundField { level, lacks, .. } =
                    self.arena.row_vars[fresh_rv.0].clone()
                {
                    self.set_row_var(
                        fresh_rv,
                        super::RowVarState::UnboundField {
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
                if let super::RowVarState::UnboundField {
                    level,
                    homogeneous,
                    lacks: mut existing,
                } = self.arena.row_vars[fresh_rv.0].clone()
                {
                    existing.extend(lacks.iter().cloned());
                    self.set_row_var(
                        fresh_rv,
                        super::RowVarState::UnboundField {
                            level,
                            homogeneous,
                            lacks: existing,
                        },
                    );
                }
            }
        }
        self.instantiate_record_constraints(scheme, &ty_subst, &row_subst, &mut budget, span)?;
        let inst_ty = self
            .apply_subst(&scheme.ty, &ty_subst, &row_subst, &mut budget)
            .map_err(|()| {
                Syntax::error(
                    "Type inference exceeded complexity limit (instantiated type too large)",
                    span,
                )
            })?;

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
    pub(super) fn resolve_maybe_constrained_type(
        &mut self,
        te: &Spanned<TypeExpr>,
    ) -> Result<(Ty, Vec<TraitBound>, Vec<TyVarId>), Syntax> {
        match &te.item {
            TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                let mut bounds = Vec::with_capacity(constraints.len());
                for c in constraints {
                    let Some(tdef) = self.traits.trait_defs.get(&c.trait_name).cloned() else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            &c.span,
                        ));
                    };
                    if c.type_vars.len() != tdef.param_count {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                tdef.param_count,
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
                    let eff_var = match (tdef.has_effect_param, &c.effect) {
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
                                    if let Some(scope) = self.scopes.ann_eff_scopes.last_mut() {
                                        scope.insert(ev_sym, fresh);
                                    }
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
                        trait_name: tdef.name.clone(),
                        ty_vars: v_ids,
                        eff_var,
                    });
                }
                let mut explicit_has_vars = Vec::with_capacity(has_fields.len());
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
                let (inner_ty, inner_bounds, inner_has) = self.resolve_maybe_constrained_type(ty)?;
                bounds.extend(inner_bounds);
                for v in inner_has {
                    if !explicit_has_vars.contains(&v) {
                        explicit_has_vars.push(v);
                    }
                }
                Ok((inner_ty, bounds, explicit_has_vars))
            }
            _ => Ok((self.resolve_type_expr(te)?, Vec::new(), Vec::new())),
        }
    }

    pub(super) fn ty_mentions_var(&self, ty: &Ty, target: TyVarId) -> bool {
        let mut visited = HashSet::new();
        self.ty_mentions_var_inner(ty, target, &mut visited)
    }

    fn ty_mentions_var_inner(
        &self,
        ty: &Ty,
        target: TyVarId,
        visited: &mut HashSet<TyVarId>,
    ) -> bool {
        match self.prune_ty(ty) {
            Ty::Var(id) => {
                if id == target {
                    return true;
                }
                if !visited.insert(id) {
                    return false;
                }
                if let Some(rc) = self.record_constraint_of(id) {
                    if rc
                        .fields
                        .values()
                        .any(|v| self.ty_mentions_var_inner(v, target, visited))
                    {
                        return true;
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        if self.ty_mentions_var_inner(hom, target, visited) {
                            return true;
                        }
                    }
                }
                false
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs
                .iter()
                .any(|x| self.ty_mentions_var_inner(x, target, visited)),
            Ty::Neg(inner) => self.ty_mentions_var_inner(&inner, target, visited),
            Ty::List(e) | Ty::Set(e) => self.ty_mentions_var_inner(&e, target, visited),
            Ty::Map(k, v) => {
                self.ty_mentions_var_inner(&k, target, visited)
                    || self.ty_mentions_var_inner(&v, target, visited)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_mentions_var_inner(&arg, target, visited)
                    || self.ty_mentions_var_inner(&ret, target, visited)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields
                    .values()
                    .any(|v| self.ty_mentions_var_inner(v, target, visited))
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_mentions_var_inner(a, target, visited)),
            _ => false,
        }
    }

    pub(super) fn ty_mentions_any_var_in_set(&self, ty: &Ty, set: &HashSet<TyVarId>) -> bool {
        let mut visited = HashSet::new();
        self.ty_mentions_any_var_in_set_inner(ty, set, &mut visited)
    }

    fn ty_mentions_any_var_in_set_inner(
        &self,
        ty: &Ty,
        set: &HashSet<TyVarId>,
        visited: &mut HashSet<TyVarId>,
    ) -> bool {
        match self.prune_ty(ty) {
            Ty::Var(id) => {
                if set.contains(&id) {
                    return true;
                }
                if !visited.insert(id) {
                    return false;
                }
                if let Some(rc) = self.record_constraint_of(id) {
                    if rc
                        .fields
                        .values()
                        .any(|v| self.ty_mentions_any_var_in_set_inner(v, set, visited))
                    {
                        return true;
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        if self.ty_mentions_any_var_in_set_inner(hom, set, visited) {
                            return true;
                        }
                    }
                }
                false
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => xs
                .iter()
                .any(|x| self.ty_mentions_any_var_in_set_inner(x, set, visited)),
            Ty::Neg(inner) => self.ty_mentions_any_var_in_set_inner(&inner, set, visited),
            Ty::List(e) | Ty::Set(e) => self.ty_mentions_any_var_in_set_inner(&e, set, visited),
            Ty::Map(k, v) => {
                self.ty_mentions_any_var_in_set_inner(&k, set, visited)
                    || self.ty_mentions_any_var_in_set_inner(&v, set, visited)
            }
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_mentions_any_var_in_set_inner(&arg, set, visited)
                    || self.ty_mentions_any_var_in_set_inner(&ret, set, visited)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields
                    .values()
                    .any(|v| self.ty_mentions_any_var_in_set_inner(v, set, visited))
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_mentions_any_var_in_set_inner(a, set, visited)),
            _ => false,
        }
    }

    fn ty_has_unbound_var(&self, ty: &Ty) -> bool {
        match self.prune_ty(ty) {
            Ty::Var(_) => true,
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                xs.iter().any(|x| self.ty_has_unbound_var(x))
            }
            Ty::Neg(inner) => self.ty_has_unbound_var(&inner),
            Ty::List(e) | Ty::Set(e) => self.ty_has_unbound_var(&e),
            Ty::Map(k, v) => self.ty_has_unbound_var(&k) || self.ty_has_unbound_var(&v),
            Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_unbound_var(&arg) || self.ty_has_unbound_var(&ret)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields.values().any(|v| self.ty_has_unbound_var(v))
            }
            Ty::Named(_, args) => args.iter().any(|a| self.ty_has_unbound_var(a)),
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
        match ty {
            Ty::Var(id) if id.0 < param_count => Ty::Var(*id),
            Ty::Var(_) => self.resolve_ty(ty),
            Ty::Tuple(xs) => Ty::Tuple(
                xs.iter()
                    .map(|x| self.normalize_template_ty(x, param_count, eff_rv_to_idx))
                    .collect(),
            ),
            Ty::List(e) => Ty::List(Box::new(self.normalize_template_ty(
                e,
                param_count,
                eff_rv_to_idx,
            ))),
            Ty::Set(e) => Ty::Set(Box::new(self.normalize_template_ty(
                e,
                param_count,
                eff_rv_to_idx,
            ))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.normalize_template_ty(k, param_count, eff_rv_to_idx)),
                Box::new(self.normalize_template_ty(v, param_count, eff_rv_to_idx)),
            ),
            Ty::Named(n, args) => Ty::Named(
                n.clone(),
                args.iter()
                    .map(|a| self.normalize_template_ty(a, param_count, eff_rv_to_idx))
                    .collect(),
            ),
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(row);
                let norm: BTreeMap<String, Ty> = fields
                    .into_iter()
                    .map(|(k, v)| (k, self.normalize_template_ty(&v, param_count, eff_rv_to_idx)))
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
                    arg: Box::new(self.normalize_template_ty(arg, param_count, eff_rv_to_idx)),
                    ret: Box::new(self.normalize_template_ty(ret, param_count, eff_rv_to_idx)),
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
    ) -> Option<Ty> {
        if depth > 24 {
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
            PortableTypeExpr::LitString(s) => Some(Ty::singleton_str(s.clone())),
            PortableTypeExpr::LitKeyword(k) => Some(Ty::singleton_keyword(k.clone())),
            PortableTypeExpr::Neg(inner) => {
                Some(Ty::neg(self.resolve_portable_ty_pure(inner, param_tys, depth + 1)?))
            }
            PortableTypeExpr::Var(idx) => param_tys.get(*idx as usize).cloned(),
            PortableTypeExpr::Wildcard => None,
            PortableTypeExpr::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.resolve_portable_ty_pure(x, param_tys, depth + 1)?);
                }
                Some(Ty::Tuple(out))
            }
            PortableTypeExpr::List(inner) => Some(Ty::List(Box::new(
                self.resolve_portable_ty_pure(inner, param_tys, depth + 1)?,
            ))),
            PortableTypeExpr::Record { fields, open } => {
                if *open {
                    return None;
                }
                let mut map = BTreeMap::new();
                for (k, v) in fields {
                    map.insert(k.clone(), self.resolve_portable_ty_pure(v, param_tys, depth + 1)?);
                }
                Some(Ty::Record(FieldRow::from_fields(map, None)))
            }
            PortableTypeExpr::Named(name, args)
                if crate::common::builtin_type_arity(name).is_some() =>
            {
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_portable_ty_pure(a, param_tys, depth + 1)?);
                }
                crate::common::builtin_type_from_name(name, resolved)
            }
            PortableTypeExpr::Named(name, args) => {
                let def = self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))?;
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_portable_ty_pure(a, param_tys, depth + 1)?);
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
                            self.resolve_portable_ty_pure(target, &resolved, depth + 1)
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
                            self.resolve_portable_ty_pure(base, &resolved, depth + 1)
                        }
                    }
                    _ => None,
                }
            }
            PortableTypeExpr::Union(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.resolve_portable_ty_pure(m, param_tys, depth + 1)?);
                }
                Some(Ty::union(out))
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.resolve_portable_ty_pure(m, param_tys, depth + 1)?);
                }
                Some(Ty::intersection(out))
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.resolve_portable_ty_pure(ty, param_tys, depth + 1)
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
        fn go(
            u: &Unifier,
            tmpl: &Ty,
            target: &Ty,
            bindings: &mut [Option<Ty>],
            eff_bindings: &mut [Option<EffectRow>],
        ) -> bool {
            match (tmpl, target) {
                (Ty::Var(id), actual) if id.0 < bindings.len() => match &bindings[id.0] {
                    Some(prev) => u.tys_match_nominal(prev, actual),
                    None => {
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
                | (Ty::Neg(a), Ty::Neg(b)) => go(u, a, b, bindings, eff_bindings),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    go(u, k1, k2, bindings, eff_bindings) && go(u, v1, v2, bindings, eff_bindings)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| go(u, x, y, bindings, eff_bindings)),
                (Ty::Union(xs), Ty::Union(ys)) => {
                    match_unordered_set(u, xs, ys, true, bindings, eff_bindings)
                }
                (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                    match_unordered_set(u, xs, ys, false, bindings, eff_bindings)
                }
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings))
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
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0) else {
                            return false;
                        };
                        if !go(u, v1, &v2, bindings, eff_bindings) {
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
                        if !go(u, v1, v2, bindings, eff_bindings) {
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
                    if !go(u, a1, a2, bindings, eff_bindings)
                        || !go(u, r1, r2, bindings, eff_bindings)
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
        ) -> bool {
            if xs.len() > 8 || ys.len() > 8 {
                return xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| go(u, x, y, bindings, eff_bindings));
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
            ) -> bool {
                if *budget == 0 {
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
                    if go(u, fixed_xs[fi], &ys[j], bindings, eff_bindings) {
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
            )
        }

        if !go(self, template, target, &mut bindings, &mut eff_bindings) {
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

        fn tys_compat_approx(u: &Unifier, a: &Ty, b: &Ty, depth: usize) -> bool {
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
                | (Ty::Neg(x), Ty::Neg(y)) => tys_compat_approx(u, x, y, depth + 1),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    tys_compat_approx(u, k1, k2, depth + 1)
                        && tys_compat_approx(u, v1, v2, depth + 1)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| tys_compat_approx(u, x, y, depth + 1)),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| tys_compat_approx(u, x, y, depth + 1))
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
                    tys_compat_approx(u, a1, a2, depth + 1)
                        && tys_compat_approx(u, r1, r2, depth + 1)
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
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0) else {
                            return false;
                        };
                        if !tys_compat_approx(u, v1, &v2, depth + 1) {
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
                        Some(v2) => tys_compat_approx(u, v1, v2, depth + 1),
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
        ) -> bool {
            match (tmpl, actual) {
                (_, Ty::Var(_)) => true,
                (Ty::Var(id), act) if id.0 < param_count => match &bindings[id.0] {
                    Some(prev) => tys_compat_approx(u, prev, act, 0),
                    None => {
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
                | (Ty::Neg(a), Ty::Neg(b)) => compat_with_vars(u, a, b, param_count, bindings),
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    compat_with_vars(u, k1, k2, param_count, bindings)
                        && compat_with_vars(u, v1, v2, param_count, bindings)
                }
                (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| compat_with_vars(u, x, y, param_count, bindings)),
                (Ty::Named(n1, a1), Ty::Named(n2, a2))
                    if u.named_types_match(n1, n2) && a1.len() == a2.len() =>
                {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| compat_with_vars(u, x, y, param_count, bindings))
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
                    compat_with_vars(u, a1, a2, param_count, bindings)
                        && compat_with_vars(u, r1, r2, param_count, bindings)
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
                        let Some(v2) = u.resolve_portable_ty_pure(fte, a2, 0) else {
                            return false;
                        };
                        if !compat_with_vars(u, v1, &v2, param_count, bindings) {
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
                        Some(v2) => compat_with_vars(u, v1, v2, param_count, bindings),
                        None => t2.is_some(),
                    })
                }
                (Ty::Union(_), Ty::Union(_)) | (Ty::Intersection(_), Ty::Intersection(_)) => true,
                _ => false,
            }
        }

        for given in &self.traits.given_dicts {
            if given.trait_name == trait_name {
                let g_ty = self.resolve_ty(&given.target_ty);
                let mut none_bindings = [];
                if compat_with_vars(self, &g_ty, resolved, 0, &mut none_bindings) {
                    return true;
                }
            }
        }

        for imp in &self.traits.impl_defs {
            if imp.trait_name != trait_name {
                continue;
            }
            let mut bindings: Vec<Option<Ty>> = vec![None; imp.param_count];
            if compat_with_vars(
                self,
                &imp.target_template,
                resolved,
                imp.param_count,
                &mut bindings,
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
            match row {
                EffectRow::Empty => EffectRow::Empty,
                EffectRow::Var(rv) if rv.0 < fresh_effs.len() => fresh_effs[rv.0].clone(),
                EffectRow::Var(rv) => EffectRow::Var(*rv),
                EffectRow::Extend { tag, tail } => EffectRow::Extend {
                    tag: tag.clone(),
                    tail: Box::new(subst_eff(tail, fresh_effs)),
                },
            }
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
        let resolved = self.resolve_ty(target);
        let Ty::Tuple(ref elems) = resolved else {
            return Ok(false);
        };
        if elems.len() < 2
            || !self.ty_has_unbound_var(&resolved)
            || elems.iter().all(|e| matches!(e, Ty::Var(_)))
        {
            return Ok(false);
        }

        // If any local `GivenDict` for `trait_name` can match `resolved`, defer to
        // local dictionary resolution rather than eagerly unifying against a global `impl`.
        let given_count = self.traits.given_dicts.len();
        for idx in 0..given_count {
            if self.traits.given_dicts[idx].trait_name != trait_name {
                continue;
            }
            let g_ty = self.resolve_ty(&self.traits.given_dicts[idx].target_ty.clone());
            let mark = self.begin_trail();
            let ok = self.unify(&g_ty, &resolved, span).is_ok();
            self.rollback_trail(mark);
            if ok {
                return Ok(false);
            }
        }

        let mut matching_idx: Option<usize> = None;
        let impl_count = self.traits.impl_defs.len();
        for idx in 0..impl_count {
            if self.traits.impl_defs[idx].trait_name != trait_name {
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
            let ok = self.unify(&inst, &resolved, span).is_ok();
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
        self.unify(&inst, &resolved, span)?;
        Ok(self.resolve_ty(&resolved) != resolved)
    }

    /// Runs fixed-point unique-impl improvement over a slice of wanted
    /// constraints (up to 8 passes so chained `into` pipelines propagate).
    pub(super) fn improve_wanted_slice(
        &mut self,
        wanted: &[WantedConstraint],
    ) -> Result<(), Syntax> {
        for _ in 0..8 {
            let mut any_changed = false;
            for wc in wanted {
                let target = self.resolve_ty(&wc.ty);
                if self.try_improve_unique_multi_param_impl(&wc.trait_name, &target, &wc.span)? {
                    any_changed = true;
                }
            }
            if !any_changed {
                break;
            }
        }
        Ok(())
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

    fn prune(ty: &Ty, subst: &[Option<Ty>]) -> Ty {
        let mut cur = ty.clone();
        for _ in 0..64 {
            if let Ty::Var(id) = cur {
                if let Some(Some(next)) = subst.get(id.0) {
                    cur = next.clone();
                    continue;
                }
            }
            break;
        }
        cur
    }

    fn occurs(var: usize, ty: &Ty, subst: &[Option<Ty>]) -> bool {
        match prune(ty, subst) {
            Ty::Var(id) => id.0 == var,
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                xs.iter().any(|x| occurs(var, x, subst))
            }
            Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => occurs(var, &e, subst),
            Ty::Map(k, v) => occurs(var, &k, subst) || occurs(var, &v, subst),
            Ty::Named(_, args) => args.iter().any(|x| occurs(var, x, subst)),
            Ty::Record(r) | Ty::Variant(r) => r.flatten().0.values().any(|v| occurs(var, v, subst)),
            Ty::EffectHandle { arg, ret, .. } | Ty::Function { arg, ret, .. } => {
                occurs(var, &arg, subst) || occurs(var, &ret, subst)
            }
            _ => false,
        }
    }

    fn flatten_set_members(ty: &Ty, is_union: bool, subst: &[Option<Ty>], out: &mut Vec<Ty>) {
        let p = prune(ty, subst);
        match p {
            Ty::Union(ms) if is_union => {
                for m in ms {
                    flatten_set_members(&m, is_union, subst, out);
                }
            }
            Ty::Intersection(ms) if !is_union => {
                for m in ms {
                    flatten_set_members(&m, is_union, subst, out);
                }
            }
            other => out.push(other),
        }
    }

    fn unify_unordered_set(
        u: &Unifier,
        xs: &[Ty],
        ys: &[Ty],
        is_union: bool,
        subst: &mut [Option<Ty>],
    ) -> bool {
        let mut flat_x = Vec::new();
        for x in xs {
            flatten_set_members(x, is_union, subst, &mut flat_x);
        }
        let mut flat_y = Vec::new();
        for y in ys {
            flatten_set_members(y, is_union, subst, &mut flat_y);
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
                    .all(|(x, y)| unify_pair(u, x, y, subst));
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
        ) -> bool {
            if *budget == 0 {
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
                    if !unify_pair(u, &Ty::Var(TyVarId(x_vars[0])), &combined, subst) {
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
                    if !unify_pair(u, &Ty::Var(TyVarId(y_vars[0])), &combined, subst) {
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
                );
            }
            let saved = subst.to_vec();
            for x in x_conc {
                if *budget == 0 {
                    return true;
                }
                if unify_pair(u, x, &y_conc[yi], subst)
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
        ) -> bool {
            if *budget == 0 {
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
                );
            }
            let saved = subst.to_vec();
            // Try unmatched `y_conc` entries first so valid bijections succeed immediately.
            for pass in 0..2 {
                for yj in 0..y_conc.len() {
                    if (pass == 0) == y_matched[yj] {
                        continue;
                    }
                    if *budget == 0 {
                        return true;
                    }
                    if unify_pair(u, &x_conc[xi], &y_conc[yj], subst) {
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
        )
    }

    fn unify_pair(u: &Unifier, t1: &Ty, t2: &Ty, subst: &mut [Option<Ty>]) -> bool {
        let p1 = prune(t1, subst);
        let p2 = prune(t2, subst);
        match (p1, p2) {
            (Ty::Var(i1), Ty::Var(i2)) if i1 == i2 => true,
            (Ty::Var(id), other) if id.0 < subst.len() => {
                if occurs(id.0, &other, subst) {
                    return false;
                }
                subst[id.0] = Some(other);
                true
            }
            (other, Ty::Var(id)) if id.0 < subst.len() => {
                if occurs(id.0, &other, subst) {
                    return false;
                }
                subst[id.0] = Some(other);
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
            | (Ty::Neg(x), Ty::Neg(y)) => unify_pair(u, &x, &y, subst),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                unify_pair(u, &k1, &k2, subst) && unify_pair(u, &v1, &v2, subst)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
                .iter()
                .zip(ys.iter())
                .all(|(x, y)| unify_pair(u, x, y, subst)),
            (Ty::Union(xs), Ty::Union(ys)) => unify_unordered_set(u, &xs, &ys, true, subst),
            (Ty::Union(xs), other) => unify_unordered_set(u, &xs, &[other], true, subst),
            (other, Ty::Union(ys)) => unify_unordered_set(u, &[other], &ys, true, subst),
            (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                unify_unordered_set(u, &xs, &ys, false, subst)
            }
            (Ty::Intersection(xs), other) => unify_unordered_set(u, &xs, &[other], false, subst),
            (other, Ty::Intersection(ys)) => unify_unordered_set(u, &[other], &ys, false, subst),
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if u.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                a1.iter()
                    .zip(a2.iter())
                    .all(|(x, y)| unify_pair(u, x, y, subst))
            }
            (Ty::Record(r1), Ty::Named(n2, a2)) | (Ty::Named(n2, a2), Ty::Record(r1)) => {
                let (f1, t1) = r1.flatten();
                if t1.is_none() {
                    return false;
                }
                let Some(super::TypeDef::Record(rdef)) = u.lookup_canonical_type_def(&n2) else {
                    return false;
                };
                if (rdef.is_opaque && rdef.sealed) || rdef.param_count != a2.len() {
                    return false;
                }
                for (k, v1) in &f1 {
                    let Some((_, fte)) = rdef.fields.iter().find(|(fk, _)| fk == k) else {
                        return false;
                    };
                    let Some(v2) = u.resolve_portable_ty_pure(fte, &a2, 0) else {
                        return true;
                    };
                    if !unify_pair(u, v1, &v2, subst) {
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
                        if !unify_pair(u, v1, v2, subst) {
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
            ) => unify_pair(u, &a1, &a2, subst) && unify_pair(u, &r1, &r2, subst),
            (Ty::Variant(r1), Ty::Variant(r2)) => {
                let (f1, t1) = r1.flatten();
                let (f2, t2) = r2.flatten();
                if t1.is_none() && t2.is_none() && f1.len() != f2.len() {
                    return false;
                }
                for (k, v1) in &f1 {
                    if let Some(v2) = f2.get(k) {
                        if !unify_pair(u, v1, v2, subst) {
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
            ) => t1 == t2 && unify_pair(u, &a1, &a2, subst) && unify_pair(u, &r1, &r2, subst),
            _ => false,
        }
    }

    let b_shifted = shift_vars(b, a_params, b_params);
    unify_pair(u, a, &b_shifted, &mut subst)
}
