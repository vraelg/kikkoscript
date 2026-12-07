//! Polar Algebraic Subtyping (`Simple-Sub`) type checker with true
//! set-theoretic union (`A | B`) and intersection (`A & B`) types,
//! row-preserving record overlays (`{ ..cfg, k: v }`), flow-sensitive
//! occurrence typing (`is-string`, `is-list`, ...), covariant effect rows with
//! irrefutable `handle` discharge, nominal ADTs + Maranget exhaustiveness,
//! rigid protocol extension checking, and provenance-annotated diagnostics.
//!
//! Runs directly on hoisted [`SST`] trees (sharing the exact same frontend as
//! Hindley-Milner [`Unifier`](crate::compiler::Unifier)):
//! - **HM + Leijen Scoped Labels + Koka Effect Rows** (`Unifier`), vs.
//! - **Polar Algebraic Subtyping (`Simple-Sub`)** (`UnionChecker`).
//!
//! Algorithm follows Lionel Parreaux's *"The Simple Essence of Algebraic
//! Subtyping"* (ICFP 2020) and Stephen Dolan's *Algebraic Subtyping* (MLsub),
//! extended with MLstruct-style polar record overlays and occurrence-typing
//! type-predicate filters.

use crate::{
    common::{
        data::Builtin,
        span::{Span, Spanned},
        ty::{EffectRow, FieldRow, RowVarId, Ty, TyVarId},
    },
    compat::*,
    compiler::{hoist::HoistMeta, syntax::Syntax},
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{Pattern, TypeExpr, SST},
    },
};

mod coalesce;
mod infer;
mod solve;

pub use coalesce::{InferredUnionType, UnionTy};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct VarId(pub(super) usize);

/// Runtime type-test predicates recognized for flow-sensitive occurrence typing
/// inside `if is-* x { ... } else { ... }` and `match` guards.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum TypePred {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    List,
    Record,
    Map,
    Set,
}

impl TypePred {
    pub(super) fn from_builtin(b: Builtin) -> Option<TypePred> {
        match b {
            Builtin::IsUnit => Some(TypePred::Unit),
            Builtin::IsInt => Some(TypePred::Int),
            Builtin::IsFloat => Some(TypePred::Float),
            Builtin::IsRat => Some(TypePred::Rat),
            Builtin::IsBool => Some(TypePred::Bool),
            Builtin::IsString => Some(TypePred::String),
            Builtin::IsList => Some(TypePred::List),
            Builtin::IsRecord => Some(TypePred::Record),
            Builtin::IsMap => Some(TypePred::Map),
            Builtin::IsSet => Some(TypePred::Set),
            _ => None,
        }
    }

    pub(super) fn display_name(self) -> &'static str {
        match self {
            TypePred::Unit => "()",
            TypePred::Int => "Int",
            TypePred::Float => "Float",
            TypePred::Rat => "Rat",
            TypePred::Bool => "Bool",
            TypePred::String => "String",
            TypePred::List => "List",
            TypePred::Record => "Record",
            TypePred::Map => "Map",
            TypePred::Set => "Set",
        }
    }
}

/// Polar record-update overlay `{ ..src, written... }` enabling row-preserving
/// polymorphic record override AND brand-new field extension without HM row
/// variables: any field requested on the result is served from `written` when
/// present or forwarded directly to `src` otherwise.
#[derive(Debug, Clone)]
pub(super) struct RecordOverlay {
    pub(super) written: BTreeMap<String, SimpleTy>,
    pub(super) src: VarId,
}

/// Internal polar subtyping graph node.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum SimpleTy {
    Top,
    Bot,
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Bytes,
    FloatArray,
    Regex,
    Var(VarId),
    Tuple(Vec<SimpleTy>),
    List(Box<SimpleTy>),
    Set(Box<SimpleTy>),
    Map(Box<SimpleTy>, Box<SimpleTy>),
    /// Structural record with width & depth subtyping:
    /// `{ a: Int, b: String } <: { a: Int }`.
    Record(BTreeMap<String, SimpleTy>),
    /// Open nominal label / variant member (`Some Int`, `Ok Int`, `None ()`).
    Label(String, Box<SimpleTy>),
    /// Declared nominal algebraic data type (`Tree Int`, `Color`, `Coop-Step t e`).
    Named(String, Vec<SimpleTy>),
    /// Function type (contravariant in `arg`, covariant in `ret` and `eff`).
    Function {
        arg: Box<SimpleTy>,
        ret: Box<SimpleTy>,
        eff: VarId,
    },
    /// Set-theoretic union `A | B` (positive/output position).
    Union(Vec<SimpleTy>),
    /// Set-theoretic intersection `A & B` (negative/input position).
    #[allow(dead_code)]
    Inter(Vec<SimpleTy>),
    EffectHandle {
        name: String,
        arg: Box<SimpleTy>,
        ret: Box<SimpleTy>,
    },
    /// First-class open protocol handle (`protocol Describe = { ... }`).
    ProtocolHandle(u64, String),
    /// Covariant effect tag flowing through function `eff` variables.
    EffectTag(String),
    /// Rigid skolem type constant for universally quantified `extend Any/List/...`.
    Skolem(u64, String),
    /// Rigid abstract record for `extend Record with Proto` (subtypes `{}` only).
    SkolemRecord(u64, String),
}

#[derive(Debug, Clone)]
pub(super) struct VarState {
    pub(super) level: usize,
    pub(super) lower_bounds: Vec<SimpleTy>,
    /// Source span where each concrete lower bound first entered this variable
    /// (for multi-note union provenance diagnostics).
    pub(super) lower_origins: HashMap<SimpleTy, Span>,
    pub(super) upper_bounds: Vec<SimpleTy>,
    /// When set, every concrete lower bound flowing into this variable must
    /// share the same runtime operator family (`Int`, `Float`, `Rat`, `String`,
    /// `Bytes`, or `List`), catching mixed-family `+`/`-`/`<` across instantiations.
    pub(super) homogeneous_span: Option<Span>,
    /// Row-preserving record overlay when this variable represents `{ ..src, k: v }`.
    pub(super) record_overlay: Option<RecordOverlay>,
    /// Flow-sensitive occurrence-typing inclusion filters: concrete lower bounds
    /// matching `pred` are forwarded into `dst`.
    pub(super) include_filters: Vec<(TypePred, VarId, Span)>,
    /// Flow-sensitive occurrence-typing exclusion filters: concrete lower bounds
    /// NOT matching `pred` are forwarded into `dst`.
    pub(super) exclude_filters: Vec<(TypePred, VarId, Span)>,
    /// Covariant effect-discharge filters: `EffectTag(name)` lower bounds NOT
    /// in `excluded` are forwarded into `dst`.
    pub(super) effect_filters: Vec<(BTreeSet<String>, VarId, Span)>,
}

/// Polymorphic Simple-Sub type scheme (`forall vars at level > scheme_level`).
#[derive(Debug, Clone)]
pub(super) struct PolyTy {
    pub(super) level: usize,
    pub(super) body: SimpleTy,
}

/// Variance polarity of a type parameter on a declared ADT (`type T a = ...`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Variance {
    Bivariant,
    Covariant,
    Contravariant,
    Invariant,
}

impl Variance {
    pub(super) fn join(self, other: Variance) -> Variance {
        use Variance::*;
        match (self, other) {
            (Bivariant, x) | (x, Bivariant) => x,
            (Covariant, Covariant) => Covariant,
            (Contravariant, Contravariant) => Contravariant,
            _ => Invariant,
        }
    }

    pub(super) fn flip(self) -> Variance {
        use Variance::*;
        match self {
            Bivariant => Bivariant,
            Covariant => Contravariant,
            Contravariant => Covariant,
            Invariant => Invariant,
        }
    }

    pub(super) fn compose(self, inner: Variance) -> Variance {
        use Variance::*;
        match (self, inner) {
            (Bivariant, _) | (_, Bivariant) => Bivariant,
            (Invariant, _) | (_, Invariant) => Invariant,
            (Covariant, x) => x,
            (Contravariant, x) => x.flip(),
        }
    }
}

/// Configuration knobs for Polar Algebraic Subtyping (`Simple-Sub`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct UnionCheckConfig {
    /// Reject top-level and `mod`-exported bindings whose inferred output type
    /// silently widens into an unannotated untagged union (`A | B`).
    pub strict_exports: bool,
}

#[derive(Debug, Clone)]
pub(super) struct AdtDef {
    pub(super) name: String,
    pub(super) params: Vec<SharedSymbol>,
    pub(super) variances: Vec<Variance>,
    pub(super) constructors: BTreeMap<String, Option<Spanned<TypeExpr>>>,
    pub(super) ctor_order: Vec<String>,
}

#[derive(Debug, Clone)]
pub(super) enum TypeDef {
    Adt(AdtDef),
    Alias {
        params: Vec<SharedSymbol>,
        target: Spanned<TypeExpr>,
    },
}

#[derive(Debug, Clone)]
pub(super) struct ProtocolDef {
    pub(super) name: String,
    pub(super) methods: Vec<(String, Spanned<TypeExpr>)>,
}

/// Hard step budget for `UnionChecker::constrain` to prevent adversarial or
/// cyclic type graphs from hanging or exhausting memory.
pub(super) const MAX_CONSTRAIN_STEPS: usize = 250_000;
/// Maximum nested backtracking depth for union/intersection snapshot search.
pub(super) const MAX_BACKTRACK_DEPTH: usize = 12;
/// Hard step budget for `Coalescer::coalesce` to guarantee bounded output size.
pub(super) const MAX_COALESCE_STEPS: usize = 100_000;
/// Guard depth for transparent `type` alias expansion.
pub(super) const MAX_ALIAS_DEPTH: usize = 32;

/// Full-featured Polar Algebraic Subtyping (`Simple-Sub`) type checker.
pub struct UnionChecker {
    pub(super) vars: Vec<VarState>,
    pub(super) level: usize,
    pub(super) env: HashMap<UniqueSymbol, PolyTy>,
    /// Polymorphic export schemes for statically known `mod { ... }` bindings.
    pub(super) module_schemes: HashMap<UniqueSymbol, HashMap<String, PolyTy>>,
    /// Nested submodule export schemes (`outer.inner`).
    pub(super) nested_module_schemes:
        HashMap<UniqueSymbol, HashMap<String, HashMap<String, PolyTy>>>,
    pub(super) mutable_symbols: HashSet<UniqueSymbol>,
    pub(super) symbol_names: HashMap<UniqueSymbol, String>,
    /// Scoped type-variable bindings for inline annotations & `type`/`protocol` decls.
    pub(super) ann_var_scopes: Vec<HashMap<SharedSymbol, SimpleTy>>,
    /// Declared named ADTs and transparent type aliases.
    pub(super) type_defs: HashMap<String, TypeDef>,
    /// Reverse index from ADT constructor name (`"Leaf"`) to owning ADT (`"Tree"`).
    pub(super) ctor_to_adt: HashMap<String, String>,
    pub(super) alias_depth: usize,
    pub(super) next_protocol_id: u64,
    pub(super) protocols: HashMap<u64, ProtocolDef>,
    pub(super) next_skolem_id: u64,
    /// Memoized `(lhs, rhs)` subtyping constraints preventing cycles.
    pub(super) cache: HashSet<(SimpleTy, SimpleTy)>,
    /// Persistent cache of extruded proxy variables `(orig_var, polar, max_lvl) -> proxy_var`.
    pub(super) extrude_cache: HashMap<(VarId, bool, usize), VarId>,
    /// Constraint-solving step counter (bounded by [`MAX_CONSTRAIN_STEPS`]).
    pub(super) constrain_steps: usize,
    /// Current snapshot backtracking nesting depth (bounded by [`MAX_BACKTRACK_DEPTH`]).
    pub(super) backtrack_depth: usize,
    /// When `true`, reject unannotated top-level / `mod`-exported bindings that
    /// infer an untagged output union (`--strict-exports`).
    pub(super) strict_exports: bool,
    /// Tracks whether the checker is currently inside a top-level or `mod` export block.
    pub(super) in_export_scope: bool,
    /// Unannotated exported user bindings collected for `--strict-exports` checking.
    pub(super) unannotated_exports: Vec<(String, UniqueSymbol, Span)>,
}

impl UnionChecker {
    fn new(meta: &HoistMeta, config: UnionCheckConfig) -> Self {
        UnionChecker {
            vars: Vec::new(),
            level: 0,
            env: HashMap::new(),
            module_schemes: HashMap::new(),
            nested_module_schemes: HashMap::new(),
            mutable_symbols: meta.mutable_symbols.clone(),
            symbol_names: meta.symbol_names.clone(),
            ann_var_scopes: vec![HashMap::new()],
            type_defs: HashMap::new(),
            ctor_to_adt: HashMap::new(),
            alias_depth: 0,
            next_protocol_id: 1,
            protocols: HashMap::new(),
            next_skolem_id: 1,
            cache: HashSet::new(),
            extrude_cache: HashMap::new(),
            constrain_steps: 0,
            backtrack_depth: 0,
            strict_exports: config.strict_exports,
            in_export_scope: true,
            unannotated_exports: Vec::new(),
        }
    }

    /// Type-checks hoisted [`SST`] using Polar Algebraic Subtyping (`Simple-Sub`),
    /// inferring commutative set-theoretic union (`A | B`) and intersection
    /// (`A & B`) types along with covariant effect sets.
    pub fn check(sst: &Spanned<SST>, meta: &HoistMeta) -> Result<InferredUnionType, Syntax> {
        Self::check_with_config(sst, meta, &BTreeMap::new(), UnionCheckConfig::default())
    }

    /// Type-checks hoisted [`SST`] with statically typed host globals (from
    /// `Host::with_fn`, `Host::with_value`, `Host::with_user_data`, and
    /// `HostModule`), providing static host FFI parity with HM.
    pub fn check_with_global_tys(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
    ) -> Result<InferredUnionType, Syntax> {
        Self::check_with_config(sst, meta, global_tys, UnionCheckConfig::default())
    }

    /// Type-checks hoisted [`SST`] with statically typed host globals and
    /// explicit [`UnionCheckConfig`] options (such as `strict_exports`).
    pub fn check_with_config(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
        config: UnionCheckConfig,
    ) -> Result<InferredUnionType, Syntax> {
        let mut checker = UnionChecker::new(meta, config);
        let root_eff = checker.fresh_var_id();

        let outer_lambda = match &sst.item {
            SST::ScopedLambda(outer) => Some(outer),
            SST::Base(crate::construct::tree::Base::Block(stmts)) if stmts.len() == 1 => {
                match &stmts[0].item {
                    SST::ScopedLambda(outer) => Some(outer),
                    _ => None,
                }
            }
            _ => None,
        };
        let target = if !global_tys.is_empty() {
            if let Some(outer) = outer_lambda {
                let mut param_syms = Vec::new();
                collect_wrapper_param_syms(&outer.arg.item, &mut param_syms);
                for sym in param_syms {
                    if let Some(name) = meta.symbol_names.get(&sym) {
                        if let Some(template_ty) = global_tys.get(name) {
                            if let Ty::Record(row) = template_ty {
                                let (fields, tail) = row.flatten();
                                if tail.is_none() {
                                    let mut field_schemes = HashMap::new();
                                    for (fname, fty) in &fields {
                                        let sch = checker.template_ty_to_poly(fty);
                                        field_schemes.insert(fname.clone(), sch);
                                    }
                                    checker.module_schemes.insert(sym, field_schemes);
                                }
                            }
                            let poly = checker.template_ty_to_poly(template_ty);
                            checker.env.insert(sym, poly);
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

        checker.level += 1;
        let ty = checker.infer(target, root_eff)?;
        checker.level -= 1;
        checker.verify_homogeneous_ops()?;
        if checker.strict_exports {
            checker.verify_strict_exports()?;
        }

        let resolved = coalesce::coalesce_root(&checker.vars, &ty);
        let effects = checker.collect_effect_names(root_eff);
        Ok(InferredUnionType {
            ty: resolved,
            effects,
        })
    }

    fn verify_strict_exports(&self) -> Result<(), Syntax> {
        for (name, sym, span) in &self.unannotated_exports {
            if let Some(poly) = self.env.get(sym) {
                let resolved = coalesce::coalesce_root(&self.vars, &poly.body);
                if let Some(union_str) = first_positive_untagged_union(&resolved, true) {
                    return Err(Syntax::error(
                        &format!(
                            "Strict exports: `{}` infers an unannotated union `{}` in `{}`. Fix the branch mismatch or add an explicit type annotation (e.g. `{}: ... = ...`)",
                            name, union_str, resolved, name
                        ),
                        span,
                    ));
                }
            }
        }
        Ok(())
    }

    fn template_ty_to_poly(&mut self, template: &Ty) -> PolyTy {
        let outer_lvl = self.level;
        self.level += 1;
        let mut ty_map: HashMap<TyVarId, SimpleTy> = HashMap::new();
        let mut eff_map: HashMap<RowVarId, VarId> = HashMap::new();
        let body = self.lower_hm_template_ty(template, &mut ty_map, &mut eff_map);
        self.level -= 1;
        PolyTy {
            level: outer_lvl,
            body,
        }
    }

    fn lower_hm_template_ty(
        &mut self,
        ty: &Ty,
        ty_map: &mut HashMap<TyVarId, SimpleTy>,
        eff_map: &mut HashMap<RowVarId, VarId>,
    ) -> SimpleTy {
        match ty {
            Ty::Unit => SimpleTy::Unit,
            Ty::Int => SimpleTy::Int,
            Ty::Float => SimpleTy::Float,
            Ty::Rat => SimpleTy::Rat,
            Ty::Bool => SimpleTy::Bool,
            Ty::String => SimpleTy::String,
            Ty::Bytes => SimpleTy::Bytes,
            Ty::FloatArray => SimpleTy::FloatArray,
            Ty::Regex => SimpleTy::Regex,
            Ty::Var(id) => ty_map
                .entry(*id)
                .or_insert_with(|| self.fresh_var())
                .clone(),
            Ty::Tuple(xs) => SimpleTy::Tuple(
                xs.iter()
                    .map(|x| self.lower_hm_template_ty(x, ty_map, eff_map))
                    .collect(),
            ),
            Ty::List(e) => SimpleTy::List(Box::new(self.lower_hm_template_ty(e, ty_map, eff_map))),
            Ty::Set(e) => SimpleTy::Set(Box::new(self.lower_hm_template_ty(e, ty_map, eff_map))),
            Ty::Map(k, v) => SimpleTy::Map(
                Box::new(self.lower_hm_template_ty(k, ty_map, eff_map)),
                Box::new(self.lower_hm_template_ty(v, ty_map, eff_map)),
            ),
            Ty::Function { arg, ret, effect } => {
                let eff = self.lower_hm_template_eff(effect, eff_map);
                SimpleTy::Function {
                    arg: Box::new(self.lower_hm_template_ty(arg, ty_map, eff_map)),
                    ret: Box::new(self.lower_hm_template_ty(ret, ty_map, eff_map)),
                    eff,
                }
            }
            Ty::Record(row) => {
                let (fields, _) = row.flatten();
                SimpleTy::Record(
                    fields
                        .iter()
                        .map(|(k, v)| (k.clone(), self.lower_hm_template_ty(v, ty_map, eff_map)))
                        .collect(),
                )
            }
            Ty::Variant(row) => {
                let (fields, _) = row.flatten();
                let mut items = Vec::with_capacity(fields.len());
                for (k, v) in &fields {
                    items.push(SimpleTy::Label(
                        k.clone(),
                        Box::new(self.lower_hm_template_ty(v, ty_map, eff_map)),
                    ));
                }
                match items.len() {
                    0 => SimpleTy::Bot,
                    1 => items.pop().unwrap(),
                    _ => SimpleTy::Union(items),
                }
            }
            Ty::Named(name, args) => SimpleTy::Named(
                name.clone(),
                args.iter()
                    .map(|a| self.lower_hm_template_ty(a, ty_map, eff_map))
                    .collect(),
            ),
            Ty::EffectHandle { tag, arg, ret } => SimpleTy::EffectHandle {
                name: tag.name.clone(),
                arg: Box::new(self.lower_hm_template_ty(arg, ty_map, eff_map)),
                ret: Box::new(self.lower_hm_template_ty(ret, ty_map, eff_map)),
            },
            Ty::ProtocolHandle { id, name } => SimpleTy::ProtocolHandle(*id, name.clone()),
            Ty::Skolem(id, name) => SimpleTy::Skolem(*id, name.clone()),
            Ty::Union(members) => {
                let lowered: Vec<SimpleTy> = members
                    .iter()
                    .map(|m| self.lower_hm_template_ty(m, ty_map, eff_map))
                    .collect();
                match lowered.len() {
                    0 => SimpleTy::Bot,
                    1 => lowered.into_iter().next().unwrap(),
                    _ => SimpleTy::Union(lowered),
                }
            }
        }
    }

    fn lower_hm_template_eff(
        &mut self,
        row: &EffectRow,
        eff_map: &mut HashMap<RowVarId, VarId>,
    ) -> VarId {
        let (tags, tail) = row.flatten();
        let v = match tail {
            Some(rv) => *eff_map.entry(rv).or_insert_with(|| self.fresh_var_id()),
            None => self.fresh_var_id(),
        };
        for tag in tags {
            let eff_ty = SimpleTy::EffectTag(tag.name);
            if !self.vars[v.0].lower_bounds.contains(&eff_ty) {
                self.vars[v.0].lower_bounds.push(eff_ty);
            }
        }
        v
    }

    pub(super) fn fresh_var_id(&mut self) -> VarId {
        self.fresh_var_at(self.level)
    }

    pub(super) fn fresh_var_at(&mut self, level: usize) -> VarId {
        let id = VarId(self.vars.len());
        self.vars.push(VarState {
            level,
            lower_bounds: Vec::new(),
            lower_origins: HashMap::new(),
            upper_bounds: Vec::new(),
            homogeneous_span: None,
            record_overlay: None,
            include_filters: Vec::new(),
            exclude_filters: Vec::new(),
            effect_filters: Vec::new(),
        });
        id
    }

    pub(super) fn fresh_var(&mut self) -> SimpleTy {
        SimpleTy::Var(self.fresh_var_id())
    }

    pub(super) fn fresh_homogeneous_var(&mut self, span: &Span) -> SimpleTy {
        let id = self.fresh_var_id();
        self.vars[id.0].homogeneous_span = Some(span.clone());
        SimpleTy::Var(id)
    }

    pub(super) fn fresh_numeric_var(&mut self) -> SimpleTy {
        let id = self.fresh_var_id();
        self.vars[id.0].upper_bounds.push(SimpleTy::Union(vec![
            SimpleTy::Int,
            SimpleTy::Float,
            SimpleTy::Rat,
        ]));
        SimpleTy::Var(id)
    }

    pub(super) fn fresh_skolem(&mut self, name: &str) -> SimpleTy {
        let id = self.next_skolem_id;
        self.next_skolem_id += 1;
        SimpleTy::Skolem(id, name.to_string())
    }

    pub(super) fn fresh_skolem_record(&mut self, name: &str) -> SimpleTy {
        let id = self.next_skolem_id;
        self.next_skolem_id += 1;
        SimpleTy::SkolemRecord(id, name.to_string())
    }

    /// Lowers every variable reachable inside `ty` to at most `max_level`
    /// (enforcing ML Value Restriction on `mut` and expansive bindings).
    pub(super) fn clamp_levels(&mut self, ty: &SimpleTy, max_level: usize) {
        let mut visited = HashSet::new();
        self.clamp_levels_rec(ty, max_level, &mut visited);
    }

    fn clamp_levels_rec(&mut self, ty: &SimpleTy, max_level: usize, visited: &mut HashSet<VarId>) {
        match ty {
            SimpleTy::Var(id) => {
                if !visited.insert(*id) {
                    return;
                }
                if self.vars[id.0].level > max_level {
                    self.vars[id.0].level = max_level;
                }
                let lbs = self.vars[id.0].lower_bounds.clone();
                let ubs = self.vars[id.0].upper_bounds.clone();
                let overlay = self.vars[id.0].record_overlay.clone();
                for lb in &lbs {
                    self.clamp_levels_rec(lb, max_level, visited);
                }
                for ub in &ubs {
                    self.clamp_levels_rec(ub, max_level, visited);
                }
                if let Some(ov) = overlay {
                    self.clamp_levels_rec(&SimpleTy::Var(ov.src), max_level, visited);
                    for v in ov.written.values() {
                        self.clamp_levels_rec(v, max_level, visited);
                    }
                }
            }
            SimpleTy::Tuple(xs) | SimpleTy::Union(xs) | SimpleTy::Inter(xs) => {
                for x in xs {
                    self.clamp_levels_rec(x, max_level, visited);
                }
            }
            SimpleTy::List(e) | SimpleTy::Set(e) | SimpleTy::Label(_, e) => {
                self.clamp_levels_rec(e, max_level, visited);
            }
            SimpleTy::Map(k, v) => {
                self.clamp_levels_rec(k, max_level, visited);
                self.clamp_levels_rec(v, max_level, visited);
            }
            SimpleTy::Record(fs) => {
                for v in fs.values() {
                    self.clamp_levels_rec(v, max_level, visited);
                }
            }
            SimpleTy::Named(_, args) => {
                for a in args {
                    self.clamp_levels_rec(a, max_level, visited);
                }
            }
            SimpleTy::Function { arg, ret, eff } => {
                self.clamp_levels_rec(arg, max_level, visited);
                self.clamp_levels_rec(ret, max_level, visited);
                self.clamp_levels_rec(&SimpleTy::Var(*eff), max_level, visited);
            }
            SimpleTy::EffectHandle { arg, ret, .. } => {
                self.clamp_levels_rec(arg, max_level, visited);
                self.clamp_levels_rec(ret, max_level, visited);
            }
            _ => {}
        }
    }

    pub(super) fn max_level(&self, ty: &SimpleTy) -> usize {
        match ty {
            SimpleTy::Top
            | SimpleTy::Bot
            | SimpleTy::Unit
            | SimpleTy::Int
            | SimpleTy::Float
            | SimpleTy::Rat
            | SimpleTy::Bool
            | SimpleTy::String
            | SimpleTy::Bytes
            | SimpleTy::FloatArray
            | SimpleTy::Regex
            | SimpleTy::ProtocolHandle(_, _)
            | SimpleTy::EffectTag(_)
            | SimpleTy::Skolem(_, _)
            | SimpleTy::SkolemRecord(_, _) => 0,
            SimpleTy::Var(id) => self.vars[id.0].level,
            SimpleTy::Tuple(xs) | SimpleTy::Union(xs) | SimpleTy::Inter(xs) => {
                xs.iter().map(|x| self.max_level(x)).max().unwrap_or(0)
            }
            SimpleTy::List(e) | SimpleTy::Set(e) | SimpleTy::Label(_, e) => self.max_level(e),
            SimpleTy::Map(k, v) => self.max_level(k).max(self.max_level(v)),
            SimpleTy::Record(fs) => fs.values().map(|v| self.max_level(v)).max().unwrap_or(0),
            SimpleTy::Named(_, args) => args.iter().map(|a| self.max_level(a)).max().unwrap_or(0),
            SimpleTy::Function { arg, ret, eff } => self
                .max_level(arg)
                .max(self.max_level(ret))
                .max(self.vars[eff.0].level),
            SimpleTy::EffectHandle { arg, ret, .. } => self.max_level(arg).max(self.max_level(ret)),
        }
    }

    /// Copies a `SimpleTy` so no variable inside it has level > `max_lvl`,
    /// reusing persistent extruded proxy variables so repeated interactions
    /// stay linear instead of minting exponential duplicate vars.
    pub(super) fn extrude(&mut self, ty: &SimpleTy, polar: bool, max_lvl: usize) -> SimpleTy {
        if self.max_level(ty) <= max_lvl {
            return ty.clone();
        }
        match ty {
            SimpleTy::Var(id) => SimpleTy::Var(self.extrude_var(*id, polar, max_lvl)),
            SimpleTy::Tuple(xs) => SimpleTy::Tuple(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            SimpleTy::List(e) => SimpleTy::List(Box::new(self.extrude(e, polar, max_lvl))),
            SimpleTy::Set(e) => SimpleTy::Set(Box::new(self.extrude(e, polar, max_lvl))),
            SimpleTy::Map(k, v) => SimpleTy::Map(
                Box::new(self.extrude(k, polar, max_lvl)),
                Box::new(self.extrude(v, polar, max_lvl)),
            ),
            SimpleTy::Record(fs) => SimpleTy::Record(
                fs.iter()
                    .map(|(k, v)| (k.clone(), self.extrude(v, polar, max_lvl)))
                    .collect(),
            ),
            SimpleTy::Named(n, args) => SimpleTy::Named(
                n.clone(),
                args.iter()
                    .map(|a| self.extrude(a, polar, max_lvl))
                    .collect(),
            ),
            SimpleTy::Label(n, p) => {
                SimpleTy::Label(n.clone(), Box::new(self.extrude(p, polar, max_lvl)))
            }
            SimpleTy::Function { arg, ret, eff } => {
                let new_arg = self.extrude(arg, !polar, max_lvl);
                let new_ret = self.extrude(ret, polar, max_lvl);
                let new_eff = self.extrude_var(*eff, polar, max_lvl);
                SimpleTy::Function {
                    arg: Box::new(new_arg),
                    ret: Box::new(new_ret),
                    eff: new_eff,
                }
            }
            SimpleTy::EffectHandle { name, arg, ret } => SimpleTy::EffectHandle {
                name: name.clone(),
                arg: Box::new(self.extrude(arg, !polar, max_lvl)),
                ret: Box::new(self.extrude(ret, polar, max_lvl)),
            },
            SimpleTy::Union(xs) => SimpleTy::Union(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            SimpleTy::Inter(xs) => SimpleTy::Inter(
                xs.iter()
                    .map(|x| self.extrude(x, polar, max_lvl))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn extrude_var(&mut self, id: VarId, polar: bool, max_lvl: usize) -> VarId {
        if self.vars[id.0].level <= max_lvl {
            return id;
        }
        if let Some(&mapped) = self.extrude_cache.get(&(id, polar, max_lvl)) {
            return mapped;
        }
        let nv = self.fresh_var_at(max_lvl);
        self.vars[nv.0].homogeneous_span = self.vars[id.0].homogeneous_span.clone();
        self.extrude_cache.insert((id, polar, max_lvl), nv);
        if polar {
            if !self.vars[id.0].upper_bounds.contains(&SimpleTy::Var(nv)) {
                self.vars[id.0].upper_bounds.push(SimpleTy::Var(nv));
            }
            if let Some(ov) = self.vars[id.0].record_overlay.clone() {
                let new_src = self.extrude_var(ov.src, true, max_lvl);
                let new_written: BTreeMap<String, SimpleTy> = ov
                    .written
                    .iter()
                    .map(|(k, v)| (k.clone(), self.extrude(v, true, max_lvl)))
                    .collect();
                self.vars[nv.0].record_overlay = Some(RecordOverlay {
                    written: new_written,
                    src: new_src,
                });
            }
            let lbs = self.vars[id.0].lower_bounds.clone();
            let orig_spans = self.vars[id.0].lower_origins.clone();
            for lb in &lbs {
                let ext = self.extrude(lb, true, max_lvl);
                if let Some(sp) = orig_spans.get(lb) {
                    self.vars[nv.0]
                        .lower_origins
                        .entry(ext.clone())
                        .or_insert_with(|| sp.clone());
                }
                if !self.vars[nv.0].lower_bounds.contains(&ext) {
                    self.vars[nv.0].lower_bounds.push(ext);
                }
            }
        } else {
            if !self.vars[id.0].lower_bounds.contains(&SimpleTy::Var(nv)) {
                self.vars[id.0].lower_bounds.push(SimpleTy::Var(nv));
            }
            let ubs = self.vars[id.0].upper_bounds.clone();
            for ub in &ubs {
                let ext = self.extrude(ub, false, max_lvl);
                if !self.vars[nv.0].upper_bounds.contains(&ext) {
                    self.vars[nv.0].upper_bounds.push(ext);
                }
            }
        }
        nv
    }

    /// Instantiates a polymorphic scheme by freshening every variable with
    /// `level > poly.level`.
    pub(super) fn instantiate(&mut self, poly: &PolyTy) -> SimpleTy {
        let mut freshened = HashMap::new();
        self.freshen_above(&poly.body, poly.level, &mut freshened)
    }

    fn freshen_var(
        &mut self,
        id: VarId,
        cutoff: usize,
        map: &mut HashMap<VarId, VarId>,
    ) -> VarId {
        if self.vars[id.0].level <= cutoff {
            return id;
        }
        if let Some(&nv) = map.get(&id) {
            return nv;
        }
        let nv = self.fresh_var_at(self.level);
        self.vars[nv.0].homogeneous_span = self.vars[id.0].homogeneous_span.clone();
        map.insert(id, nv);

        let lbs = self.vars[id.0].lower_bounds.clone();
        let orig_spans = self.vars[id.0].lower_origins.clone();
        let ubs = self.vars[id.0].upper_bounds.clone();
        let overlay = self.vars[id.0].record_overlay.clone();
        let inc_filters = self.vars[id.0].include_filters.clone();
        let exc_filters = self.vars[id.0].exclude_filters.clone();
        let eff_filters = self.vars[id.0].effect_filters.clone();

        let mut new_lbs = Vec::with_capacity(lbs.len());
        for t in &lbs {
            let ft = self.freshen_above(t, cutoff, map);
            if let Some(sp) = orig_spans.get(t) {
                self.vars[nv.0]
                    .lower_origins
                    .entry(ft.clone())
                    .or_insert_with(|| sp.clone());
            }
            new_lbs.push(ft);
        }
        let new_ubs: Vec<SimpleTy> = ubs
            .iter()
            .map(|t| self.freshen_above(t, cutoff, map))
            .collect();
        self.vars[nv.0].lower_bounds = new_lbs;
        self.vars[nv.0].upper_bounds = new_ubs;

        if let Some(ov) = overlay {
            let new_src = self.freshen_var(ov.src, cutoff, map);
            let new_written: BTreeMap<String, SimpleTy> = ov
                .written
                .iter()
                .map(|(k, v)| (k.clone(), self.freshen_above(v, cutoff, map)))
                .collect();
            self.vars[nv.0].record_overlay = Some(RecordOverlay {
                written: new_written,
                src: new_src,
            });
        }
        for (pred, dst, sp) in inc_filters {
            let new_dst = self.freshen_var(dst, cutoff, map);
            self.vars[nv.0].include_filters.push((pred, new_dst, sp));
        }
        for (pred, dst, sp) in exc_filters {
            let new_dst = self.freshen_var(dst, cutoff, map);
            self.vars[nv.0].exclude_filters.push((pred, new_dst, sp));
        }
        for (excl, dst, sp) in eff_filters {
            let new_dst = self.freshen_var(dst, cutoff, map);
            self.vars[nv.0].effect_filters.push((excl, new_dst, sp));
        }

        nv
    }

    pub(super) fn freshen_above(
        &mut self,
        ty: &SimpleTy,
        cutoff: usize,
        map: &mut HashMap<VarId, VarId>,
    ) -> SimpleTy {
        if self.max_level(ty) <= cutoff {
            return ty.clone();
        }
        match ty {
            SimpleTy::Var(id) => SimpleTy::Var(self.freshen_var(*id, cutoff, map)),
            SimpleTy::Tuple(xs) => SimpleTy::Tuple(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            SimpleTy::List(e) => SimpleTy::List(Box::new(self.freshen_above(e, cutoff, map))),
            SimpleTy::Set(e) => SimpleTy::Set(Box::new(self.freshen_above(e, cutoff, map))),
            SimpleTy::Map(k, v) => SimpleTy::Map(
                Box::new(self.freshen_above(k, cutoff, map)),
                Box::new(self.freshen_above(v, cutoff, map)),
            ),
            SimpleTy::Record(fs) => SimpleTy::Record(
                fs.iter()
                    .map(|(k, v)| (k.clone(), self.freshen_above(v, cutoff, map)))
                    .collect(),
            ),
            SimpleTy::Named(n, args) => SimpleTy::Named(
                n.clone(),
                args.iter()
                    .map(|a| self.freshen_above(a, cutoff, map))
                    .collect(),
            ),
            SimpleTy::Label(n, p) => {
                SimpleTy::Label(n.clone(), Box::new(self.freshen_above(p, cutoff, map)))
            }
            SimpleTy::Function { arg, ret, eff } => {
                let new_arg = self.freshen_above(arg, cutoff, map);
                let new_ret = self.freshen_above(ret, cutoff, map);
                let new_eff = self.freshen_var(*eff, cutoff, map);
                SimpleTy::Function {
                    arg: Box::new(new_arg),
                    ret: Box::new(new_ret),
                    eff: new_eff,
                }
            }
            SimpleTy::EffectHandle { name, arg, ret } => SimpleTy::EffectHandle {
                name: name.clone(),
                arg: Box::new(self.freshen_above(arg, cutoff, map)),
                ret: Box::new(self.freshen_above(ret, cutoff, map)),
            },
            SimpleTy::Union(xs) => SimpleTy::Union(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            SimpleTy::Inter(xs) => SimpleTy::Inter(
                xs.iter()
                    .map(|x| self.freshen_above(x, cutoff, map))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    pub(super) fn verify_homogeneous_ops(&self) -> Result<(), Syntax> {
        for idx in 0..self.vars.len() {
            let Some(span) = &self.vars[idx].homogeneous_span else {
                continue;
            };
            let mut heads = BTreeSet::new();
            let mut visited = HashSet::new();
            self.collect_concrete_heads(&SimpleTy::Var(VarId(idx)), &mut heads, &mut visited);
            if heads.len() > 1 {
                let list: Vec<&str> = heads.into_iter().collect();
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: incompatible operand types ({}) in binary operation",
                        list.join(" vs ")
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    pub(super) fn collect_concrete_heads(
        &self,
        ty: &SimpleTy,
        heads: &mut BTreeSet<&'static str>,
        visited: &mut HashSet<VarId>,
    ) {
        match ty {
            SimpleTy::Var(id) => {
                if !visited.insert(*id) {
                    return;
                }
                if self.vars[id.0].record_overlay.is_some() {
                    heads.insert("Record");
                    return;
                }
                for lb in &self.vars[id.0].lower_bounds {
                    self.collect_concrete_heads(lb, heads, visited);
                }
            }
            SimpleTy::Union(xs) => {
                for x in xs {
                    self.collect_concrete_heads(x, heads, visited);
                }
            }
            SimpleTy::Int => {
                heads.insert("Int");
            }
            SimpleTy::Float => {
                heads.insert("Float");
            }
            SimpleTy::Rat => {
                heads.insert("Rat");
            }
            SimpleTy::String => {
                heads.insert("String");
            }
            SimpleTy::Bytes => {
                heads.insert("Bytes");
            }
            SimpleTy::FloatArray => {
                heads.insert("F64Array");
            }
            SimpleTy::Regex => {
                heads.insert("Regex");
            }
            SimpleTy::Bool => {
                heads.insert("Bool");
            }
            SimpleTy::Unit => {
                heads.insert("()");
            }
            SimpleTy::List(_) => {
                heads.insert("List");
            }
            SimpleTy::Record(_) | SimpleTy::SkolemRecord(_, _) => {
                heads.insert("Record");
            }
            SimpleTy::Tuple(_) => {
                heads.insert("Tuple");
            }
            SimpleTy::Map(_, _) => {
                heads.insert("Map");
            }
            SimpleTy::Set(_) => {
                heads.insert("Set");
            }
            SimpleTy::Label(_, _) => {
                heads.insert("Label");
            }
            SimpleTy::Named(_, _) => {
                heads.insert("ADT");
            }
            SimpleTy::Function { .. } => {
                heads.insert("Function");
            }
            SimpleTy::EffectHandle { .. } => {
                heads.insert("Effect");
            }
            SimpleTy::ProtocolHandle(_, _) => {
                heads.insert("Protocol");
            }
            SimpleTy::Skolem(_, _) => {
                heads.insert("Abstract");
            }
            SimpleTy::Top | SimpleTy::Bot | SimpleTy::Inter(_) | SimpleTy::EffectTag(_) => {}
        }
    }

    pub(super) fn collect_effect_names(&self, eff_var: VarId) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut visited = HashSet::new();
        self.collect_effects_rec(eff_var, &mut out, &mut visited);
        out
    }

    fn collect_effects_rec(
        &self,
        var: VarId,
        out: &mut BTreeSet<String>,
        visited: &mut HashSet<VarId>,
    ) {
        if !visited.insert(var) {
            return;
        }
        for lb in &self.vars[var.0].lower_bounds {
            match lb {
                SimpleTy::EffectTag(name) => {
                    out.insert(name.clone());
                }
                SimpleTy::Var(other) => self.collect_effects_rec(*other, out, visited),
                _ => {}
            }
        }
    }

    pub(super) fn render_ty(&self, ty: &SimpleTy, polar: bool) -> UnionTy {
        coalesce::coalesce_with_polarity(&self.vars, ty, polar)
    }

    /// Lowers a resolved [`UnionTy`] into an HM [`Ty`] solely for Maranget
    /// pattern-matrix exhaustiveness and redundancy checking.
    pub(super) fn union_ty_to_exhaust_ty(&self, uty: &UnionTy) -> Ty {
        match uty {
            UnionTy::Unit => Ty::Unit,
            UnionTy::Int => Ty::Int,
            UnionTy::Float => Ty::Float,
            UnionTy::Rat => Ty::Rat,
            UnionTy::Bool => Ty::Bool,
            UnionTy::String => Ty::String,
            UnionTy::Bytes => Ty::Bytes,
            UnionTy::FloatArray => Ty::FloatArray,
            UnionTy::Regex => Ty::Regex,
            UnionTy::Tuple(xs) => {
                Ty::Tuple(xs.iter().map(|x| self.union_ty_to_exhaust_ty(x)).collect())
            }
            UnionTy::List(e) => Ty::List(Box::new(self.union_ty_to_exhaust_ty(e))),
            UnionTy::Set(e) => Ty::Set(Box::new(self.union_ty_to_exhaust_ty(e))),
            UnionTy::Map(k, v) => Ty::Map(
                Box::new(self.union_ty_to_exhaust_ty(k)),
                Box::new(self.union_ty_to_exhaust_ty(v)),
            ),
            UnionTy::Record(fs) => {
                let mapped: BTreeMap<String, Ty> = fs
                    .iter()
                    .map(|(k, v)| (k.clone(), self.union_ty_to_exhaust_ty(v)))
                    .collect();
                Ty::Record(FieldRow::from_fields(mapped, None))
            }
            UnionTy::Named(name, args) => Ty::Named(
                name.clone(),
                args.iter()
                    .map(|a| self.union_ty_to_exhaust_ty(a))
                    .collect(),
            ),
            UnionTy::Label(tag, payload) => {
                let mut fields = BTreeMap::new();
                fields.insert(tag.clone(), self.union_ty_to_exhaust_ty(payload));
                Ty::Variant(FieldRow::from_fields(fields, None))
            }
            UnionTy::Union(items) => {
                if !items.is_empty() && items.iter().all(|i| matches!(i, UnionTy::Label(_, _))) {
                    let mut fields = BTreeMap::new();
                    for item in items {
                        if let UnionTy::Label(tag, payload) = item {
                            fields.insert(tag.clone(), self.union_ty_to_exhaust_ty(payload));
                        }
                    }
                    Ty::Variant(FieldRow::from_fields(fields, None))
                } else {
                    Ty::Var(TyVarId(0))
                }
            }
            UnionTy::Rec(_, body) => self.union_ty_to_exhaust_ty(body),
            _ => Ty::Var(TyVarId(0)),
        }
    }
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
        _ => {}
    }
}

/// Walks a coalesced [`UnionTy`] tracking polarity and returns the first
/// positive-position untagged union containing two or more concrete (non-`Var`)
/// incompatible types (`Int | String`, `Int | ()`, etc.), ignoring pure nominal
/// tag sums (`Some Int | None`) and polymorphic single-concrete bounds (`Int | a`)
/// while still inspecting all nested payloads.
fn first_positive_untagged_union(ty: &UnionTy, positive: bool) -> Option<String> {
    match ty {
        UnionTy::Union(items) => {
            if positive {
                let concrete: Vec<&UnionTy> = items
                    .iter()
                    .filter(|m| !matches!(m, UnionTy::Var(_)))
                    .collect();
                if concrete.len() >= 2
                    && !concrete.iter().all(|m| matches!(m, UnionTy::Label(_, _)))
                {
                    return Some(ty.to_string());
                }
            }
            for item in items {
                if let Some(found) = first_positive_untagged_union(item, positive) {
                    return Some(found);
                }
            }
            None
        }
        UnionTy::Inter(items) => {
            for item in items {
                if let Some(found) = first_positive_untagged_union(item, positive) {
                    return Some(found);
                }
            }
            None
        }
        UnionTy::Function(arg, ret, _) => {
            first_positive_untagged_union(arg, !positive)
                .or_else(|| first_positive_untagged_union(ret, positive))
        }
        UnionTy::List(e) | UnionTy::Set(e) => first_positive_untagged_union(e, positive),
        UnionTy::Map(k, v) => first_positive_untagged_union(k, positive)
            .or_else(|| first_positive_untagged_union(v, positive)),
        UnionTy::Tuple(xs) => {
            for x in xs {
                if let Some(found) = first_positive_untagged_union(x, positive) {
                    return Some(found);
                }
            }
            None
        }
        UnionTy::Record(fields) => {
            for v in fields.values() {
                if let Some(found) = first_positive_untagged_union(v, positive) {
                    return Some(found);
                }
            }
            None
        }
        UnionTy::Named(_, args) => {
            for a in args {
                if let Some(found) = first_positive_untagged_union(a, positive) {
                    return Some(found);
                }
            }
            None
        }
        UnionTy::Label(_, payload) => first_positive_untagged_union(payload, positive),
        UnionTy::Rec(_, body) => first_positive_untagged_union(body, positive),
        _ => None,
    }
}
