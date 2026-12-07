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
//! - **Constrained type variables (`Any < Addable < Numeric`)** for overloaded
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
        span::Spanned,
        ty::{EffectRow, EffectTag, FieldRow, InferredType, RowVarId, Scheme, Ty, TyVarId, VarKind},
    },
    compat::*,
    compiler::{hoist::HoistMeta, syntax::Syntax},
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{Base, TypeExpr, SST},
    },
};

mod decls;
mod infer;
mod solve;

use decls::collect_bound_schemes;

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
        _ => {}
    }
}

#[derive(Debug, Clone)]
struct AdtDef {
    name: String,
    params: Vec<SharedSymbol>,
    constructors: BTreeMap<String, Option<Spanned<TypeExpr>>>,
    ctor_order: Vec<String>,
}

#[derive(Debug, Clone)]
enum TypeDef {
    Adt(AdtDef),
    Alias {
        params: Vec<SharedSymbol>,
        target: Spanned<TypeExpr>,
    },
}

#[derive(Debug, Clone)]
struct ProtocolDef {
    name: String,
    methods: Vec<(String, Spanned<TypeExpr>)>,
}

#[derive(Debug, Clone)]
enum TyVarState {
    Unbound { level: usize, kind: VarKind },
    Link(Ty),
}

#[derive(Debug, Clone)]
enum RowVarState {
    UnboundField { level: usize },
    LinkField(FieldRow),
    UnboundEffect { level: usize },
    LinkEffect(EffectRow),
}

/// Hindley-Milner + Rémy row + effect-row type checker and inference engine.
pub struct Unifier {
    ty_vars: Vec<TyVarState>,
    row_vars: Vec<RowVarState>,
    level: usize,
    next_effect_id: u64,
    /// Lexical type environment mapping hoisted `UniqueSymbol`s to polymorphic schemes.
    env: HashMap<UniqueSymbol, Scheme>,
    /// Polymorphic export schemes for statically known `mod { ... }` bindings.
    module_schemes: HashMap<UniqueSymbol, HashMap<String, Scheme>>,
    /// Nested submodule export schemes (`outer.inner`).
    nested_module_schemes: HashMap<UniqueSymbol, HashMap<String, HashMap<String, Scheme>>>,
    /// Active `invoke-restart` capability symbols inside `handle` arms so calls
    /// can be validated against `String | (String, a)` while staying polymorphic.
    invoke_restart_syms: HashSet<UniqueSymbol>,
    /// Symbols explicitly declared mutable with `mut` (never generalized).
    mutable_symbols: HashSet<UniqueSymbol>,
    /// Human-readable source names for diagnostics.
    symbol_names: HashMap<UniqueSymbol, String>,
    /// Scoped type-variable bindings for inline annotations (e.g. `(x: a) -> x: a`).
    ann_var_scopes: Vec<HashMap<SharedSymbol, Ty>>,
    /// Active effect tags in scope keyed by effect name (for `/ Eff` annotations).
    effect_tags_by_name: HashMap<String, EffectTag>,
    /// Named algebraic data types and transparent type aliases declared via `type`.
    type_defs: HashMap<String, TypeDef>,
    /// Reverse index from ADT constructor name (`"Leaf"`) to owning ADT (`"Tree"`).
    ctor_to_adt: HashMap<String, String>,
    /// Guard depth for transparent `type` alias expansion to catch cyclic aliases.
    alias_depth: usize,
    /// Next generative static identity for `protocol Name = { ... }`.
    next_protocol_id: u64,
    /// Declared open protocols keyed by static protocol ID.
    protocols: HashMap<u64, ProtocolDef>,
}

impl Unifier {
    fn new(meta: &HoistMeta) -> Self {
        Unifier {
            ty_vars: Vec::new(),
            row_vars: Vec::new(),
            level: 0,
            next_effect_id: 100,
            env: HashMap::new(),
            module_schemes: HashMap::new(),
            nested_module_schemes: HashMap::new(),
            invoke_restart_syms: HashSet::new(),
            mutable_symbols: meta.mutable_symbols.clone(),
            symbol_names: meta.symbol_names.clone(),
            ann_var_scopes: vec![HashMap::new()],
            effect_tags_by_name: HashMap::new(),
            type_defs: HashMap::new(),
            ctor_to_adt: HashMap::new(),
            alias_depth: 0,
            next_protocol_id: 1,
            protocols: HashMap::new(),
        }
    }

    /// Infers and verifies the static type and residual effect row of a hoisted
    /// [`SST`] program.
    pub fn check(sst: &Spanned<SST>, meta: &HoistMeta) -> Result<InferredType, Syntax> {
        Self::check_with_global_tys(sst, meta, &BTreeMap::new())
    }

    /// Infers and verifies the static type and residual effect row of a hoisted
    /// [`SST`] program with statically typed host globals (from `Host::with_fn`,
    /// `Host::with_value`, `Host::with_user_data`, and `HostModule`).
    pub fn check_with_global_tys(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
        global_tys: &BTreeMap<String, Ty>,
    ) -> Result<InferredType, Syntax> {
        let mut unifier = Unifier::new(meta);

        let root_eff = unifier.fresh_effect_row();
        let target = if !global_tys.is_empty() {
            if let SST::ScopedLambda(outer) = &sst.item {
                let mut param_syms = Vec::new();
                collect_wrapper_param_syms(&outer.arg.item, &mut param_syms);
                for sym in param_syms {
                    if let Some(name) = meta.symbol_names.get(&sym) {
                        if let Some(template_ty) = global_tys.get(name) {
                            // If this global is a HostModule record, register
                            // per-field polymorphic schemes so raw/polymorphic
                            // host methods can be instantiated at multiple types!
                            if let Ty::Record(row) = template_ty {
                                let (fields, tail) = row.flatten();
                                if tail.is_none() {
                                    let mut field_schemes = HashMap::new();
                                    for (fname, fty) in &fields {
                                        let sch = unifier.template_ty_to_scheme(fty);
                                        field_schemes.insert(fname.clone(), sch);
                                    }
                                    unifier.module_schemes.insert(sym, field_schemes);
                                }
                            }
                            let scheme = unifier.template_ty_to_scheme(template_ty);
                            unifier.env.insert(sym, scheme);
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

        unifier.level += 1;
        let ty = unifier.infer(target, &root_eff)?;
        unifier.level -= 1;

        let scheme = unifier.generalize(&ty);
        let resolved_eff = unifier.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        Ok(InferredType { scheme, effects })
    }

    /// Converts a template [`Ty`] produced by [`Inject::ty`](crate::common::Inject::ty)
    /// into a quantified [`Scheme`], refreshing every template type/row variable
    /// into fresh solver variables at `level + 1` and generalizing them.
    fn template_ty_to_scheme(&mut self, template: &Ty) -> Scheme {
        self.level += 1;
        let mut ty_map: HashMap<TyVarId, Ty> = HashMap::new();
        let mut field_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let mut eff_row_map: HashMap<RowVarId, RowVarId> = HashMap::new();
        let instantiated = self.refresh_template_ty(
            template,
            &mut ty_map,
            &mut field_row_map,
            &mut eff_row_map,
        );
        self.level -= 1;
        self.generalize(&instantiated)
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
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::ProtocolHandle { .. } => ty.clone(),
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

    /// Infers the type of every top-level binding in a block along with the
    /// block's final result type. Useful for tooling and prelude verification.
    pub fn check_with_bindings(
        sst: &Spanned<SST>,
        meta: &HoistMeta,
    ) -> Result<(InferredType, HashMap<String, Scheme>), Syntax> {
        let mut unifier = Unifier::new(meta);

        let root_eff = unifier.fresh_effect_row();
        let ty = unifier.infer(sst, &root_eff)?;

        let mut named = HashMap::new();
        if let SST::Base(Base::Block(stmts)) = &sst.item {
            for stmt in stmts {
                match &stmt.item {
                    SST::Base(Base::Assign(pat, _)) => {
                        collect_bound_schemes(pat, &unifier, &mut named);
                    }
                    SST::Base(Base::Effect(sym, name)) => {
                        if let Some(scheme) = unifier.env.get(sym) {
                            named.insert(name.clone(), unifier.resolve_scheme(scheme));
                        }
                    }
                    SST::Base(Base::Protocol(decl)) => {
                        if let Some(scheme) = unifier.env.get(&decl.sym.item) {
                            named.insert(decl.name.clone(), unifier.resolve_scheme(scheme));
                        }
                        for m in &decl.methods {
                            if let Some(scheme) = unifier.env.get(&m.sym.item) {
                                named.insert(m.name.clone(), unifier.resolve_scheme(scheme));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        let scheme = unifier.generalize(&ty);
        let resolved_eff = unifier.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        Ok((InferredType { scheme, effects }, named))
    }

    // -------------------------------------------------------------------------
    // Variable allocation & resolution
    // -------------------------------------------------------------------------

    fn fresh_ty_var(&mut self, kind: VarKind) -> Ty {
        let id = TyVarId(self.ty_vars.len());
        self.ty_vars.push(TyVarState::Unbound {
            level: self.level,
            kind,
        });
        Ty::Var(id)
    }

    fn fresh_field_row(&mut self) -> FieldRow {
        let id = RowVarId(self.row_vars.len());
        self.row_vars
            .push(RowVarState::UnboundField { level: self.level });
        FieldRow::Var(id)
    }

    fn fresh_field_row_var(&mut self) -> RowVarId {
        let id = RowVarId(self.row_vars.len());
        self.row_vars
            .push(RowVarState::UnboundField { level: self.level });
        id
    }

    fn fresh_effect_row(&mut self) -> EffectRow {
        let id = RowVarId(self.row_vars.len());
        self.row_vars
            .push(RowVarState::UnboundEffect { level: self.level });
        EffectRow::Var(id)
    }

    fn fresh_effect_row_var(&mut self) -> RowVarId {
        let id = RowVarId(self.row_vars.len());
        self.row_vars
            .push(RowVarState::UnboundEffect { level: self.level });
        id
    }

    fn fresh_effect_tag(&mut self, name: impl Into<String>) -> EffectTag {
        let id = self.next_effect_id;
        self.next_effect_id += 1;
        EffectTag::user(id, name)
    }

    fn prune_ty(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Var(id) => match &self.ty_vars[id.0] {
                TyVarState::Link(target) => self.prune_ty(target),
                TyVarState::Unbound { .. } => Ty::Var(*id),
            },
            other => other.clone(),
        }
    }

    fn resolve_ty(&self, ty: &Ty) -> Ty {
        match self.prune_ty(ty) {
            Ty::Unit => Ty::Unit,
            Ty::Int => Ty::Int,
            Ty::Float => Ty::Float,
            Ty::Rat => Ty::Rat,
            Ty::Bool => Ty::Bool,
            Ty::String => Ty::String,
            Ty::Bytes => Ty::Bytes,
            Ty::FloatArray => Ty::FloatArray,
            Ty::Var(id) => Ty::Var(id),
            Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(|e| self.resolve_ty(e)).collect()),
            Ty::List(elem) => Ty::List(Box::new(self.resolve_ty(&elem))),
            Ty::Map(k, v) => Ty::Map(Box::new(self.resolve_ty(&k)), Box::new(self.resolve_ty(&v))),
            Ty::Set(elem) => Ty::Set(Box::new(self.resolve_ty(&elem))),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.resolve_ty(&arg)),
                ret: Box::new(self.resolve_ty(&ret)),
                effect: self.resolve_effect_row(&effect),
            },
            Ty::Record(row) => Ty::Record(self.resolve_field_row(&row)),
            Ty::Variant(row) => Ty::Variant(self.resolve_field_row(&row)),
            Ty::Named(name, args) => {
                Ty::Named(name, args.iter().map(|a| self.resolve_ty(a)).collect())
            }
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag,
                arg: Box::new(self.resolve_ty(&arg)),
                ret: Box::new(self.resolve_ty(&ret)),
            },
            Ty::ProtocolHandle { id, name } => Ty::ProtocolHandle { id, name },
        }
    }

    fn resolve_field_row(&self, row: &FieldRow) -> FieldRow {
        let (fields, tail) = self.flatten_field_row(row);
        let resolved_fields = fields
            .into_iter()
            .map(|(k, v)| (k, self.resolve_ty(&v)))
            .collect();
        FieldRow::from_fields(resolved_fields, tail)
    }

    fn resolve_effect_row(&self, row: &EffectRow) -> EffectRow {
        let (tags, tail) = self.flatten_effect_row(row);
        EffectRow::from_tags(tags, tail)
    }

    fn resolve_scheme(&self, scheme: &Scheme) -> Scheme {
        let ty = self.resolve_ty(&scheme.ty);
        let mut ty_vars = Vec::new();
        let mut seen_ty = HashSet::new();
        for &(id, kind) in &scheme.ty_vars {
            if let Ty::Var(resolved_id) = self.prune_ty(&Ty::Var(id)) {
                if seen_ty.insert(resolved_id) {
                    let final_kind = match self.ty_vars[resolved_id.0] {
                        TyVarState::Unbound { kind: k, .. } => k,
                        _ => kind,
                    };
                    ty_vars.push((resolved_id, final_kind));
                }
            }
        }
        // Also collect any remaining unbound constrained vars in `ty` so printing
        // always displays `Num a => ...` / `Add a => ...` accurately.
        let mut free_ty = Vec::new();
        let mut free_row = Vec::new();
        self.collect_unbound_vars(&ty, 0, &mut free_ty, &mut free_row);
        for (id, kind) in free_ty {
            if seen_ty.insert(id) {
                ty_vars.push((id, kind));
            }
        }
        Scheme {
            ty_vars,
            row_vars: scheme.row_vars.clone(),
            ty,
        }
    }

    fn flatten_field_row(&self, row: &FieldRow) -> (BTreeMap<String, Ty>, Option<RowVarId>) {
        let mut fields = BTreeMap::new();
        let mut cur = row.clone();
        loop {
            match cur {
                FieldRow::Empty => return (fields, None),
                FieldRow::Var(id) => match &self.row_vars[id.0] {
                    RowVarState::LinkField(next) => cur = next.clone(),
                    RowVarState::UnboundField { .. } => return (fields, Some(id)),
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
                EffectRow::Empty => return (tags, None),
                EffectRow::Var(id) => match &self.row_vars[id.0] {
                    RowVarState::LinkEffect(next) => cur = next.clone(),
                    RowVarState::UnboundEffect { .. } => return (tags, Some(id)),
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
    ) {
        match self.prune_ty(ty) {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Bytes
            | Ty::FloatArray => {}
            Ty::Var(id) => {
                if let TyVarState::Unbound { level, kind } = self.ty_vars[id.0] {
                    if level > min_level_exclusive && !ty_out.iter().any(|(v, _)| *v == id) {
                        ty_out.push((id, kind));
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.collect_unbound_vars(e, min_level_exclusive, ty_out, row_out);
                }
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.collect_unbound_vars(&elem, min_level_exclusive, ty_out, row_out);
            }
            Ty::Map(k, v) => {
                self.collect_unbound_vars(&k, min_level_exclusive, ty_out, row_out);
                self.collect_unbound_vars(&v, min_level_exclusive, ty_out, row_out);
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_unbound_vars(&arg, min_level_exclusive, ty_out, row_out);
                self.collect_unbound_vars(&ret, min_level_exclusive, ty_out, row_out);
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if let RowVarState::UnboundEffect { level } = self.row_vars[rv.0] {
                        if level > min_level_exclusive && !row_out.contains(&rv) {
                            row_out.push(rv);
                        }
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.collect_unbound_vars(v, min_level_exclusive, ty_out, row_out);
                }
                if let Some(rv) = tail {
                    if let RowVarState::UnboundField { level } = self.row_vars[rv.0] {
                        if level > min_level_exclusive && !row_out.contains(&rv) {
                            row_out.push(rv);
                        }
                    }
                }
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.collect_unbound_vars(a, min_level_exclusive, ty_out, row_out);
                }
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.collect_unbound_vars(&arg, min_level_exclusive, ty_out, row_out);
                self.collect_unbound_vars(&ret, min_level_exclusive, ty_out, row_out);
            }
            Ty::ProtocolHandle { .. } => {}
        }
    }

    fn generalize(&self, ty: &Ty) -> Scheme {
        let mut ty_vars = Vec::new();
        let mut row_vars = Vec::new();
        self.collect_unbound_vars(ty, self.level, &mut ty_vars, &mut row_vars);
        Scheme {
            ty_vars,
            row_vars,
            ty: self.resolve_ty(ty),
        }
    }

    /// Lowers every unbound variable in `ty` to at most `max_level` (used for
    /// monomorphic `mut` bindings and ML Value Restriction).
    fn clamp_levels(&mut self, ty: &Ty, max_level: usize) {
        match self.prune_ty(ty) {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Bytes
            | Ty::FloatArray => {}
            Ty::Var(id) => {
                if let TyVarState::Unbound { level, .. } = &mut self.ty_vars[id.0] {
                    if *level > max_level {
                        *level = max_level;
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.clamp_levels(e, max_level);
                }
            }
            Ty::List(elem) | Ty::Set(elem) => self.clamp_levels(&elem, max_level),
            Ty::Map(k, v) => {
                self.clamp_levels(&k, max_level);
                self.clamp_levels(&v, max_level);
            }
            Ty::Function { arg, ret, effect } => {
                self.clamp_levels(&arg, max_level);
                self.clamp_levels(&ret, max_level);
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if let RowVarState::UnboundEffect { level } = &mut self.row_vars[rv.0] {
                        if *level > max_level {
                            *level = max_level;
                        }
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.clamp_levels(v, max_level);
                }
                if let Some(rv) = tail {
                    if let RowVarState::UnboundField { level } = &mut self.row_vars[rv.0] {
                        if *level > max_level {
                            *level = max_level;
                        }
                    }
                }
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.clamp_levels(a, max_level);
                }
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.clamp_levels(&arg, max_level);
                self.clamp_levels(&ret, max_level);
            }
            Ty::ProtocolHandle { .. } => {}
        }
    }

    fn instantiate(&mut self, scheme: &Scheme) -> Ty {
        if scheme.ty_vars.is_empty() && scheme.row_vars.is_empty() {
            return scheme.ty.clone();
        }
        let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
        for &(id, kind) in &scheme.ty_vars {
            ty_subst.insert(id, self.fresh_ty_var(kind));
        }
        let mut row_subst: HashMap<RowVarId, RowVarId> = HashMap::new();
        for &rv in &scheme.row_vars {
            let fresh = match self.row_vars[rv.0] {
                RowVarState::UnboundField { .. } | RowVarState::LinkField(_) => {
                    self.fresh_field_row_var()
                }
                RowVarState::UnboundEffect { .. } | RowVarState::LinkEffect(_) => {
                    self.fresh_effect_row_var()
                }
            };
            row_subst.insert(rv, fresh);
        }
        self.apply_subst(&scheme.ty, &ty_subst, &row_subst)
    }

    fn apply_subst(
        &self,
        ty: &Ty,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
    ) -> Ty {
        match self.prune_ty(ty) {
            Ty::Unit => Ty::Unit,
            Ty::Int => Ty::Int,
            Ty::Float => Ty::Float,
            Ty::Rat => Ty::Rat,
            Ty::Bool => Ty::Bool,
            Ty::String => Ty::String,
            Ty::Bytes => Ty::Bytes,
            Ty::FloatArray => Ty::FloatArray,
            Ty::Var(id) => ty_subst.get(&id).cloned().unwrap_or(Ty::Var(id)),
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|e| self.apply_subst(e, ty_subst, row_subst))
                    .collect(),
            ),
            Ty::List(elem) => Ty::List(Box::new(self.apply_subst(&elem, ty_subst, row_subst))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.apply_subst(&k, ty_subst, row_subst)),
                Box::new(self.apply_subst(&v, ty_subst, row_subst)),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(self.apply_subst(&elem, ty_subst, row_subst))),
            Ty::Function { arg, ret, effect } => Ty::Function {
                arg: Box::new(self.apply_subst(&arg, ty_subst, row_subst)),
                ret: Box::new(self.apply_subst(&ret, ty_subst, row_subst)),
                effect: self.apply_subst_effect_row(&effect, row_subst),
            },
            Ty::Record(row) => Ty::Record(self.apply_subst_field_row(&row, ty_subst, row_subst)),
            Ty::Variant(row) => Ty::Variant(self.apply_subst_field_row(&row, ty_subst, row_subst)),
            Ty::Named(name, args) => Ty::Named(
                name,
                args.iter()
                    .map(|a| self.apply_subst(a, ty_subst, row_subst))
                    .collect(),
            ),
            Ty::EffectHandle { tag, arg, ret } => Ty::EffectHandle {
                tag,
                arg: Box::new(self.apply_subst(&arg, ty_subst, row_subst)),
                ret: Box::new(self.apply_subst(&ret, ty_subst, row_subst)),
            },
            Ty::ProtocolHandle { id, name } => Ty::ProtocolHandle { id, name },
        }
    }

    fn apply_subst_field_row(
        &self,
        row: &FieldRow,
        ty_subst: &HashMap<TyVarId, Ty>,
        row_subst: &HashMap<RowVarId, RowVarId>,
    ) -> FieldRow {
        let (fields, tail) = self.flatten_field_row(row);
        let mapped_fields = fields
            .into_iter()
            .map(|(k, v)| (k, self.apply_subst(&v, ty_subst, row_subst)))
            .collect();
        let mapped_tail = tail.map(|rv| row_subst.get(&rv).copied().unwrap_or(rv));
        FieldRow::from_fields(mapped_fields, mapped_tail)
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
