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

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::{
    common::{
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
        ty::{EffectRow, EffectTag, FieldRow, InferredType, RowVarId, Scheme, Ty, TyVarId, VarKind},
    },
    compiler::{exhaust, hoist::HoistMeta, syntax::Syntax},
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{
            Base, BinOp, HandleArmMatch, MatchArm, Pattern, ProtocolDecl, ScopedHandle,
            ScopedLambda, ScopedModule, ScopedRestart, TypeDecl, TypeDeclBody, TypeExpr, UnaryOp,
            SST,
        },
    },
};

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
        let mut unifier = Unifier::new(meta);

        let root_eff = unifier.fresh_effect_row();
        unifier.level += 1;
        let ty = unifier.infer(sst, &root_eff)?;
        unifier.level -= 1;

        let scheme = unifier.generalize(&ty);
        let resolved_eff = unifier.resolve_effect_row(&root_eff);
        let (effects, _) = resolved_eff.flatten();

        Ok(InferredType { scheme, effects })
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
            Ty::Bool => Ty::Bool,
            Ty::String => Ty::String,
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
            Ty::Unit | Ty::Int | Ty::Float | Ty::Bool | Ty::String => {}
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
            Ty::Unit | Ty::Int | Ty::Float | Ty::Bool | Ty::String => {}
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
            Ty::Bool => Ty::Bool,
            Ty::String => Ty::String,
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

    // -------------------------------------------------------------------------
    // Unification (Values, Constrained Kinds, Rémy Field Rows, Effect Rows)
    // -------------------------------------------------------------------------

    fn unify(&mut self, t1: &Ty, t2: &Ty, span: &Span) -> Result<(), Syntax> {
        let a = self.prune_ty(t1);
        let b = self.prune_ty(t2);

        match (a, b) {
            (Ty::Unit, Ty::Unit)
            | (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Bool, Ty::Bool)
            | (Ty::String, Ty::String) => Ok(()),

            (Ty::Var(v1), Ty::Var(v2)) if v1 == v2 => Ok(()),
            (Ty::Var(v), other) => self.bind_ty_var(v, other, span),
            (other, Ty::Var(v)) => self.bind_ty_var(v, other, span),

            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: expected {}-element tuple `{}`, found {}-element tuple `{}`",
                            xs.len(),
                            self.resolve_ty(&Ty::Tuple(xs)),
                            ys.len(),
                            self.resolve_ty(&Ty::Tuple(ys))
                        ),
                        span,
                    ));
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }

            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => self.unify(&x, &y, span),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify(&k1, &k2, span)?;
                self.unify(&v1, &v2, span)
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
                self.unify(&a1, &a2, span)?;
                self.unify(&r1, &r2, span)?;
                self.unify_effect_row(&e1, &e2, span)
            }

            (Ty::Record(r1), Ty::Record(r2)) => self.unify_field_row(&r1, &r2, false, span),
            (Ty::Variant(r1), Ty::Variant(r2)) => self.unify_field_row(&r1, &r2, true, span),

            (Ty::Named(n1, a1), Ty::Named(n2, a2)) if n1 == n2 && a1.len() == a2.len() => {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }

            (
                Ty::EffectHandle {
                    tag: tag1,
                    arg: a1,
                    ret: r1,
                },
                Ty::EffectHandle {
                    tag: tag2,
                    arg: a2,
                    ret: r2,
                },
            ) => {
                if tag1 != tag2 {
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: cannot unify effect `{}` with distinct effect `{}`",
                            tag1.name, tag2.name
                        ),
                        span,
                    ));
                }
                self.unify(&a1, &a2, span)?;
                self.unify(&r1, &r2, span)
            }

            // First-class effect handle passed where a function is expected
            // (e.g. `map (Ask, [1, 2, 3])`): unifies arg/ret and adds `tag` to effect row.
            (
                Ty::EffectHandle {
                    tag,
                    arg: ea,
                    ret: er,
                },
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: fe,
                },
            )
            | (
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: fe,
                },
                Ty::EffectHandle {
                    tag,
                    arg: ea,
                    ret: er,
                },
            ) => {
                self.unify(&ea, &fa, span)?;
                self.unify(&er, &fr, span)?;
                self.add_effect_tag(&fe, tag, span)
            }

            // First-class bare label constructor passed where a function is
            // expected (e.g. `map (Some, [1, 2, 3])`): a single unit-payload
            // open label `[Tag () | r]` acts as `a -> [Tag a | r']`.
            (
                Ty::Variant(row),
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: _,
                },
            )
            | (
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: _,
                },
                Ty::Variant(row),
            ) if self.is_bare_label_ctor(&row) => {
                let (fields, _) = self.flatten_field_row(&row);
                let tag = fields.into_keys().next().unwrap();
                let open_tail = self.fresh_field_row();
                let constructed = Ty::Variant(FieldRow::Extend {
                    label: tag,
                    ty: fa,
                    tail: Box::new(open_tail),
                });
                self.unify(&constructed, &fr, span)
            }

            (
                Ty::ProtocolHandle { id: id1, .. },
                Ty::ProtocolHandle { id: id2, .. },
            ) if id1 == id2 => Ok(()),

            (left, right) => Err(Syntax::error(
                &format!(
                    "Type mismatch: cannot unify `{}` with `{}`",
                    self.resolve_ty(&left),
                    self.resolve_ty(&right)
                ),
                span,
            )),
        }
    }

    fn is_bare_label_ctor(&self, row: &FieldRow) -> bool {
        let (fields, tail) = self.flatten_field_row(row);
        tail.is_some()
            && fields.len() == 1
            && matches!(self.prune_ty(fields.values().next().unwrap()), Ty::Unit)
    }

    fn bind_ty_var(&mut self, var: TyVarId, target: Ty, span: &Span) -> Result<(), Syntax> {
        let (var_level, var_kind) = match self.ty_vars[var.0] {
            TyVarState::Unbound { level, kind } => (level, kind),
            TyVarState::Link(_) => unreachable!("prune_ty returned a linked var"),
        };

        if let Ty::Var(other) = target {
            if other == var {
                return Ok(());
            }
            let (other_level, other_kind) = match self.ty_vars[other.0] {
                TyVarState::Unbound { level, kind } => (level, kind),
                TyVarState::Link(_) => unreachable!(),
            };
            let joined_kind = var_kind.join(other_kind);
            let min_level = var_level.min(other_level);
            self.ty_vars[other.0] = TyVarState::Unbound {
                level: min_level,
                kind: joined_kind,
            };
            self.ty_vars[var.0] = TyVarState::Link(Ty::Var(other));
            return Ok(());
        }

        // Validate constraint kind (`Addable` / `Numeric`) against concrete type.
        match var_kind {
            VarKind::Any => {}
            VarKind::Numeric => match &target {
                Ty::Int | Ty::Float => {}
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Type `{}` does not support numeric operations (expected `Int` or `Float`)",
                            self.resolve_ty(other)
                        ),
                        span,
                    ))
                }
            },
            VarKind::Addable => match &target {
                Ty::Int | Ty::Float | Ty::String | Ty::List(_) => {}
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Type `{}` does not support `+` (expected `Int`, `Float`, `String`, or `[a]`)",
                            self.resolve_ty(other)
                        ),
                        span,
                    ))
                }
            },
        }

        self.occurs_and_adjust_ty(var, var_level, &target, span)?;
        self.ty_vars[var.0] = TyVarState::Link(target);
        Ok(())
    }

    fn occurs_and_adjust_ty(
        &mut self,
        target_var: TyVarId,
        target_level: usize,
        ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        match self.prune_ty(ty) {
            Ty::Unit | Ty::Int | Ty::Float | Ty::Bool | Ty::String => Ok(()),
            Ty::Var(id) => {
                if id == target_var {
                    return Err(Syntax::error(
                        "Infinite type detected during unification (occurs check failed)",
                        span,
                    ));
                }
                if let TyVarState::Unbound { level, .. } = &mut self.ty_vars[id.0] {
                    if *level > target_level {
                        *level = target_level;
                    }
                }
                Ok(())
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.occurs_and_adjust_ty(target_var, target_level, e, span)?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.occurs_and_adjust_ty(target_var, target_level, &elem, span)
            }
            Ty::Map(k, v) => {
                self.occurs_and_adjust_ty(target_var, target_level, &k, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &v, span)
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_and_adjust_ty(target_var, target_level, &arg, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &ret, span)?;
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if let RowVarState::UnboundEffect { level } = &mut self.row_vars[rv.0] {
                        if *level > target_level {
                            *level = target_level;
                        }
                    }
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.occurs_and_adjust_ty(target_var, target_level, v, span)?;
                }
                if let Some(rv) = tail {
                    if let RowVarState::UnboundField { level } = &mut self.row_vars[rv.0] {
                        if *level > target_level {
                            *level = target_level;
                        }
                    }
                }
                Ok(())
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.occurs_and_adjust_ty(target_var, target_level, a, span)?;
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.occurs_and_adjust_ty(target_var, target_level, &arg, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &ret, span)
            }
            Ty::ProtocolHandle { .. } => Ok(()),
        }
    }

    fn occurs_row_in_ty(
        &mut self,
        target_row: RowVarId,
        target_level: usize,
        ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        match self.prune_ty(ty) {
            Ty::Unit | Ty::Int | Ty::Float | Ty::Bool | Ty::String => Ok(()),
            Ty::Var(id) => {
                if let TyVarState::Unbound { level, .. } = &mut self.ty_vars[id.0] {
                    if *level > target_level {
                        *level = target_level;
                    }
                }
                Ok(())
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.occurs_row_in_ty(target_row, target_level, e, span)?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.occurs_row_in_ty(target_row, target_level, &elem, span)
            }
            Ty::Map(k, v) => {
                self.occurs_row_in_ty(target_row, target_level, &k, span)?;
                self.occurs_row_in_ty(target_row, target_level, &v, span)
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_row_in_ty(target_row, target_level, &arg, span)?;
                self.occurs_row_in_ty(target_row, target_level, &ret, span)?;
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if rv == target_row {
                        return Err(Syntax::error(
                            "Infinite effect row cycle detected during unification",
                            span,
                        ));
                    }
                    if let RowVarState::UnboundEffect { level } = &mut self.row_vars[rv.0] {
                        if *level > target_level {
                            *level = target_level;
                        }
                    }
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                if let Some(rv) = tail {
                    if rv == target_row {
                        return Err(Syntax::error(
                            "Infinite row type cycle detected during unification",
                            span,
                        ));
                    }
                    if let RowVarState::UnboundField { level } = &mut self.row_vars[rv.0] {
                        if *level > target_level {
                            *level = target_level;
                        }
                    }
                }
                for v in fields.values() {
                    self.occurs_row_in_ty(target_row, target_level, v, span)?;
                }
                Ok(())
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.occurs_row_in_ty(target_row, target_level, a, span)?;
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.occurs_row_in_ty(target_row, target_level, &arg, span)?;
                self.occurs_row_in_ty(target_row, target_level, &ret, span)
            }
            Ty::ProtocolHandle { .. } => Ok(()),
        }
    }

    fn row_level(&self, rv: RowVarId) -> usize {
        match self.row_vars[rv.0] {
            RowVarState::UnboundField { level } | RowVarState::UnboundEffect { level } => level,
            _ => unreachable!("row_level called on linked row var"),
        }
    }

    /// Rémy row unification for both structural records (`is_variant = false`)
    /// and open nominal variants (`is_variant = true`).
    fn unify_field_row(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        is_variant: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (fields1, tail1) = self.flatten_field_row(r1);
        let (fields2, tail2) = self.flatten_field_row(r2);

        // 1. Unify all shared labels.
        for (k, ty1) in &fields1 {
            if let Some(ty2) = fields2.get(k) {
                self.unify(ty1, ty2, span)?;
            }
        }

        // 2. Compute asymmetric remainders.
        let mut only1 = BTreeMap::new();
        for (k, v) in fields1 {
            if !fields2.contains_key(&k) {
                only1.insert(k, v);
            }
        }
        let mut only2 = BTreeMap::new();
        for (k, v) in fields2 {
            if !only1.contains_key(&k) {
                // Keep labels that weren't in `fields1`.
                only2.insert(k, v);
            }
        }
        // Recompute `only2` strictly against original `r1` keys.
        let (orig_fields1, _) = self.flatten_field_row(r1);
        only2.retain(|k, _| !orig_fields1.contains_key(k));

        // Refresh tails in case unifying shared field types linked them!
        let (_, tail1) = match tail1 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        let (_, tail2) = match tail2 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };

        let missing_err = |missing: &BTreeMap<String, Ty>| -> Syntax {
            let names: Vec<&str> = missing.keys().map(String::as_str).collect();
            if is_variant {
                Syntax::error(
                    &format!(
                        "Unhandled variant label(s): {} (add a matching arm or wildcard `_`)",
                        names.join(", ")
                    ),
                    span,
                )
            } else {
                Syntax::error(
                    &format!("Record is missing required field(s): {}", names.join(", ")),
                    span,
                )
            }
        };

        match (only1.is_empty(), only2.is_empty()) {
            (true, true) => match (tail1, tail2) {
                (None, None) => Ok(()),
                (Some(v1), Some(v2)) if v1 == v2 => Ok(()),
                (Some(v1), Some(v2)) => {
                    let min_lvl = self.row_level(v1).min(self.row_level(v2));
                    self.row_vars[v2.0] = RowVarState::UnboundField { level: min_lvl };
                    self.row_vars[v1.0] = RowVarState::LinkField(FieldRow::Var(v2));
                    Ok(())
                }
                (Some(v), None) | (None, Some(v)) => {
                    self.row_vars[v.0] = RowVarState::LinkField(FieldRow::Empty);
                    Ok(())
                }
            },
            (false, true) => {
                let Some(v2) = tail2 else {
                    return Err(missing_err(&only1));
                };
                if tail1 == Some(v2) {
                    return Err(Syntax::error("Infinite row cycle detected", span));
                }
                let lvl2 = self.row_level(v2);
                for ty in only1.values() {
                    self.occurs_row_in_ty(v2, lvl2, ty, span)?;
                }
                if let Some(v1) = tail1 {
                    let min_lvl = self.row_level(v1).min(lvl2);
                    self.row_vars[v1.0] = RowVarState::UnboundField { level: min_lvl };
                }
                self.row_vars[v2.0] = RowVarState::LinkField(FieldRow::from_fields(only1, tail1));
                Ok(())
            }
            (true, false) => {
                let Some(v1) = tail1 else {
                    return Err(missing_err(&only2));
                };
                if tail2 == Some(v1) {
                    return Err(Syntax::error("Infinite row cycle detected", span));
                }
                let lvl1 = self.row_level(v1);
                for ty in only2.values() {
                    self.occurs_row_in_ty(v1, lvl1, ty, span)?;
                }
                if let Some(v2) = tail2 {
                    let min_lvl = self.row_level(v2).min(lvl1);
                    self.row_vars[v2.0] = RowVarState::UnboundField { level: min_lvl };
                }
                self.row_vars[v1.0] = RowVarState::LinkField(FieldRow::from_fields(only2, tail2));
                Ok(())
            }
            (false, false) => {
                let Some(v1) = tail1 else {
                    return Err(missing_err(&only2));
                };
                let Some(v2) = tail2 else {
                    return Err(missing_err(&only1));
                };
                if v1 == v2 {
                    return Err(Syntax::error("Infinite row cycle detected", span));
                }
                let lvl1 = self.row_level(v1);
                let lvl2 = self.row_level(v2);
                for ty in only2.values() {
                    self.occurs_row_in_ty(v1, lvl1, ty, span)?;
                }
                for ty in only1.values() {
                    self.occurs_row_in_ty(v2, lvl2, ty, span)?;
                }
                let fresh_id = RowVarId(self.row_vars.len());
                self.row_vars.push(RowVarState::UnboundField {
                    level: lvl1.min(lvl2),
                });
                self.row_vars[v1.0] =
                    RowVarState::LinkField(FieldRow::from_fields(only2, Some(fresh_id)));
                self.row_vars[v2.0] =
                    RowVarState::LinkField(FieldRow::from_fields(only1, Some(fresh_id)));
                Ok(())
            }
        }
    }

    /// Extensible set-based effect row unification (Koka / Leijen style).
    fn unify_effect_row(
        &mut self,
        r1: &EffectRow,
        r2: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags1, tail1) = self.flatten_effect_row(r1);
        let (tags2, tail2) = self.flatten_effect_row(r2);

        let only1: BTreeSet<EffectTag> = tags1.difference(&tags2).cloned().collect();
        let only2: BTreeSet<EffectTag> = tags2.difference(&tags1).cloned().collect();

        let eff_err = |missing: &BTreeSet<EffectTag>| -> Syntax {
            let names: Vec<&str> = missing.iter().map(|t| t.name.as_str()).collect();
            Syntax::error(
                &format!("Effect mismatch: unhandled effect(s) `<{}>`", names.join(", ")),
                span,
            )
        };

        match (only1.is_empty(), only2.is_empty()) {
            (true, true) => match (tail1, tail2) {
                (None, None) => Ok(()),
                (Some(v1), Some(v2)) if v1 == v2 => Ok(()),
                (Some(v1), Some(v2)) => {
                    let min_lvl = self.row_level(v1).min(self.row_level(v2));
                    self.row_vars[v2.0] = RowVarState::UnboundEffect { level: min_lvl };
                    self.row_vars[v1.0] = RowVarState::LinkEffect(EffectRow::Var(v2));
                    Ok(())
                }
                (Some(v), None) | (None, Some(v)) => {
                    self.row_vars[v.0] = RowVarState::LinkEffect(EffectRow::Empty);
                    Ok(())
                }
            },
            (false, true) => {
                let Some(v2) = tail2 else {
                    return Err(eff_err(&only1));
                };
                if tail1 == Some(v2) {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                if let Some(v1) = tail1 {
                    let min_lvl = self.row_level(v1).min(self.row_level(v2));
                    self.row_vars[v1.0] = RowVarState::UnboundEffect { level: min_lvl };
                }
                self.row_vars[v2.0] = RowVarState::LinkEffect(EffectRow::from_tags(only1, tail1));
                Ok(())
            }
            (true, false) => {
                let Some(v1) = tail1 else {
                    return Err(eff_err(&only2));
                };
                if tail2 == Some(v1) {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                if let Some(v2) = tail2 {
                    let min_lvl = self.row_level(v2).min(self.row_level(v1));
                    self.row_vars[v2.0] = RowVarState::UnboundEffect { level: min_lvl };
                }
                self.row_vars[v1.0] = RowVarState::LinkEffect(EffectRow::from_tags(only2, tail2));
                Ok(())
            }
            (false, false) => {
                let Some(v1) = tail1 else {
                    return Err(eff_err(&only2));
                };
                let Some(v2) = tail2 else {
                    return Err(eff_err(&only1));
                };
                if v1 == v2 {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                let fresh_id = RowVarId(self.row_vars.len());
                let min_lvl = self.row_level(v1).min(self.row_level(v2));
                self.row_vars
                    .push(RowVarState::UnboundEffect { level: min_lvl });
                self.row_vars[v1.0] =
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, Some(fresh_id)));
                self.row_vars[v2.0] =
                    RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id)));
                Ok(())
            }
        }
    }

    /// Constrains `eff_row` to include `tag` (if not already present).
    fn add_effect_tag(
        &mut self,
        eff_row: &EffectRow,
        tag: EffectTag,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags, _) = self.flatten_effect_row(eff_row);
        if tags.contains(&tag) {
            return Ok(());
        }
        let tail = self.fresh_effect_row();
        let required = EffectRow::Extend {
            tag,
            tail: Box::new(tail),
        };
        self.unify_effect_row(eff_row, &required, span)
    }

    // -------------------------------------------------------------------------
    // Expression & Pattern Type Inference
    // -------------------------------------------------------------------------

    fn infer(&mut self, sst: &Spanned<SST>, eff: &EffectRow) -> Result<Ty, Syntax> {
        let span = &sst.span;
        match &sst.item {
            SST::Base(base) => match base {
                Base::Wildcard => Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    span,
                )),

                Base::Lit(lit) => Ok(match lit {
                    Lit::Unit => Ty::Unit,
                    Lit::Integer(_) => Ty::Int,
                    Lit::Float(_) => Ty::Float,
                    Lit::Boolean(_) => Ty::Bool,
                    Lit::String(_) => Ty::String,
                    Lit::Label(_, _) => self.fresh_ty_var(VarKind::Any),
                }),

                Base::Symbol(sym) => {
                    let scheme = self.env.get(sym).cloned().ok_or_else(|| {
                        let name = self
                            .symbol_names
                            .get(sym)
                            .map(String::as_str)
                            .unwrap_or("symbol");
                        Syntax::error(
                            &format!("Unbound variable `{}` during type inference", name),
                            span,
                        )
                    })?;
                    Ok(self.instantiate(&scheme))
                }

                // In hoisted SST, bound labels (such as `effect Write`) have
                // already been lowered to `Base::Symbol(unique)`, so any
                // remaining `Base::Label(_, name)` is either a declared ADT
                // constructor or an unbound open nominal tag.
                Base::Label(_, name) => {
                    if let Some((payload_ty, adt_ty, is_nullary)) =
                        self.instantiate_adt_ctor(name)?
                    {
                        if is_nullary {
                            return Ok(adt_ty);
                        } else {
                            let fn_eff = self.fresh_effect_row();
                            return Ok(Ty::Function {
                                arg: Box::new(payload_ty),
                                ret: Box::new(adt_ty),
                                effect: fn_eff,
                            });
                        }
                    }
                    let tail = self.fresh_field_row();
                    Ok(Ty::Variant(FieldRow::Extend {
                        label: name.clone(),
                        ty: Box::new(Ty::Unit),
                        tail: Box::new(tail),
                    }))
                }

                Base::Tuple(elems) => {
                    let mut tys = Vec::with_capacity(elems.len());
                    for elem in elems {
                        tys.push(self.infer(elem, eff)?);
                    }
                    Ok(Ty::Tuple(tys))
                }

                Base::List(items) => {
                    let elem_ty = self.fresh_ty_var(VarKind::Any);
                    for item in items {
                        let item_ty = self.infer(item, eff)?;
                        self.unify(&elem_ty, &item_ty, &item.span)?;
                    }
                    Ok(Ty::List(Box::new(elem_ty)))
                }

                Base::Record(fields) => {
                    let mut map = BTreeMap::new();
                    for (name, val) in fields {
                        let val_ty = self.infer(val, eff)?;
                        map.insert(name.clone(), val_ty);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(map, None)))
                }

                Base::RecordUpdate(base, fields) => {
                    let base_ty = self.infer(base, eff)?;
                    let open_row = self.fresh_field_row();
                    self.unify(&base_ty, &Ty::Record(open_row), &base.span)?;

                    let mut updated_vals = Vec::with_capacity(fields.len());
                    for (name, val) in fields {
                        updated_vals.push((name.clone(), self.infer(val, eff)?));
                    }

                    let (mut result_fields, tail) = match self.prune_ty(&base_ty) {
                        Ty::Record(row) => self.flatten_field_row(&row),
                        _ => (BTreeMap::new(), Some(self.fresh_field_row_var())),
                    };
                    // For open record parameters (`{ ..rec, k: v }`), split any
                    // updated key not yet observed on `base` out of its row tail
                    // so Rémy row disjointness is preserved and `a -> a` updates
                    // never form a self-referential row cycle. Closed records
                    // (`tail == None`) may freely extend with new fields.
                    let out_tail = if let Some(base_tail) = tail {
                        let mut extra_on_base = BTreeMap::new();
                        for (name, _) in &updated_vals {
                            if !result_fields.contains_key(name) {
                                extra_on_base
                                    .insert(name.clone(), self.fresh_ty_var(VarKind::Any));
                            }
                        }
                        if extra_on_base.is_empty() {
                            Some(base_tail)
                        } else {
                            let rest_tail = self.fresh_field_row_var();
                            let min_lvl = self.row_level(base_tail);
                            self.row_vars[rest_tail.0] =
                                RowVarState::UnboundField { level: min_lvl };
                            self.row_vars[base_tail.0] = RowVarState::LinkField(
                                FieldRow::from_fields(extra_on_base, Some(rest_tail)),
                            );
                            Some(rest_tail)
                        }
                    } else {
                        None
                    };
                    for (name, val_ty) in updated_vals {
                        result_fields.insert(name, val_ty);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(result_fields, out_tail)))
                }

                Base::Field(rec, field) => {
                    // Preserve polymorphic schemes when projecting directly from
                    // a statically known module (e.g. `m.id 1`, `m.id "hi"`).
                    if let Some(scheme) = self.lookup_module_field_scheme(rec, field) {
                        return Ok(self.instantiate(&scheme));
                    }
                    let rec_ty = self.infer(rec, eff)?;
                    let field_ty = self.fresh_ty_var(VarKind::Any);
                    let tail = self.fresh_field_row();
                    let expected = Ty::Record(FieldRow::Extend {
                        label: field.clone(),
                        ty: Box::new(field_ty.clone()),
                        tail: Box::new(tail),
                    });
                    self.unify(&rec_ty, &expected, span)?;
                    Ok(field_ty)
                }

                Base::Block(stmts) => self.infer_block(stmts, eff),

                Base::Assign(pat, expr) => {
                    self.infer_assign(pat, expr, eff)?;
                    Ok(Ty::Unit)
                }

                Base::DeclareMut(_, _) | Base::MutAssign(_, _) => {
                    unreachable!("DeclareMut and MutAssign are lowered to Assign during hoisting")
                }

                Base::Effect(sym, name) => {
                    let tag = self.fresh_effect_tag(name.clone());
                    self.effect_tags_by_name.insert(name.clone(), tag.clone());
                    let arg = self.fresh_ty_var(VarKind::Any);
                    let ret = self.fresh_ty_var(VarKind::Any);
                    let eff_ty = Ty::EffectHandle {
                        tag,
                        arg: Box::new(arg),
                        ret: Box::new(ret),
                    };
                    self.env.insert(*sym, Scheme::mono(eff_ty));
                    Ok(Ty::Unit)
                }

                Base::Builtin(b) => Ok(self.infer_builtin(*b)),

                Base::TypeDecl(td) => {
                    self.register_type_decl(td, span)?;
                    self.validate_type_decl(td, span)?;
                    Ok(Ty::Unit)
                }

                Base::Protocol(decl) => {
                    self.infer_protocol(decl)?;
                    Ok(Ty::Unit)
                }

                Base::Extend {
                    target,
                    target_span,
                    protocol,
                    methods,
                } => {
                    self.infer_extend(target, target_span, protocol, methods, eff, span)?;
                    Ok(Ty::Unit)
                }

                Base::TypeAscribe(expr, ty_expr) => {
                    let expr_ty = self.infer(expr, eff)?;
                    let ann_ty = self.resolve_type_expr(ty_expr)?;
                    self.unify(&expr_ty, &ann_ty, &ty_expr.span)?;
                    Ok(ann_ty)
                }

                Base::Raise(expr) => {
                    let _ = self.infer(expr, eff)?;
                    self.add_effect_tag(eff, EffectTag::condition(), span)?;
                    Ok(self.fresh_ty_var(VarKind::Any))
                }

                Base::Warn(expr) => {
                    let _ = self.infer(expr, eff)?;
                    self.add_effect_tag(eff, EffectTag::warning(), span)?;
                    Ok(Ty::Unit)
                }

                Base::Call(fun, arg) => self.infer_call(fun, arg, eff, span),

                Base::BinOp(op, left, right) => self.infer_binop(*op, left, right, eff, span),

                Base::UnaryOp(UnaryOp::Neg, operand) => {
                    let op_ty = self.infer(operand, eff)?;
                    let num = self.fresh_ty_var(VarKind::Numeric);
                    self.unify(&op_ty, &num, span)?;
                    Ok(num)
                }

                Base::If(cond, then_b, else_b) => {
                    let cond_ty = self.infer(cond, eff)?;
                    self.unify(&cond_ty, &Ty::Bool, &cond.span)?;
                    let then_ty = self.infer(then_b, eff)?;
                    let else_ty = self.infer(else_b, eff)?;
                    self.unify(&then_ty, &else_ty, span)?;
                    Ok(then_ty)
                }

                Base::Match(scrutinee, arms) => self.infer_match(scrutinee, arms, eff, span),

                Base::Module(_)
                | Base::Use(_)
                | Base::Handle { .. }
                | Base::Restart { .. }
                | Base::Defer(_) => {
                    unreachable!("Lowered during hoisting before unification")
                }
            },

            SST::ScopedLambda(sl) => self.infer_lambda(sl),
            SST::ScopedModule(sm) => self.infer_module(sm, eff),
            SST::ScopedHandle(sh) => self.infer_handle(sh, eff, span),
            SST::ScopedRestart(sr) => self.infer_restart(sr, eff),
            SST::ScopedDefer(sl) => {
                let _ = self.infer(&sl.body, eff)?;
                Ok(Ty::Unit)
            }
        }
    }

    fn lookup_module_field_scheme(&self, rec: &Spanned<SST>, field: &str) -> Option<Scheme> {
        match &rec.item {
            SST::Base(Base::Symbol(sym)) => {
                self.module_schemes.get(sym)?.get(field).cloned()
            }
            SST::Base(Base::Field(outer, seg)) => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.nested_module_schemes
                        .get(sym)?
                        .get(seg)?
                        .get(field)
                        .cloned()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn infer_block(&mut self, stmts: &[Spanned<SST>], eff: &EffectRow) -> Result<Ty, Syntax> {
        if stmts.is_empty() {
            return Ok(Ty::Unit);
        }

        // Pre-register all `type` declarations in this block so mutually
        // recursive ADTs and forward type references resolve cleanly.
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.register_type_decl(td, &stmt.span)?;
            }
        }
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.validate_type_decl(td, &stmt.span)?;
            }
        }

        // Pre-bind any forward-referenced top-level symbols in this block (such
        // as mutually recursive `even`/`odd` functions) at `level + 1` so they
        // can reference each other and still generalize cleanly together.
        let mut defined_at: HashMap<UniqueSymbol, usize> = HashMap::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            if let SST::Base(Base::Assign(pat, _)) = &stmt.item {
                if let Pattern::Symbol(sym) = pat.item {
                    defined_at.entry(sym).or_insert(idx);
                }
            }
        }

        let mut forward_syms: HashSet<UniqueSymbol> = HashSet::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            let mut refs = HashSet::new();
            collect_sst_refs(stmt, &mut refs);
            for r in refs {
                if let Some(&def_idx) = defined_at.get(&r) {
                    if idx < def_idx {
                        forward_syms.insert(r);
                    }
                }
            }
        }

        let mut forward_group_active = false;
        let mut forward_pending_gen: Vec<(UniqueSymbol, Ty)> = Vec::new();
        let mut remaining_forward_defs = forward_syms.len();

        if !forward_syms.is_empty() {
            forward_group_active = true;
            self.level += 1;
            for &sym in &forward_syms {
                let placeholder = self.fresh_ty_var(VarKind::Any);
                self.env.insert(sym, Scheme::mono(placeholder));
            }
        }

        let mut last_ty = Ty::Unit;
        for stmt in stmts {
            if forward_group_active {
                if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                    if let Pattern::Symbol(sym) = pat.item {
                        if forward_syms.contains(&sym) {
                            let existing = self.env[&sym].ty.clone();
                            let rhs_ty = self.infer(expr, eff)?;
                            self.unify(&existing, &rhs_ty, &stmt.span)?;
                            if is_non_expansive(expr) && !self.mutable_symbols.contains(&sym) {
                                forward_pending_gen.push((sym, existing));
                            } else {
                                self.clamp_levels(&existing, self.level - 1);
                            }
                            remaining_forward_defs -= 1;
                            if remaining_forward_defs == 0 {
                                self.level -= 1;
                                forward_group_active = false;
                                for (gsym, gty) in forward_pending_gen.drain(..) {
                                    let scheme = self.generalize(&gty);
                                    self.env.insert(gsym, scheme);
                                }
                            }
                            last_ty = Ty::Unit;
                            continue;
                        }
                    }
                }
            }

            last_ty = self.infer(stmt, eff)?;
        }

        if forward_group_active {
            self.level -= 1;
        }

        Ok(last_ty)
    }

    fn infer_assign(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        // Special case: `use m.{a, b}` lowered to `Pattern::Record` over a
        // statically known module preserves each exported symbol's polymorphic
        // `Scheme`!
        if let Pattern::Record(ref field_pats) = pat.item {
            let mod_map = match &expr.item {
                SST::Base(Base::Symbol(sym)) => self.module_schemes.get(sym).cloned(),
                SST::Base(Base::Field(outer, seg)) => {
                    if let SST::Base(Base::Symbol(sym)) = &outer.item {
                        self.nested_module_schemes
                            .get(sym)
                            .and_then(|m| m.get(seg))
                            .cloned()
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(schemes) = mod_map {
                let mut all_symbol_pats = true;
                for (field, sub_pat) in field_pats {
                    if !matches!(sub_pat.item, Pattern::Symbol(_)) || !schemes.contains_key(field) {
                        all_symbol_pats = false;
                        break;
                    }
                }
                if all_symbol_pats {
                    for (field, sub_pat) in field_pats {
                        if let Pattern::Symbol(local_sym) = sub_pat.item {
                            let scheme = schemes[field].clone();
                            self.env.insert(local_sym, scheme);
                            // Also propagate nested submodule exports if imported!
                            if let SST::Base(Base::Symbol(parent_sym)) = &expr.item {
                                if let Some(sub_mod) = self
                                    .nested_module_schemes
                                    .get(parent_sym)
                                    .and_then(|m| m.get(field))
                                    .cloned()
                                {
                                    self.module_schemes.insert(local_sym, sub_mod);
                                }
                            }
                        }
                    }
                    return Ok(());
                }
            }
        }

        // Case 1: Single symbol binding (`x = expr`, `x: T = expr`, `mut x = expr`, or `x := expr`).
        let single_sym_and_ann: Option<(UniqueSymbol, Option<&Spanned<TypeExpr>>)> = match &pat.item
        {
            Pattern::Symbol(sym) => Some((*sym, None)),
            Pattern::Typed(inner, ty_ann) => match &inner.item {
                Pattern::Symbol(sym) => Some((*sym, Some(ty_ann))),
                _ => None,
            },
            _ => None,
        };
        if let Some((sym, ty_ann)) = single_sym_and_ann {
            // Re-assignment of an existing `mut` variable (`x := expr`).
            if let Some(existing) = self.env.get(&sym).cloned() {
                let rhs_ty = self.infer(expr, eff)?;
                if let Some(ann) = ty_ann {
                    let ann_ty = self.resolve_type_expr(ann)?;
                    self.unify(&rhs_ty, &ann_ty, &ann.span)?;
                }
                self.unify(&existing.ty, &rhs_ty, &pat.span)?;
                return Ok(());
            }

            let is_mut = self.mutable_symbols.contains(&sym);
            let non_exp = !is_mut && is_non_expansive(expr);

            // Check for direct self-recursion (`f = pat -> ... f ...`).
            let mut rhs_refs = HashSet::new();
            collect_sst_refs(expr, &mut rhs_refs);
            let is_self_rec = rhs_refs.contains(&sym);

            if non_exp {
                self.level += 1;
            }
            self.ann_var_scopes.push(HashMap::new());
            let ann_ty = match ty_ann {
                Some(ann) => Some(self.resolve_type_expr(ann)?),
                None => None,
            };
            let placeholder = if is_self_rec {
                let v = ann_ty
                    .clone()
                    .unwrap_or_else(|| self.fresh_ty_var(VarKind::Any));
                self.env.insert(sym, Scheme::mono(v.clone()));
                Some(v)
            } else {
                None
            };

            // Track static module polymorphic export schemes when `m = mod { ... }`.
            let (rhs_ty, mod_exports, nested_exports) = match &expr.item {
                SST::ScopedModule(sm) => {
                    let (ty, exports, nested) = self.infer_module_detailed(sm, eff)?;
                    (ty, Some(exports), Some(nested))
                }
                SST::Base(Base::Symbol(other)) => {
                    let ty = self.infer(expr, eff)?;
                    let ex = self.module_schemes.get(other).cloned();
                    let nx = self.nested_module_schemes.get(other).cloned();
                    (ty, ex, nx)
                }
                _ => (self.infer(expr, eff)?, None, None),
            };
            self.ann_var_scopes.pop();

            if let Some(ann) = ann_ty {
                self.unify(&rhs_ty, &ann, &ty_ann.unwrap().span)?;
            }
            if let Some(p) = placeholder {
                self.unify(&p, &rhs_ty, &pat.span)?;
            }

            if non_exp {
                self.level -= 1;
                let scheme = self.generalize(&rhs_ty);
                self.env.insert(sym, scheme);
            } else {
                self.clamp_levels(&rhs_ty, self.level);
                self.env.insert(sym, Scheme::mono(rhs_ty));
            }

            if let Some(exports) = mod_exports {
                self.module_schemes.insert(sym, exports);
            }
            if let Some(nested) = nested_exports {
                if !nested.is_empty() {
                    self.nested_module_schemes.insert(sym, nested);
                }
            }
            return Ok(());
        }

        // Case 2: Compound pattern destructuring (`(a, b) = expr`, `[h, ..t] = xs`, etc.).
        let non_exp = is_non_expansive(expr) && !pattern_has_mut(&pat.item, &self.mutable_symbols);
        if non_exp {
            self.level += 1;
        }
        let rhs_ty = self.infer(expr, eff)?;
        let mut bound = Vec::new();
        self.bind_pattern(pat, &rhs_ty, &mut bound, false)?;
        if non_exp {
            self.level -= 1;
            for (sym, ty) in bound {
                let scheme = self.generalize(&ty);
                self.env.insert(sym, scheme);
            }
        } else {
            for (sym, ty) in bound {
                self.clamp_levels(&ty, self.level);
                if let Some(existing) = self.env.get(&sym).cloned() {
                    self.unify(&existing.ty, &ty, &pat.span)?;
                } else {
                    self.env.insert(sym, Scheme::mono(ty));
                }
            }
        }
        Ok(())
    }

    fn infer_lambda(&mut self, sl: &ScopedLambda<Spanned<SST>>) -> Result<Ty, Syntax> {
        self.ann_var_scopes.push(HashMap::new());
        let arg_ty = self.fresh_ty_var(VarKind::Any);
        let mut bound = Vec::new();
        let bind_res = self.bind_pattern(&sl.arg, &arg_ty, &mut bound, false);
        if let Err(err) = bind_res {
            self.ann_var_scopes.pop();
            return Err(err);
        }
        for (sym, ty) in bound {
            self.env.insert(sym, Scheme::mono(ty));
        }

        let body_eff = self.fresh_effect_row();
        let ret_ty = self.infer(&sl.body, &body_eff);
        self.ann_var_scopes.pop();
        let ret_ty = ret_ty?;

        Ok(Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            effect: body_eff,
        })
    }

    /// Lowers a surface [`TypeExpr`] annotation into a unification [`Ty`],
    /// sharing lowercase type variables (`a`, `b`) within the current lexical
    /// annotation scope.
    fn resolve_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<Ty, Syntax> {
        match &te.item {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::Int => Ok(Ty::Int),
            TypeExpr::Float => Ok(Ty::Float),
            TypeExpr::Bool => Ok(Ty::Bool),
            TypeExpr::String => Ok(Ty::String),
            TypeExpr::Wildcard => Ok(self.fresh_ty_var(VarKind::Any)),
            TypeExpr::Var(sym) => {
                if let Some(scope) = self.ann_var_scopes.last() {
                    if let Some(ty) = scope.get(sym) {
                        return Ok(ty.clone());
                    }
                }
                let fresh = self.fresh_ty_var(VarKind::Any);
                if let Some(scope) = self.ann_var_scopes.last_mut() {
                    scope.insert(*sym, fresh.clone());
                }
                Ok(fresh)
            }
            TypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(self.resolve_type_expr(elem)?);
                }
                Ok(Ty::Tuple(out))
            }
            TypeExpr::List(inner) => Ok(Ty::List(Box::new(self.resolve_type_expr(inner)?))),
            TypeExpr::Record { fields, open } => {
                let mut map = BTreeMap::new();
                for (name, fty) in fields {
                    map.insert(name.clone(), self.resolve_type_expr(fty)?);
                }
                let tail = if *open {
                    Some(self.fresh_field_row_var())
                } else {
                    None
                };
                Ok(Ty::Record(FieldRow::from_fields(map, tail)))
            }
            TypeExpr::Function { arg, ret, effects } => {
                let arg_ty = self.resolve_type_expr(arg)?;
                let ret_ty = self.resolve_type_expr(ret)?;
                let eff_row = match effects {
                    None => self.fresh_effect_row(),
                    Some(names) => {
                        let mut tags = BTreeSet::new();
                        for name in names {
                            let tag = match name.as_str() {
                                "Condition" => EffectTag::condition(),
                                "Warning" => EffectTag::warning(),
                                other => self.effect_tags_by_name.get(other).cloned().ok_or_else(
                                    || {
                                        Syntax::error(
                                            &format!(
                                                "Unknown effect `{}` in type annotation (declare `effect {}` first)",
                                                other, other
                                            ),
                                            &te.span,
                                        )
                                    },
                                )?,
                            };
                            tags.insert(tag);
                        }
                        let tail = Some(self.fresh_effect_row_var());
                        EffectRow::from_tags(tags, tail)
                    }
                };
                Ok(Ty::Function {
                    arg: Box::new(arg_ty),
                    ret: Box::new(ret_ty),
                    effect: eff_row,
                })
            }
            TypeExpr::Named(name, args) if name == "Map" => {
                if args.len() != 2 {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `Map` expects 2 type arguments (`Map k v`), found {}",
                            args.len()
                        ),
                        &te.span,
                    ));
                }
                let k = self.resolve_type_expr(&args[0])?;
                let v = self.resolve_type_expr(&args[1])?;
                Ok(Ty::Map(Box::new(k), Box::new(v)))
            }
            TypeExpr::Named(name, args) if name == "Set" => {
                if args.len() != 1 {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `Set` expects 1 type argument (`Set a`), found {}",
                            args.len()
                        ),
                        &te.span,
                    ));
                }
                let e = self.resolve_type_expr(&args[0])?;
                Ok(Ty::Set(Box::new(e)))
            }
            TypeExpr::Named(name, args) => {
                let def = self.type_defs.get(name).cloned().ok_or_else(|| {
                    Syntax::error(
                        &format!(
                            "Unknown type `{}` (built-in types are Int, Float, Bool, String, (), [T], (A, B), {{ k: T }}, A -> B, or declare `type {} = ...`)",
                            name, name
                        ),
                        &te.span,
                    )
                })?;
                match def {
                    TypeDef::Adt(adt) => {
                        if args.len() != adt.params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` expects {} type argument(s), found {}",
                                    name,
                                    adt.params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        Ok(Ty::Named(name.clone(), resolved))
                    }
                    TypeDef::Alias { params, target } => {
                        if args.len() != params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type alias `{}` expects {} type argument(s), found {}",
                                    name,
                                    params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        if self.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    name, name
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        let mut scope = HashMap::new();
                        for (param, ty) in params.iter().zip(resolved.into_iter()) {
                            scope.insert(*param, ty);
                        }
                        self.alias_depth += 1;
                        self.ann_var_scopes.push(scope);
                        let res = self.resolve_type_expr(&target);
                        self.ann_var_scopes.pop();
                        self.alias_depth -= 1;
                        res
                    }
                }
            }
        }
    }

    fn register_type_decl(&mut self, td: &TypeDecl, span: &Span) -> Result<(), Syntax> {
        if matches!(td.name.as_str(), "Int" | "Float" | "Bool" | "String" | "Map" | "Set") {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in primitive type `{}`", td.name),
                span,
            ));
        }
        match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut constructors = BTreeMap::new();
                let mut ctor_order = Vec::with_capacity(variants.len());
                for v in variants {
                    constructors.insert(v.name.clone(), v.payload.clone());
                    ctor_order.push(v.name.clone());
                    self.ctor_to_adt.insert(v.name.clone(), td.name.clone());
                }
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Adt(AdtDef {
                        name: td.name.clone(),
                        params: td.params.clone(),
                        constructors,
                        ctor_order,
                    }),
                );
            }
            TypeDeclBody::Alias(target) => {
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Alias {
                        params: td.params.clone(),
                        target: target.clone(),
                    },
                );
            }
        }
        Ok(())
    }

    fn validate_type_decl(&mut self, td: &TypeDecl, _span: &Span) -> Result<(), Syntax> {
        let mut scope = HashMap::new();
        for &p in &td.params {
            scope.insert(p, self.fresh_ty_var(VarKind::Any));
        }
        self.ann_var_scopes.push(scope);
        let res = match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut out = Ok(());
                for v in variants {
                    if let Some(payload_te) = &v.payload {
                        if let Err(err) = self.resolve_type_expr(payload_te) {
                            out = Err(err);
                            break;
                        }
                    }
                }
                out
            }
            TypeDeclBody::Alias(target) => self.resolve_type_expr(target).map(|_| ()),
        };
        self.ann_var_scopes.pop();
        res
    }

    fn infer_protocol(&mut self, decl: &ProtocolDecl<UniqueSymbol>) -> Result<(), Syntax> {
        let id = self.next_protocol_id;
        self.next_protocol_id += 1;

        let mut method_defs = Vec::with_capacity(decl.methods.len());
        for m in &decl.methods {
            self.level += 1;
            self.ann_var_scopes.push(HashMap::new());
            let resolved = self.resolve_type_expr(&m.ty);
            self.ann_var_scopes.pop();
            let resolved = match resolved {
                Ok(ty) => ty,
                Err(err) => {
                    self.level -= 1;
                    return Err(err);
                }
            };
            if !matches!(self.prune_ty(&resolved), Ty::Function { .. }) {
                self.level -= 1;
                return Err(Syntax::error(
                    &format!(
                        "Protocol method `{}.{}` must have a function type (e.g. `a -> String`), found `{}`",
                        decl.name,
                        m.name,
                        self.resolve_ty(&resolved)
                    ),
                    &m.ty.span,
                ));
            }
            self.level -= 1;
            let scheme = self.generalize(&resolved);
            self.env.insert(m.sym.item, scheme);
            method_defs.push((m.name.clone(), m.ty.clone()));
        }

        self.protocols.insert(
            id,
            ProtocolDef {
                name: decl.name.clone(),
                methods: method_defs,
            },
        );
        self.env.insert(
            decl.sym.item,
            Scheme::mono(Ty::ProtocolHandle {
                id,
                name: decl.name.clone(),
            }),
        );
        Ok(())
    }

    fn resolve_extend_target_ty(&mut self, target: &str) -> Result<Ty, Syntax> {
        match target {
            "Int" => Ok(Ty::Int),
            "Float" => Ok(Ty::Float),
            "Bool" => Ok(Ty::Bool),
            "String" => Ok(Ty::String),
            "Unit" => Ok(Ty::Unit),
            "List" => Ok(Ty::List(Box::new(self.fresh_ty_var(VarKind::Any)))),
            "Map" => Ok(Ty::Map(
                Box::new(self.fresh_ty_var(VarKind::Any)),
                Box::new(self.fresh_ty_var(VarKind::Any)),
            )),
            "Set" => Ok(Ty::Set(Box::new(self.fresh_ty_var(VarKind::Any)))),
            "Record" => Ok(Ty::Record(self.fresh_field_row())),
            "Tuple" | "Function" | "Any" => Ok(self.fresh_ty_var(VarKind::Any)),
            other => {
                if let Some(TypeDef::Adt(adt)) = self.type_defs.get(other).cloned() {
                    let params = adt
                        .params
                        .iter()
                        .map(|_| self.fresh_ty_var(VarKind::Any))
                        .collect();
                    return Ok(Ty::Named(adt.name, params));
                }
                if let Some((_, adt_ty, _)) = self.instantiate_adt_ctor(other)? {
                    return Ok(adt_ty);
                }
                Ok(Ty::Variant(FieldRow::Extend {
                    label: other.to_string(),
                    ty: Box::new(self.fresh_ty_var(VarKind::Any)),
                    tail: Box::new(FieldRow::Empty),
                }))
            }
        }
    }

    fn infer_extend(
        &mut self,
        target: &str,
        target_span: &Span,
        protocol: &Spanned<SST>,
        methods: &[(String, Spanned<SST>)],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let proto_ty = self.infer(protocol, eff)?;
        let proto_id = match self.prune_ty(&proto_ty) {
            Ty::ProtocolHandle { id, .. } => id,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a protocol handle after `with`, found `{}`",
                        self.resolve_ty(&other)
                    ),
                    &protocol.span,
                ))
            }
        };
        let proto_def = self.protocols.get(&proto_id).cloned().ok_or_else(|| {
            Syntax::error("Unknown protocol handle in `extend`", &protocol.span)
        })?;

        let sig_map: HashMap<&str, &Spanned<TypeExpr>> = proto_def
            .methods
            .iter()
            .map(|(n, ty)| (n.as_str(), ty))
            .collect();

        let mut provided: HashSet<&str> = HashSet::new();
        for (m_name, m_expr) in methods {
            if !sig_map.contains_key(m_name.as_str()) {
                return Err(Syntax::error(
                    &format!("Protocol `{}` has no method `{}`", proto_def.name, m_name),
                    &m_expr.span,
                ));
            }
            provided.insert(m_name.as_str());
        }
        for (req_name, _) in &proto_def.methods {
            if !provided.contains(req_name.as_str()) {
                return Err(Syntax::error(
                    &format!(
                        "Missing implementation of method `{}` when extending `{}` with protocol `{}`",
                        req_name, target, proto_def.name
                    ),
                    span,
                ));
            }
        }

        for (m_name, m_expr) in methods {
            let target_ty = self.resolve_extend_target_ty(target)?;
            let sig_te = sig_map[m_name.as_str()];

            self.ann_var_scopes.push(HashMap::new());
            let sig_ty = self.resolve_type_expr(sig_te);
            self.ann_var_scopes.pop();
            let sig_ty = sig_ty?;

            let (sig_arg, sig_ret, sig_eff) = match self.prune_ty(&sig_ty) {
                Ty::Function { arg, ret, effect } => (*arg, *ret, effect),
                _ => unreachable!("Protocol methods are validated to be functions"),
            };
            self.unify(&sig_arg, &target_ty, target_span)?;

            let impl_ty = self.infer(m_expr, eff)?;
            let expected_fn = Ty::Function {
                arg: Box::new(sig_arg),
                ret: Box::new(sig_ret),
                effect: sig_eff,
            };
            self.unify(&impl_ty, &expected_fn, &m_expr.span)?;
        }

        Ok(())
    }

    /// Instantiates a declared ADT constructor with fresh type parameters,
    /// returning `Some((payload_ty, adt_ty, is_nullary))` or `None` if `tag` is
    /// an unbound open nominal label.
    fn instantiate_adt_ctor(&mut self, tag: &str) -> Result<Option<(Ty, Ty, bool)>, Syntax> {
        let adt_name = match self.ctor_to_adt.get(tag) {
            Some(name) => name.clone(),
            None => return Ok(None),
        };
        let adt = match self.type_defs.get(&adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return Ok(None),
        };
        let mut param_tys = Vec::with_capacity(adt.params.len());
        let mut scope = HashMap::new();
        for &p in &adt.params {
            let fresh = self.fresh_ty_var(VarKind::Any);
            scope.insert(p, fresh.clone());
            param_tys.push(fresh);
        }
        let payload_opt = adt.constructors.get(tag).cloned().flatten();
        let is_nullary = payload_opt.is_none();
        self.ann_var_scopes.push(scope);
        let payload_ty = match payload_opt {
            Some(te) => self.resolve_type_expr(&te),
            None => Ok(Ty::Unit),
        };
        self.ann_var_scopes.pop();
        let payload_ty = payload_ty?;
        Ok(Some((
            payload_ty,
            Ty::Named(adt.name, param_tys),
            is_nullary,
        )))
    }

    /// Instantiates all constructors of `adt_name` with concrete `type_args`
    /// for Maranget exhaustiveness checking (`exhaust::check_match`).
    fn resolve_adt_ctors_for_exhaust(
        &mut self,
        adt_name: &str,
        type_args: &[Ty],
    ) -> Option<Vec<(String, Ty, bool)>> {
        let adt = match self.type_defs.get(adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return None,
        };
        if adt.params.len() != type_args.len() {
            return None;
        }
        let mut scope = HashMap::new();
        for (&p, ty) in adt.params.iter().zip(type_args.iter()) {
            scope.insert(p, ty.clone());
        }
        self.ann_var_scopes.push(scope);
        let mut out = Vec::with_capacity(adt.ctor_order.len());
        for ctor_name in &adt.ctor_order {
            let payload_opt = adt.constructors.get(ctor_name).cloned().flatten();
            let is_nullary = payload_opt.is_none();
            let payload_ty = match payload_opt {
                Some(te) => match self.resolve_type_expr(&te) {
                    Ok(t) => self.resolve_ty(&t),
                    Err(_) => {
                        self.ann_var_scopes.pop();
                        return None;
                    }
                },
                None => Ty::Unit,
            };
            out.push((ctor_name.clone(), payload_ty, is_nullary));
        }
        self.ann_var_scopes.pop();
        Some(out)
    }

    /// Instantiates a fresh pure polymorphic function type for a built-in
    /// immutable `Map` or `Set` VM primitive.
    fn infer_builtin(&mut self, builtin: Builtin) -> Ty {
        let pure_fn = |u: &mut Self, arg: Ty, ret: Ty| Ty::Function {
            arg: Box::new(arg),
            ret: Box::new(ret),
            effect: u.fresh_effect_row(),
        };
        match builtin {
            Builtin::MapEmpty => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapFrom => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let arg = Ty::List(Box::new(Ty::Tuple(vec![k.clone(), v.clone()])));
                pure_fn(self, arg, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapGet => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let mut fields = BTreeMap::new();
                fields.insert("Some".to_string(), v.clone());
                fields.insert("None".to_string(), Ty::Unit);
                let opt = Ty::Variant(FieldRow::from_fields(fields, None));
                let arg = Ty::Tuple(vec![Ty::Map(Box::new(k.clone()), Box::new(v)), k]);
                pure_fn(self, arg, opt)
            }
            Builtin::MapAssoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v.clone()));
                pure_fn(self, Ty::Tuple(vec![map_ty.clone(), k, v]), map_ty)
            }
            Builtin::MapDissoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                pure_fn(self, Ty::Tuple(vec![map_ty.clone(), k]), map_ty)
            }
            Builtin::MapMerge => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                pure_fn(
                    self,
                    Ty::Tuple(vec![map_ty.clone(), map_ty.clone()]),
                    map_ty,
                )
            }
            Builtin::MapHas => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                pure_fn(self, Ty::Tuple(vec![map_ty, k]), Ty::Bool)
            }
            Builtin::MapCount => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Map(Box::new(k), Box::new(v)), Ty::Int)
            }
            Builtin::MapKeys => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v)),
                    Ty::List(Box::new(k)),
                )
            }
            Builtin::MapVals => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k), Box::new(v.clone())),
                    Ty::List(Box::new(v)),
                )
            }
            Builtin::MapEntries => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v.clone())),
                    Ty::List(Box::new(Ty::Tuple(vec![k, v]))),
                )
            }
            Builtin::SetEmpty => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Set(Box::new(a)))
            }
            Builtin::SetFrom => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::List(Box::new(a.clone())), Ty::Set(Box::new(a)))
            }
            Builtin::SetConj | Builtin::SetDisj => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                pure_fn(self, Ty::Tuple(vec![set_ty.clone(), a]), set_ty)
            }
            Builtin::SetHas => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                pure_fn(self, Ty::Tuple(vec![set_ty, a]), Ty::Bool)
            }
            Builtin::SetCount => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a)), Ty::Int)
            }
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDiff => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a));
                pure_fn(
                    self,
                    Ty::Tuple(vec![set_ty.clone(), set_ty.clone()]),
                    set_ty,
                )
            }
            Builtin::SetToList => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a.clone())), Ty::List(Box::new(a)))
            }
            Builtin::StrLen => pure_fn(self, Ty::String, Ty::Int),
            Builtin::StrSplit => pure_fn(
                self,
                Ty::Tuple(vec![Ty::String, Ty::String]),
                Ty::List(Box::new(Ty::String)),
            ),
            Builtin::StrJoin => pure_fn(
                self,
                Ty::Tuple(vec![Ty::String, Ty::List(Box::new(Ty::String))]),
                Ty::String,
            ),
            Builtin::StrTrim | Builtin::StrUpper | Builtin::StrLower => {
                pure_fn(self, Ty::String, Ty::String)
            }
            Builtin::StrContains | Builtin::StrStartsWith | Builtin::StrEndsWith => {
                pure_fn(self, Ty::Tuple(vec![Ty::String, Ty::String]), Ty::Bool)
            }
            Builtin::StrReplace => pure_fn(
                self,
                Ty::Tuple(vec![Ty::String, Ty::String, Ty::String]),
                Ty::String,
            ),
            Builtin::StrChars => pure_fn(self, Ty::String, Ty::List(Box::new(Ty::String))),
            Builtin::StrSlice => pure_fn(
                self,
                Ty::Tuple(vec![Ty::String, Ty::Int, Ty::Int]),
                Ty::String,
            ),
            Builtin::ToString => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, a, Ty::String)
            }
        }
    }

    fn infer_module(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let (ty, _, _) = self.infer_module_detailed(sm, eff)?;
        Ok(ty)
    }

    #[allow(clippy::type_complexity)]
    fn infer_module_detailed(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<
        (
            Ty,
            HashMap<String, Scheme>,
            HashMap<String, HashMap<String, Scheme>>,
        ),
        Syntax,
    > {
        let _ = self.infer(&sm.body, eff)?;
        let mut record_fields = BTreeMap::new();
        let mut export_schemes = HashMap::new();
        let mut nested_schemes = HashMap::new();

        for (name, unique) in &sm.exports {
            let scheme = self
                .env
                .get(unique)
                .cloned()
                .unwrap_or_else(|| Scheme::mono(self.fresh_ty_var(VarKind::Any)));
            let field_ty = self.instantiate(&scheme);
            record_fields.insert(name.clone(), field_ty);
            export_schemes.insert(name.clone(), scheme);
            if let Some(sub) = self.module_schemes.get(unique) {
                nested_schemes.insert(name.clone(), sub.clone());
            }
        }

        Ok((
            Ty::Record(FieldRow::from_fields(record_fields, None)),
            export_schemes,
            nested_schemes,
        ))
    }

    fn infer_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        // Direct nominal label or declared ADT constructor application:
        // `Leaf 42`, `Branch [Leaf 1]`, `Some 42`, `Not-Found { item-id: 404 }`
        if let SST::Base(Base::Label(_, tag)) = &fun.item {
            let arg_ty = self.infer(arg, eff)?;
            if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag)? {
                if is_nullary {
                    self.unify(&arg_ty, &Ty::Unit, &arg.span)?;
                } else {
                    self.unify(&arg_ty, &payload_ty, &arg.span)?;
                }
                return Ok(adt_ty);
            }
            let tail = self.fresh_field_row();
            return Ok(Ty::Variant(FieldRow::Extend {
                label: tag.clone(),
                ty: Box::new(arg_ty),
                tail: Box::new(tail),
            }));
        }

        // Special validation for `invoke-restart` capability inside `handle`:
        // accepts either `"name"` (`String`) or `("name", val)` (`(String, a)`).
        if let SST::Base(Base::Symbol(sym)) = &fun.item {
            if self.invoke_restart_syms.contains(sym) {
                let arg_ty = self.infer(arg, eff)?;
                match self.prune_ty(&arg_ty) {
                    Ty::String => {}
                    Ty::Tuple(ref elems) if elems.len() == 2 => {
                        self.unify(&elems[0], &Ty::String, &arg.span)?;
                    }
                    Ty::Var(_) => {}
                    other => {
                        return Err(Syntax::error(
                            &format!(
                                "`invoke-restart` expects a restart name `String` or `(String, value)` tuple, found `{}`",
                                self.resolve_ty(&other)
                            ),
                            &arg.span,
                        ))
                    }
                }
                let scheme = self.env[sym].clone();
                let fn_ty = self.instantiate(&scheme);
                let ret_ty = self.fresh_ty_var(VarKind::Any);
                let expected = Ty::Function {
                    arg: Box::new(arg_ty),
                    ret: Box::new(ret_ty.clone()),
                    effect: eff.clone(),
                };
                self.unify(&fn_ty, &expected, span)?;
                return Ok(ret_ty);
            }
        }

        let fun_ty = self.infer(fun, eff)?;
        let arg_ty = self.infer(arg, eff)?;

        // Direct algebraic effect invocation: `Ask x`
        if let Ty::EffectHandle {
            tag,
            arg: eff_arg,
            ret: eff_ret,
        } = self.prune_ty(&fun_ty)
        {
            self.unify(&arg_ty, &eff_arg, &arg.span)?;
            self.add_effect_tag(eff, tag, span)?;
            return Ok(*eff_ret);
        }

        let ret_ty = self.fresh_ty_var(VarKind::Any);
        let expected_fn = Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty.clone()),
            effect: eff.clone(),
        };
        self.unify(&fun_ty, &expected_fn, span)?;
        Ok(ret_ty)
    }

    fn infer_binop(
        &mut self,
        op: BinOp,
        left: &Spanned<SST>,
        right: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let lt = self.infer(left, eff)?;
        let rt = self.infer(right, eff)?;

        match op {
            BinOp::Add => {
                let addable = self.fresh_ty_var(VarKind::Addable);
                self.unify(&lt, &addable, &left.span)?;
                self.unify(&rt, &addable, &right.span)?;
                Ok(addable)
            }
            BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow => {
                let numeric = self.fresh_ty_var(VarKind::Numeric);
                self.unify(&lt, &numeric, &left.span)?;
                self.unify(&rt, &numeric, &right.span)?;
                Ok(numeric)
            }
            BinOp::Less | BinOp::LessEqual | BinOp::Greater | BinOp::GreaterEqual => {
                let numeric = self.fresh_ty_var(VarKind::Numeric);
                self.unify(&lt, &numeric, &left.span)?;
                self.unify(&rt, &numeric, &right.span)?;
                Ok(Ty::Bool)
            }
            BinOp::Equal | BinOp::NotEqual => {
                self.unify(&lt, &rt, span)?;
                Ok(Ty::Bool)
            }
        }
    }

    fn infer_match(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let scrut_ty = self.infer(scrutinee, eff)?;
        let result_ty = self.fresh_ty_var(VarKind::Any);

        // Determine whether this `match` dispatches on declared ADT constructors
        // vs. open nominal labels, and whether a catch-all arm keeps an open
        // variant row open.
        let has_declared_adt_arm = arms.iter().any(|a| {
            matches!(&a.pattern.item, Pattern::Label(tag, _) if self.ctor_to_adt.contains_key(tag))
        }) || matches!(self.prune_ty(&scrut_ty), Ty::Named(_, _));
        let has_label_arm = !has_declared_adt_arm
            && arms
                .iter()
                .any(|a| matches!(a.pattern.item, Pattern::Label(_, _)));
        let has_catch_all = arms
            .iter()
            .any(|a| matches!(a.pattern.item, Pattern::Wildcard | Pattern::Symbol(_)));

        if has_label_arm {
            let mut variant_fields: BTreeMap<String, Ty> = BTreeMap::new();
            let mut arm_bindings: Vec<Vec<(UniqueSymbol, Ty)>> = Vec::with_capacity(arms.len());

            for arm in arms {
                let mut bound = Vec::new();
                match &arm.pattern.item {
                    Pattern::Label(tag, inner_pat) => {
                        let payload_ty = variant_fields
                            .entry(tag.clone())
                            .or_insert_with(|| self.fresh_ty_var(VarKind::Any))
                            .clone();
                        self.bind_pattern(inner_pat, &payload_ty, &mut bound, true)?;
                    }
                    Pattern::Wildcard => {}
                    Pattern::Symbol(sym) => {
                        bound.push((*sym, scrut_ty.clone()));
                    }
                    _ => {
                        self.bind_pattern(&arm.pattern, &scrut_ty, &mut bound, true)?;
                    }
                }
                arm_bindings.push(bound);
            }

            let tail = if has_catch_all {
                Some(self.fresh_field_row_var())
            } else {
                None
            };
            let expected_variant = Ty::Variant(FieldRow::from_fields(variant_fields, tail));
            self.unify(&scrut_ty, &expected_variant, span)?;

            let resolved_scrut = self.resolve_ty(&scrut_ty);
            exhaust::check_match(arms, &resolved_scrut, span, &mut |name, args| {
                self.resolve_adt_ctors_for_exhaust(name, args)
            })?;

            for (arm, bound) in arms.iter().zip(arm_bindings.into_iter()) {
                for (sym, ty) in bound {
                    self.env.insert(sym, Scheme::mono(ty));
                }
                let body_ty = self.infer(&arm.body, eff)?;
                self.unify(&result_ty, &body_ty, &arm.body.span)?;
            }
            return Ok(result_ty);
        }

        for arm in arms {
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &scrut_ty, &mut bound, true)?;
            for (sym, ty) in bound {
                self.env.insert(sym, Scheme::mono(ty));
            }
            let body_ty = self.infer(&arm.body, eff)?;
            self.unify(&result_ty, &body_ty, &arm.body.span)?;
        }

        let resolved_scrut = self.resolve_ty(&scrut_ty);
        exhaust::check_match(arms, &resolved_scrut, span, &mut |name, args| {
            self.resolve_adt_ctors_for_exhaust(name, args)
        })?;

        Ok(result_ty)
    }

    fn infer_restart(
        &mut self,
        sr: &ScopedRestart<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let body_ty = self.infer(&sr.body, eff)?;
        for arm in &sr.arms {
            let arg_ty = self.fresh_ty_var(VarKind::Any);
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &arg_ty, &mut bound, true)?;
            for (sym, ty) in bound {
                self.env.insert(sym, Scheme::mono(ty));
            }
            let arm_ty = self.infer(&arm.body, eff)?;
            self.unify(&body_ty, &arm_ty, &arm.body.span)?;
        }
        Ok(body_ty)
    }

    fn infer_handle(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        outer_eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let body_eff = self.fresh_effect_row();
        let body_ty = self.infer(&sh.body, &body_eff)?;
        let handle_ret = body_ty;

        let mut discharged: BTreeSet<EffectTag> = BTreeSet::new();

        // Bind handler capabilities common across arms.
        let has_restart_ty = Ty::Function {
            arg: Box::new(Ty::String),
            ret: Box::new(Ty::Bool),
            effect: self.fresh_effect_row(),
        };
        let avail_ty = Ty::List(Box::new(Ty::String));

        self.env
            .insert(sh.caps.has_restart, Scheme::mono(has_restart_ty));
        self.env
            .insert(sh.caps.available_restarts, Scheme::mono(avail_ty));
        self.invoke_restart_syms.insert(sh.caps.invoke_restart);

        for arm in &sh.arms {
            // `invoke-restart` is polymorphic over its argument (`String` or `(String, v)`)
            // so a single handler arm may invoke both zero-arg and valued restarts.
            self.level += 1;
            let inv_arg = self.fresh_ty_var(VarKind::Any);
            let inv_fn = Ty::Function {
                arg: Box::new(inv_arg),
                ret: Box::new(handle_ret.clone()),
                effect: outer_eff.clone(),
            };
            self.level -= 1;
            let inv_scheme = self.generalize(&inv_fn);
            self.env.insert(sh.caps.invoke_restart, inv_scheme);

            let (resume_arg_ty, decline_eff) = match &arm.matcher {
                HandleArmMatch::Effect(eff_expr) => {
                    let eff_handle_ty = self.infer(eff_expr, outer_eff)?;
                    match self.prune_ty(&eff_handle_ty) {
                        Ty::EffectHandle { tag, arg, ret } => {
                            discharged.insert(tag.clone());
                            let mut bound = Vec::new();
                            self.bind_pattern(&arm.pattern, &arg, &mut bound, true)?;
                            for (sym, ty) in bound {
                                self.env.insert(sym, Scheme::mono(ty));
                            }
                            let decline_eff = EffectRow::Extend {
                                tag,
                                tail: Box::new(outer_eff.clone()),
                            };
                            (*ret, decline_eff)
                        }
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected an algebraic effect handle in `handle` arm, found `{}`",
                                    self.resolve_ty(&other)
                                ),
                                &eff_expr.span,
                            ))
                        }
                    }
                }
                HandleArmMatch::AnyCondition => {
                    discharged.insert(EffectTag::condition());
                    discharged.insert(EffectTag::warning());
                    let cond_ty = self.fresh_ty_var(VarKind::Any);
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &cond_ty, &mut bound, true)?;
                    for (sym, ty) in bound {
                        self.env.insert(sym, Scheme::mono(ty));
                    }
                    let decline_eff = EffectRow::Extend {
                        tag: EffectTag::condition(),
                        tail: Box::new(outer_eff.clone()),
                    };
                    (self.fresh_ty_var(VarKind::Any), decline_eff)
                }
                HandleArmMatch::AnyWarning => {
                    discharged.insert(EffectTag::warning());
                    let warn_ty = self.fresh_ty_var(VarKind::Any);
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &warn_ty, &mut bound, true)?;
                    for (sym, ty) in bound {
                        self.env.insert(sym, Scheme::mono(ty));
                    }
                    let decline_eff = EffectRow::Extend {
                        tag: EffectTag::warning(),
                        tail: Box::new(outer_eff.clone()),
                    };
                    (Ty::Unit, decline_eff)
                }
                HandleArmMatch::ConditionLabel(_tag_name) => {
                    let payload_ty = self.fresh_ty_var(VarKind::Any);
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &payload_ty, &mut bound, true)?;
                    for (sym, ty) in bound {
                        self.env.insert(sym, Scheme::mono(ty));
                    }
                    let decline_eff = EffectRow::Extend {
                        tag: EffectTag::condition(),
                        tail: Box::new(outer_eff.clone()),
                    };
                    (self.fresh_ty_var(VarKind::Any), decline_eff)
                }
            };

            let resume_ty = Ty::Function {
                arg: Box::new(resume_arg_ty),
                ret: Box::new(handle_ret.clone()),
                effect: outer_eff.clone(),
            };
            let decline_ty = Ty::Function {
                arg: Box::new(Ty::Unit),
                ret: Box::new(handle_ret.clone()),
                effect: decline_eff,
            };

            self.env.insert(sh.caps.resume, Scheme::mono(resume_ty));
            self.env.insert(sh.caps.decline, Scheme::mono(decline_ty));

            let arm_ty = self.infer(&arm.body, outer_eff)?;
            self.unify(&handle_ret, &arm_ty, &arm.body.span)?;
        }

        // Discharge all fully handled effects from `body_eff` and forward any
        // remaining effects into `outer_eff`:
        //   body_eff ~ <discharged... | outer_eff>
        let mut expected_body_eff = outer_eff.clone();
        for tag in discharged.into_iter().rev() {
            expected_body_eff = EffectRow::Extend {
                tag,
                tail: Box::new(expected_body_eff),
            };
        }
        self.unify_effect_row(&body_eff, &expected_body_eff, span)?;

        Ok(handle_ret)
    }

    fn bind_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &Ty,
        out: &mut Vec<(UniqueSymbol, Ty)>,
        allow_open_label: bool,
    ) -> Result<(), Syntax> {
        let span = &pat.span;
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                out.push((*sym, expected.clone()));
                Ok(())
            }
            Pattern::Lit(lit) => {
                let lit_ty = match lit {
                    Lit::Unit => Ty::Unit,
                    Lit::Integer(_) => Ty::Int,
                    Lit::Float(_) => Ty::Float,
                    Lit::Boolean(_) => Ty::Bool,
                    Lit::String(_) => Ty::String,
                    Lit::Label(_, _) => self.fresh_ty_var(VarKind::Any),
                };
                self.unify(expected, &lit_ty, span)
            }
            Pattern::Label(tag, inner) => {
                if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag)? {
                    self.unify(expected, &adt_ty, span)?;
                    if is_nullary {
                        self.bind_pattern(inner, &Ty::Unit, out, allow_open_label)
                    } else {
                        self.bind_pattern(inner, &payload_ty, out, allow_open_label)
                    }
                } else {
                    let payload_ty = self.fresh_ty_var(VarKind::Any);
                    let tail = if allow_open_label {
                        self.fresh_field_row()
                    } else {
                        FieldRow::Empty
                    };
                    let variant_ty = Ty::Variant(FieldRow::Extend {
                        label: tag.clone(),
                        ty: Box::new(payload_ty.clone()),
                        tail: Box::new(tail),
                    });
                    self.unify(expected, &variant_ty, span)?;
                    self.bind_pattern(inner, &payload_ty, out, allow_open_label)
                }
            }
            Pattern::Tuple(elems) => {
                let mut elem_tys = Vec::with_capacity(elems.len());
                for _ in elems {
                    elem_tys.push(self.fresh_ty_var(VarKind::Any));
                }
                self.unify(expected, &Ty::Tuple(elem_tys.clone()), span)?;
                for (sub, ty) in elems.iter().zip(elem_tys.iter()) {
                    self.bind_pattern(sub, ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let elem_ty = self.fresh_ty_var(VarKind::Any);
                let list_ty = Ty::List(Box::new(elem_ty.clone()));
                self.unify(expected, &list_ty, span)?;
                for sub in head {
                    self.bind_pattern(sub, &elem_ty, out, allow_open_label)?;
                }
                if let Some(rest_pat) = rest {
                    self.bind_pattern(rest_pat, &list_ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::Record(fields) => {
                let mut field_tys = BTreeMap::new();
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, sub) in fields {
                    let fty = self.fresh_ty_var(VarKind::Any);
                    field_tys.insert(name.clone(), fty.clone());
                    pairs.push((sub, fty));
                }
                let tail = Some(self.fresh_field_row_var());
                let rec_ty = Ty::Record(FieldRow::from_fields(field_tys, tail));
                self.unify(expected, &rec_ty, span)?;
                for (sub, ty) in pairs {
                    self.bind_pattern(sub, &ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                self.unify(expected, &ann_ty, &ty_expr.span)?;
                self.bind_pattern(inner, &ann_ty, out, allow_open_label)
            }
            Pattern::Chain(_) => Err(Syntax::error("Chained patterns are not supported", span)),
        }
    }
}

/// Syntactic Value Restriction check: returns `true` if evaluating `sst`
/// cannot allocate mutable cells or raise algebraic effects.
fn is_non_expansive(sst: &Spanned<SST>) -> bool {
    match &sst.item {
        SST::ScopedLambda(_) => true,
        SST::ScopedModule(sm) => is_non_expansive(&sm.body),
        SST::ScopedHandle(_) | SST::ScopedRestart(_) | SST::ScopedDefer(_) => false,
        SST::Base(base) => match base {
            Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::Builtin(_)
            | Base::TypeDecl(_)
            | Base::Protocol(_) => true,
            Base::TypeAscribe(e, _) => is_non_expansive(e),
            Base::Tuple(xs) | Base::List(xs) => xs.iter().all(is_non_expansive),
            Base::Record(fs) => fs.iter().all(|(_, v)| is_non_expansive(v)),
            Base::RecordUpdate(base, fs) => {
                is_non_expansive(base) && fs.iter().all(|(_, v)| is_non_expansive(v))
            }
            Base::Call(f, a) => {
                matches!(&f.item, SST::Base(Base::Label(_, _))) && is_non_expansive(a)
            }
            Base::Block(stmts) => stmts.iter().all(|s| match &s.item {
                SST::Base(Base::Assign(_, rhs)) => is_non_expansive(rhs),
                _ => is_non_expansive(s),
            }),
            _ => false,
        },
    }
}

fn pattern_has_mut(pat: &Pattern<UniqueSymbol>, muts: &HashSet<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Symbol(s) => muts.contains(s),
        Pattern::Label(_, inner) => pattern_has_mut(&inner.item, muts),
        Pattern::Tuple(xs) | Pattern::Chain(xs) => xs.iter().any(|x| pattern_has_mut(&x.item, muts)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pattern_has_mut(&x.item, muts))
                || rest.as_ref().is_some_and(|r| pattern_has_mut(&r.item, muts))
        }
        Pattern::Record(fs) => fs.iter().any(|(_, p)| pattern_has_mut(&p.item, muts)),
        Pattern::Typed(inner, _) => pattern_has_mut(&inner.item, muts),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

fn collect_bound_schemes(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    unifier: &Unifier,
    out: &mut HashMap<String, Scheme>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if let (Some(name), Some(scheme)) = (unifier.symbol_names.get(sym), unifier.env.get(sym))
            {
                out.insert(name.clone(), unifier.resolve_scheme(scheme));
            }
        }
        Pattern::Label(_, inner) => collect_bound_schemes(inner, unifier, out),
        Pattern::Tuple(xs) | Pattern::Chain(xs) => {
            for x in xs {
                collect_bound_schemes(x, unifier, out);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_bound_schemes(x, unifier, out);
            }
            if let Some(r) = rest {
                collect_bound_schemes(r, unifier, out);
            }
        }
        Pattern::Record(fs) => {
            for (_, p) in fs {
                collect_bound_schemes(p, unifier, out);
            }
        }
        Pattern::Typed(inner, _) => collect_bound_schemes(inner, unifier, out),
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn collect_sst_refs(sst: &Spanned<SST>, refs: &mut HashSet<UniqueSymbol>) {
    match &sst.item {
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::Builtin(_)
            | Base::TypeDecl(_)
            | Base::Protocol(_)
            | Base::Use(_) => {}
            Base::Extend {
                protocol, methods, ..
            } => {
                collect_sst_refs(protocol, refs);
                for (_, expr) in methods {
                    collect_sst_refs(expr, refs);
                }
            }
            Base::Symbol(sym) => {
                refs.insert(*sym);
            }
            Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
                for x in xs {
                    collect_sst_refs(x, refs);
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::RecordUpdate(base, fs) => {
                collect_sst_refs(base, refs);
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::Field(r, _)
            | Base::Module(r)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => collect_sst_refs(r, refs),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_sst_refs(a, refs);
                collect_sst_refs(b, refs);
            }
            Base::If(c, t, e) => {
                collect_sst_refs(c, refs);
                collect_sst_refs(t, refs);
                collect_sst_refs(e, refs);
            }
            Base::Match(s, arms) => {
                collect_sst_refs(s, refs);
                for a in arms {
                    collect_sst_refs(&a.body, refs);
                }
            }
            Base::Restart { body, arms } => {
                collect_sst_refs(body, refs);
                for a in arms {
                    collect_sst_refs(&a.body, refs);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_sst_refs(body, refs);
                for a in arms {
                    collect_sst_refs(&a.effect, refs);
                    collect_sst_refs(&a.body, refs);
                }
            }
        },
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => collect_sst_refs(&sl.body, refs),
        SST::ScopedModule(sm) => collect_sst_refs(&sm.body, refs),
        SST::ScopedHandle(sh) => {
            collect_sst_refs(&sh.body, refs);
            for a in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &a.matcher {
                    collect_sst_refs(eff, refs);
                }
                collect_sst_refs(&a.body, refs);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_sst_refs(&sr.body, refs);
            for a in &sr.arms {
                collect_sst_refs(&a.body, refs);
            }
        }
    }
}
