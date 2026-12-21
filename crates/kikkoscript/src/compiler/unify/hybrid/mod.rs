//! Dotty-style Hybrid B opt-in set-theoretic unions (`A | B`) and flow-sensitive
//! occurrence typing inside [`Unifier`].
//!
//! Unlike Polar Algebraic Subtyping (`Simple-Sub` / Hybrid A), Hybrid B keeps
//! strict Hindley-Milner inference by default: unannotated branch mismatches
//! (`if flag then 443 else "8080"`) remain immediate compile errors. Unions
//! are introduced only through explicit type annotations (`Int | String`,
//! `String | [String]`, `Map String (Int | String)`), verified bidirectionally,
//! and safely narrowed via `is-*` type predicates (including `not` and `and`
//! guards) and Castagna-style structural pattern subtraction in `if` and `match`.

use crate::{
    common::{
        Builtin,
        Span, Spanned,
        FieldRow, Ty,
    },
    compat::*,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, SST},
    },
};

mod check;
mod narrow;
mod subtype;

pub(in crate::compiler::unify) use subtype::RepWalkCtx;
use narrow::is_bool_lit;
use super::Unifier;

/// Parameter variance for declared algebraic data types (`type Foo a = ...`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::compiler::unify) enum Variance {
    /// Type parameter never appears (phantom): both `Foo A <: Foo B` and `Foo B <: Foo A`.
    Bivariant,
    /// Type parameter appears only in positive/output positions (`Foo A <: Foo B` iff `A <: B`).
    Covariant,
    /// Type parameter appears only in negative/function-input positions (`Foo A <: Foo B` iff `B <: A`).
    Contravariant,
    /// Type parameter appears in both positive and negative positions (`Foo A <: Foo B` iff `A ~ B`).
    Invariant,
}

impl Variance {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Variance::Bivariant, x) | (x, Variance::Bivariant) => x,
            (Variance::Covariant, Variance::Covariant) => Variance::Covariant,
            (Variance::Contravariant, Variance::Contravariant) => Variance::Contravariant,
            _ => Variance::Invariant,
        }
    }

    fn flip(self) -> Self {
        match self {
            Variance::Bivariant => Variance::Bivariant,
            Variance::Covariant => Variance::Contravariant,
            Variance::Contravariant => Variance::Covariant,
            Variance::Invariant => Variance::Invariant,
        }
    }

    fn compose(outer: Self, inner: Self) -> Self {
        match outer {
            Variance::Bivariant => Variance::Bivariant,
            Variance::Covariant => inner,
            Variance::Contravariant => inner.flip(),
            Variance::Invariant => match inner {
                Variance::Bivariant => Variance::Bivariant,
                _ => Variance::Invariant,
            },
        }
    }
}


/// Runtime type-test predicates recognized for flow-sensitive occurrence typing
/// inside `if` conditions and `match` guards.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TypePred {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    Keyword,
    List,
    Record,
    Map,
    Set,
    Bytes,
    FloatArray,
    Regex,
}

impl TypePred {
    pub(super) fn from_builtin(b: Builtin) -> Option<Self> {
        match b {
            Builtin::IsUnit => Some(TypePred::Unit),
            Builtin::IsInt => Some(TypePred::Int),
            Builtin::IsFloat => Some(TypePred::Float),
            Builtin::IsRat => Some(TypePred::Rat),
            Builtin::IsBool => Some(TypePred::Bool),
            Builtin::IsString => Some(TypePred::String),
            Builtin::IsKeyword => Some(TypePred::Keyword),
            Builtin::IsList => Some(TypePred::List),
            Builtin::IsRecord => Some(TypePred::Record),
            Builtin::IsMap => Some(TypePred::Map),
            Builtin::IsSet => Some(TypePred::Set),
            Builtin::IsBytes => Some(TypePred::Bytes),
            Builtin::IsFloatArray => Some(TypePred::FloatArray),
            Builtin::IsRegex => Some(TypePred::Regex),
            _ => None,
        }
    }

    pub(super) fn label(self) -> &'static str {
        match self {
            TypePred::Unit => "Unit",
            TypePred::Int => "Int",
            TypePred::Float => "Float",
            TypePred::Rat => "Rat",
            TypePred::Bool => "Bool",
            TypePred::String => "String",
            TypePred::Keyword => "Keyword",
            TypePred::List => "List",
            TypePred::Record => "Record",
            TypePred::Map => "Map",
            TypePred::Set => "Set",
            TypePred::Bytes => "Bytes",
            TypePred::FloatArray => "F64Array",
            TypePred::Regex => "Regex",
        }
    }

    pub(super) fn primitive_ty(self) -> Option<Ty> {
        match self {
            TypePred::Unit => Some(Ty::Unit),
            TypePred::Int => Some(Ty::Int),
            TypePred::Float => Some(Ty::Float),
            TypePred::Rat => Some(Ty::Rat),
            TypePred::Bool => Some(Ty::Bool),
            TypePred::String => Some(Ty::String),
            TypePred::Keyword => Some(Ty::Keyword),
            TypePred::Bytes => Some(Ty::Bytes),
            TypePred::FloatArray => Some(Ty::FloatArray),
            TypePred::Regex => Some(Ty::Regex),
            TypePred::List | TypePred::Record | TypePred::Map | TypePred::Set => None,
        }
    }
}

/// Extracted flow-sensitive guard fact from an `if` condition or `match` guard.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct AtomicGuard {
    pub(super) sym: UniqueSymbol,
    pub(super) pred: TypePred,
    /// `false` for `is-* x`; `true` for `not (is-* x)`.
    pub(super) negated: bool,
}

/// Describes what narrowing is sound in the `then` and `else` branches.
#[derive(Debug, Clone)]
pub(super) struct GuardNarrowing {
    /// Atomic guards guaranteed true when the condition succeeds (`then` branch).
    pub(super) then_guards: Vec<(AtomicGuard, Span)>,
    /// Optional exact guard whose negation is guaranteed true when the condition
    /// fails (`else` branch). Only populated for a single non-conjunctive guard
    /// (`is-* x` or `not (is-* x)`), never for `and a b`.
    pub(super) else_guard: Option<(AtomicGuard, Span)>,
}

impl Unifier {
    /// Extracts a single `is-* x` or `not (is-* x)` atomic guard.
    pub(self) fn extract_atomic_guard(&self, cond: &Spanned<SST>) -> Option<(AtomicGuard, Span)> {
        match &cond.item {
            SST::Base(Base::Call(fun, arg)) => match &fun.item {
                SST::Base(Base::Builtin(b)) => {
                    let pred = TypePred::from_builtin(*b)?;
                    if let SST::Base(Base::Symbol(sym)) = &arg.item {
                        Some((
                            AtomicGuard {
                                sym: *sym,
                                pred,
                                negated: false,
                            },
                            cond.span.clone(),
                        ))
                    } else {
                        None
                    }
                }
                SST::Base(Base::Symbol(fn_sym)) if self.scopes.prelude_not_sym == Some(*fn_sym) => {
                    let (mut inner, span) = self.extract_atomic_guard(arg)?;
                    inner.negated = !inner.negated;
                    Some((inner, span))
                }
                _ => None,
            },
            // Support inlined negation `if inner then False else True`.
            SST::Base(Base::If(inner, then_b, else_b))
                if is_bool_lit(&then_b.item, false) && is_bool_lit(&else_b.item, true) =>
            {
                let (mut g, span) = self.extract_atomic_guard(inner)?;
                g.negated = !g.negated;
                Some((g, span))
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.extract_atomic_guard(&stmts[0])
            }
            _ => None,
        }
    }

    /// Extracts flow-sensitive narrowing facts from `is-* x`, `not (is-* x)`,
    /// and conjunctive `and (is-* x) cond2` (which expands to
    /// `if c1 then c2 else False`).
    pub(self) fn extract_guard_narrowing(&self, cond: &Spanned<SST>) -> Option<GuardNarrowing> {
        if let Some((g, span)) = self.extract_atomic_guard(cond) {
            let flipped = AtomicGuard {
                sym: g.sym,
                pred: g.pred,
                negated: !g.negated,
            };
            return Some(GuardNarrowing {
                then_guards: vec![(g, span.clone())],
                else_guard: Some((flipped, span)),
            });
        }

        // Conjunctive `c1 and c2` lowers to `if c1 then c2 else False`.
        let mut then_guards = Vec::new();
        self.collect_conjunctive_guards(cond, &mut then_guards);
        if then_guards.is_empty() {
            None
        } else {
            Some(GuardNarrowing {
                then_guards,
                else_guard: None,
            })
        }
    }

    fn collect_conjunctive_guards(&self, cond: &Spanned<SST>, out: &mut Vec<(AtomicGuard, Span)>) {
        if let Some(atom) = self.extract_atomic_guard(cond) {
            out.push(atom);
            return;
        }
        match &cond.item {
            SST::Base(Base::If(c1, c2, else_b)) if is_bool_lit(&else_b.item, false) => {
                self.collect_conjunctive_guards(c1, out);
                self.collect_conjunctive_guards(c2, out);
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.collect_conjunctive_guards(&stmts[0], out);
            }
            _ => {}
        }
    }

    /// Returns `true` if `ty` (after pruning links) contains any set-theoretic
    /// construct (`Union`, `Intersection`, `Neg`, `Singleton`, or `Never`).
    pub(super) fn ty_contains_union(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_contains_union_inner(ty, &mut visited, &mut visited_row, 0)
    }

    fn ty_contains_union_inner(
        &self,
        ty: &Ty,
        visited: &mut HashSet<crate::common::TyVarId>,
        visited_row: &mut HashSet<crate::common::RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > crate::compiler::unify::MAX_TY_WALK_DEPTH {
            return false;
        }
        match ty {
            Ty::Union(_)
            | Ty::Intersection(_)
            | Ty::Neg(_)
            | Ty::Singleton(_)
            | Ty::Never => true,
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(crate::compiler::unify::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(crate::compiler::unify::TyVarState::Link(target)) => {
                            return self.ty_contains_union_inner(
                                target,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        Some(crate::compiler::unify::TyVarState::Unbound {
                            record: Some(rc), ..
                        }) => {
                            if rc.fields.values().any(|v| {
                                self.ty_contains_union_inner(v, visited, visited_row, depth + 1)
                            }) {
                                return true;
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                if self.ty_contains_union_inner(
                                    hom,
                                    visited,
                                    visited_row,
                                    depth + 1,
                                ) {
                                    return true;
                                }
                            }
                            return false;
                        }
                        _ => return false,
                    }
                }
            }
            Ty::Tuple(xs) => xs
                .iter()
                .any(|x| self.ty_contains_union_inner(x, visited, visited_row, depth + 1)),
            Ty::List(e) | Ty::Set(e) => {
                self.ty_contains_union_inner(e, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_contains_union_inner(k, visited, visited_row, depth + 1)
                    || self.ty_contains_union_inner(v, visited, visited_row, depth + 1)
            }
            Ty::Function { arg, ret, .. } => {
                self.ty_contains_union_inner(arg, visited, visited_row, depth + 1)
                    || self.ty_contains_union_inner(ret, visited, visited_row, depth + 1)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_contains_union_inner(v, visited, visited_row, depth + 1) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(crate::compiler::unify::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(crate::compiler::unify::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_contains_union_inner(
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
            Ty::Named(name, args) => {
                self.is_unsealed_bidirectional_opaque(name)
                    || args
                        .iter()
                        .any(|a| self.ty_contains_union_inner(a, visited, visited_row, depth + 1))
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_contains_union_inner(arg, visited, visited_row, depth + 1)
                    || self.ty_contains_union_inner(ret, visited, visited_row, depth + 1)
            }
            _ => false,
        }
    }

    fn clone_ty_budgeted(ty: &Ty, budget: &mut usize) -> Result<Ty, ()> {
        let cost = crate::common::ty_node_count_capped(ty, (*budget).saturating_add(1));
        if cost > *budget {
            *budget = 0;
            return Err(());
        }
        *budget -= cost;
        Ok(ty.clone())
    }

    fn prune_ty_or_err(&self, ty: &Ty, budget: &mut usize) -> Result<Ty, ()> {
        let mut cur = ty;
        while let Ty::Var(id) = cur {
            if *budget == 0 {
                return Err(());
            }
            *budget -= 1;
            match self.arena.ty_vars.get(id.0) {
                Some(crate::compiler::unify::TyVarState::Link(next)) => cur = next,
                _ => return Ok(Ty::Var(*id)),
            }
        }
        Self::clone_ty_budgeted(cur, budget)
    }

    /// Widens a singleton literal (`"a"`, `0`, `True`) or cofinite refinement
    /// (`String & not "a"`, `Int & not 0`) to its primitive base type for
    /// arithmetic/equality/comparison operator checks.
    pub(super) fn widen_singleton_or_refinement(&self, ty: &Ty) -> Ty {
        let mut memo: HashMap<crate::common::TyVarId, Option<Ty>> = HashMap::new();
        let mut budget = 20_000usize;
        match self.widen_singleton_or_refinement_inner(ty, &mut memo, &mut budget, 0) {
            Ok(Some(widened)) => widened,
            Ok(None) => self.prune_ty_or_err(ty, &mut budget).unwrap_or_else(|()| ty.clone()),
            Err(()) => ty.clone(),
        }
    }

    fn widen_singleton_or_refinement_inner(
        &self,
        ty: &Ty,
        memo: &mut HashMap<crate::common::TyVarId, Option<Ty>>,
        budget: &mut usize,
        depth: usize,
    ) -> Result<Option<Ty>, ()> {
        if *budget == 0 || depth > crate::compiler::unify::MAX_TY_WALK_DEPTH {
            return Err(());
        }
        *budget -= 1;
        match ty {
            Ty::Int | Ty::String | Ty::Bool | Ty::Keyword => Ok(Some(ty.clone())),
            Ty::Singleton(s) => Ok(Some(s.base_ty())),
            Ty::Var(start_id) => {
                if let Some(entry) = memo.get(start_id) {
                    return match entry {
                        Some(cached) => Self::clone_ty_budgeted(cached, budget).map(Some),
                        None => Ok(None),
                    };
                }
                memo.insert(*start_id, None);
                match self.arena.ty_vars.get(start_id.0) {
                    Some(crate::compiler::unify::TyVarState::Link(target)) => {
                        let res = self.widen_singleton_or_refinement_inner(
                            target,
                            memo,
                            budget,
                            depth + 1,
                        )?;
                        if let Some(ref widened) = res {
                            if crate::common::ty_node_count_capped(widened, 65) <= 64 {
                                memo.insert(*start_id, Some(widened.clone()));
                            }
                        }
                        Ok(res)
                    }
                    _ => Ok(None),
                }
            }
            Ty::Intersection(members) => {
                let mut single_pos: Option<&Ty> = None;
                let mut pos_count = 0usize;
                for m in members {
                    if !matches!(m, Ty::Neg(_)) {
                        pos_count += 1;
                        if pos_count == 1 {
                            single_pos = Some(m);
                        } else {
                            break;
                        }
                    }
                }
                if pos_count == 1 {
                    if let Some(pos_ty) = single_pos {
                        if let Some(w) = self.widen_singleton_or_refinement_inner(
                            pos_ty,
                            memo,
                            budget,
                            depth + 1,
                        )? {
                            return Ok(Some(w));
                        }
                        return self.prune_ty_or_err(pos_ty, budget).map(Some);
                    }
                }
                Ok(None)
            }
            Ty::Union(members) if !members.is_empty() => {
                let Some(first) = self.widen_singleton_or_refinement_inner(
                    &members[0],
                    memo,
                    budget,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if !matches!(first, Ty::Int | Ty::String | Ty::Bool | Ty::Keyword) {
                    return Ok(None);
                }
                for m in &members[1..] {
                    match self.widen_singleton_or_refinement_inner(m, memo, budget, depth + 1)? {
                        Some(mt) if mt == first => {}
                        _ => return Ok(None),
                    }
                }
                Ok(Some(first))
            }
            _ => Ok(None),
        }
    }

    /// Recursively widens singletons and cofinite refinements (`"a"` -> `String`,
    /// `True` -> `Bool`, `Int & not 0` -> `Int`) in covariant positions so a
    /// subtype argument can soundly satisfy an invariant HM polymorphic callee
    /// such as `assert-eq : (a, a) -> ()` when exact unification fails.
    /// Returns `None` when nothing widened or the traversal budget was reached,
    /// avoiding unbudgeted deep clones of already-materialized compound types.
    pub(super) fn widen_set_types_deep_opt(&self, ty: &Ty) -> Option<Ty> {
        if !self.ty_contains_union(ty) {
            return None;
        }
        let mut budget = 20_000usize;
        let mut singleton_memo: HashMap<crate::common::TyVarId, Option<Ty>> = HashMap::new();
        self.widen_set_types_deep_bounded(ty, &mut singleton_memo, &mut budget, 0)
            .ok()
            .flatten()
    }

    fn widen_set_types_deep_bounded(
        &self,
        ty: &Ty,
        singleton_memo: &mut HashMap<crate::common::TyVarId, Option<Ty>>,
        budget: &mut usize,
        depth: usize,
    ) -> Result<Option<Ty>, ()> {
        if *budget == 0 || depth > crate::compiler::unify::MAX_TY_WALK_DEPTH {
            return Err(());
        }
        *budget -= 1;
        let mut cur = ty;
        while let Ty::Var(id) = cur {
            if *budget == 0 {
                return Err(());
            }
            *budget -= 1;
            match self.arena.ty_vars.get(id.0) {
                Some(crate::compiler::unify::TyVarState::Link(next)) => cur = next,
                _ => return Ok(None),
            }
        }
        match cur {
            Ty::Singleton(s) => Ok(Some(s.base_ty())),
            Ty::Intersection(members) => {
                let mut single_pos: Option<&Ty> = None;
                let mut pos_count = 0usize;
                for m in members {
                    if !matches!(m, Ty::Neg(_)) {
                        pos_count += 1;
                        if pos_count == 1 {
                            single_pos = Some(m);
                        } else {
                            break;
                        }
                    }
                }
                if pos_count == 1 {
                    if let Some(pos_ty) = single_pos {
                        if let Some(w) = self.widen_set_types_deep_bounded(
                            pos_ty,
                            singleton_memo,
                            budget,
                            depth + 1,
                        )? {
                            return Ok(Some(w));
                        }
                        return self.prune_ty_or_err(pos_ty, budget).map(Some);
                    }
                }
                Ok(None)
            }
            Ty::Tuple(xs) => {
                let mut results: Vec<Option<Ty>> = Vec::with_capacity(xs.len());
                let mut any_changed = false;
                for x in xs {
                    let w = self.widen_set_types_deep_bounded(
                        x,
                        singleton_memo,
                        budget,
                        depth + 1,
                    )?;
                    any_changed |= w.is_some();
                    results.push(w);
                }
                if !any_changed {
                    return Ok(None);
                }
                let mut out = Vec::with_capacity(xs.len());
                for (x, w) in xs.iter().zip(results) {
                    match w {
                        Some(wt) => out.push(wt),
                        None => out.push(Self::clone_ty_budgeted(x, budget)?),
                    }
                }
                Ok(Some(Ty::Tuple(out)))
            }
            Ty::List(e) => Ok(self
                .widen_set_types_deep_bounded(e, singleton_memo, budget, depth + 1)?
                .map(|w| Ty::List(Box::new(w)))),
            Ty::Set(e) => Ok(self
                .widen_set_types_deep_bounded(e, singleton_memo, budget, depth + 1)?
                .map(|w| Ty::Set(Box::new(w)))),
            Ty::Map(k, v) => {
                let wk = self.widen_set_types_deep_bounded(k, singleton_memo, budget, depth + 1)?;
                let wv = self.widen_set_types_deep_bounded(v, singleton_memo, budget, depth + 1)?;
                if wk.is_none() && wv.is_none() {
                    return Ok(None);
                }
                let nk = match wk {
                    Some(w) => w,
                    None => Self::clone_ty_budgeted(k, budget)?,
                };
                let nv = match wv {
                    Some(w) => w,
                    None => Self::clone_ty_budgeted(v, budget)?,
                };
                Ok(Some(Ty::Map(Box::new(nk), Box::new(nv))))
            }
            Ty::Record(row) => {
                let mut fields: BTreeMap<&str, &Ty> = BTreeMap::new();
                let mut cur_row = row;
                let tail = loop {
                    if *budget == 0 {
                        return Err(());
                    }
                    *budget -= 1;
                    match cur_row {
                        FieldRow::Empty => break None,
                        FieldRow::Extend { label, ty: fty, tail } => {
                            fields.entry(label.as_str()).or_insert(fty.as_ref());
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                            Some(crate::compiler::unify::RowVarState::LinkField(next)) => {
                                cur_row = next;
                            }
                            _ => break Some(*rv),
                        },
                    }
                };
                let mut results: Vec<(&str, &Ty, Option<Ty>)> = Vec::with_capacity(fields.len());
                let mut any_changed = false;
                for (k, v) in fields {
                    let w = self.widen_set_types_deep_bounded(
                        v,
                        singleton_memo,
                        budget,
                        depth + 1,
                    )?;
                    any_changed |= w.is_some();
                    results.push((k, v, w));
                }
                if !any_changed {
                    return Ok(None);
                }
                let mut mapped = BTreeMap::new();
                for (k, v, w) in results {
                    let nv = match w {
                        Some(wt) => wt,
                        None => Self::clone_ty_budgeted(v, budget)?,
                    };
                    mapped.insert(k.to_string(), nv);
                }
                Ok(Some(Ty::Record(FieldRow::from_fields(mapped, tail))))
            }
            Ty::Union(members) if !members.is_empty() => {
                let Some(first) = self.widen_singleton_or_refinement_inner(
                    &members[0],
                    singleton_memo,
                    budget,
                    depth + 1,
                )?
                else {
                    return Ok(None);
                };
                if !matches!(first, Ty::Int | Ty::String | Ty::Bool | Ty::Keyword) {
                    return Ok(None);
                }
                for m in &members[1..] {
                    match self.widen_singleton_or_refinement_inner(
                        m,
                        singleton_memo,
                        budget,
                        depth + 1,
                    )? {
                        Some(mt) if mt == first => {}
                        _ => return Ok(None),
                    }
                }
                Ok(Some(first))
            }
            _ => Ok(None),
        }
    }

    /// Returns `true` if `ty` contains any function with a closed (exact) effect row
    /// (`/ {}`, `/ <>`, `/ <Ask>`), which requires covariant effect-row checking.
    pub(super) fn ty_has_closed_effect(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.ty_has_closed_effect_inner(ty, &mut visited, &mut visited_row, 0)
    }

    fn ty_has_closed_effect_inner(
        &self,
        ty: &Ty,
        visited: &mut HashSet<crate::common::TyVarId>,
        visited_row: &mut HashSet<crate::common::RowVarId>,
        depth: usize,
    ) -> bool {
        if depth > crate::compiler::unify::MAX_TY_WALK_DEPTH {
            return false;
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited.insert(cur_id) {
                        return false;
                    }
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(crate::compiler::unify::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(crate::compiler::unify::TyVarState::Link(target)) => {
                            return self.ty_has_closed_effect_inner(
                                target,
                                visited,
                                visited_row,
                                depth + 1,
                            );
                        }
                        Some(crate::compiler::unify::TyVarState::Unbound {
                            record: Some(rc), ..
                        }) => {
                            if rc.fields.values().any(|v| {
                                self.ty_has_closed_effect_inner(v, visited, visited_row, depth + 1)
                            }) {
                                return true;
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                if self.ty_has_closed_effect_inner(
                                    hom,
                                    visited,
                                    visited_row,
                                    depth + 1,
                                ) {
                                    return true;
                                }
                            }
                            return false;
                        }
                        _ => return false,
                    }
                }
            }
            Ty::Union(ms) | Ty::Intersection(ms) => ms
                .iter()
                .any(|m| self.ty_has_closed_effect_inner(m, visited, visited_row, depth + 1)),
            Ty::Neg(inner) => self.ty_has_closed_effect_inner(inner, visited, visited_row, depth + 1),
            Ty::Tuple(xs) => xs
                .iter()
                .any(|x| self.ty_has_closed_effect_inner(x, visited, visited_row, depth + 1)),
            Ty::List(e) | Ty::Set(e) => {
                self.ty_has_closed_effect_inner(e, visited, visited_row, depth + 1)
            }
            Ty::Map(k, v) => {
                self.ty_has_closed_effect_inner(k, visited, visited_row, depth + 1)
                    || self.ty_has_closed_effect_inner(v, visited, visited_row, depth + 1)
            }
            Ty::Function { arg, ret, effect } => {
                let (_, tail) = self.flatten_effect_row(effect);
                tail.is_none()
                    || self.ty_has_closed_effect_inner(arg, visited, visited_row, depth + 1)
                    || self.ty_has_closed_effect_inner(ret, visited, visited_row, depth + 1)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => return false,
                        FieldRow::Extend { ty: v, tail, .. } => {
                            if self.ty_has_closed_effect_inner(v, visited, visited_row, depth + 1) {
                                return true;
                            }
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                return false;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(crate::compiler::unify::RowVarState::LinkField(next)) => {
                                    cur_row = next;
                                }
                                Some(crate::compiler::unify::RowVarState::UnboundField {
                                    homogeneous: Some(hom),
                                    ..
                                }) => {
                                    return self.ty_has_closed_effect_inner(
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
                .any(|a| self.ty_has_closed_effect_inner(a, visited, visited_row, depth + 1)),
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_closed_effect_inner(arg, visited, visited_row, depth + 1)
                    || self.ty_has_closed_effect_inner(ret, visited, visited_row, depth + 1)
            }
            _ => false,
        }
    }

    /// Returns `true` if checking/subtyping against `ty` should use bidirectional
    /// Hybrid B rules (either explicit unions, closed exact effect rows, or an
    /// unsealed opaque alias wrapping one).
    pub(super) fn ty_needs_bidirectional(&self, ty: &Ty) -> bool {
        if let Ty::Named(name, _) = self.prune_ty(ty) {
            if self.is_unsealed_bidirectional_opaque(&name) {
                return true;
            }
        }
        self.ty_contains_union(ty) || self.ty_has_closed_effect(ty)
    }
}
