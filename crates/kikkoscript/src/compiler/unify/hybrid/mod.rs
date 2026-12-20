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
        self.ty_contains_union_inner(ty, &mut visited)
    }

    fn ty_contains_union_inner(&self, ty: &Ty, visited: &mut HashSet<crate::common::TyVarId>) -> bool {
        match self.prune_ty(ty) {
            Ty::Union(_)
            | Ty::Intersection(_)
            | Ty::Neg(_)
            | Ty::Singleton(_)
            | Ty::Never => true,
            Ty::Var(id) => {
                if !visited.insert(id) {
                    return false;
                }
                if let Some(rc) = self.record_constraint_of(id) {
                    if rc
                        .fields
                        .values()
                        .any(|v| self.ty_contains_union_inner(v, visited))
                    {
                        return true;
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        if self.ty_contains_union_inner(hom, visited) {
                            return true;
                        }
                    }
                }
                false
            }
            Ty::Tuple(xs) => xs.iter().any(|x| self.ty_contains_union_inner(x, visited)),
            Ty::List(e) | Ty::Set(e) => self.ty_contains_union_inner(&e, visited),
            Ty::Map(k, v) => {
                self.ty_contains_union_inner(&k, visited)
                    || self.ty_contains_union_inner(&v, visited)
            }
            Ty::Function { arg, ret, .. } => {
                self.ty_contains_union_inner(&arg, visited)
                    || self.ty_contains_union_inner(&ret, visited)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields
                    .values()
                    .any(|v| self.ty_contains_union_inner(v, visited))
            }
            Ty::Named(name, args) => {
                self.is_unsealed_bidirectional_opaque(&name)
                    || args
                        .iter()
                        .any(|a| self.ty_contains_union_inner(a, visited))
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_contains_union_inner(&arg, visited)
                    || self.ty_contains_union_inner(&ret, visited)
            }
            _ => false,
        }
    }

    /// Widens a singleton literal (`"a"`, `0`, `True`) or cofinite refinement
    /// (`String & not "a"`, `Int & not 0`) to its primitive base type for
    /// arithmetic/equality/comparison operator checks.
    pub(super) fn widen_singleton_or_refinement(&self, ty: &Ty) -> Ty {
        match self.prune_ty(ty) {
            Ty::Singleton(s) => s.base_ty(),
            Ty::Intersection(members) => {
                let positives: Vec<Ty> = members
                    .iter()
                    .filter(|m| !matches!(m, Ty::Neg(_)))
                    .cloned()
                    .collect();
                if positives.len() == 1 {
                    self.widen_singleton_or_refinement(&positives[0])
                } else {
                    Ty::Intersection(members)
                }
            }
            Ty::Union(members) if !members.is_empty() => {
                let first = self.widen_singleton_or_refinement(&members[0]);
                if matches!(first, Ty::Int | Ty::String | Ty::Bool | Ty::Keyword)
                    && members[1..]
                        .iter()
                        .all(|m| self.widen_singleton_or_refinement(m) == first)
                {
                    first
                } else {
                    Ty::Union(members)
                }
            }
            other => other,
        }
    }

    /// Recursively widens singletons and cofinite refinements (`"a"` -> `String`,
    /// `True` -> `Bool`, `Int & not 0` -> `Int`) in covariant positions so a
    /// subtype argument can soundly satisfy an invariant HM polymorphic callee
    /// such as `assert-eq : (a, a) -> ()` when exact unification fails.
    pub(super) fn widen_set_types_deep(&self, ty: &Ty) -> Ty {
        match self.prune_ty(ty) {
            Ty::Singleton(s) => s.base_ty(),
            Ty::Intersection(members) => {
                let positives: Vec<Ty> = members
                    .iter()
                    .filter(|m| !matches!(m, Ty::Neg(_)))
                    .cloned()
                    .collect();
                if positives.len() == 1 {
                    self.widen_set_types_deep(&positives[0])
                } else {
                    Ty::Intersection(members)
                }
            }
            Ty::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| self.widen_set_types_deep(x)).collect()),
            Ty::List(e) => Ty::List(Box::new(self.widen_set_types_deep(&e))),
            Ty::Set(e) => Ty::Set(Box::new(self.widen_set_types_deep(&e))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(self.widen_set_types_deep(&k)),
                Box::new(self.widen_set_types_deep(&v)),
            ),
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                let mapped = fields
                    .into_iter()
                    .map(|(k, v)| (k, self.widen_set_types_deep(&v)))
                    .collect();
                Ty::Record(FieldRow::from_fields(mapped, tail))
            }
            Ty::Union(members) if !members.is_empty() => {
                let first = self.widen_singleton_or_refinement(&members[0]);
                if matches!(first, Ty::Int | Ty::String | Ty::Bool | Ty::Keyword)
                    && members[1..]
                        .iter()
                        .all(|m| self.widen_singleton_or_refinement(m) == first)
                {
                    first
                } else {
                    Ty::Union(members)
                }
            }
            other => other,
        }
    }

    /// Returns `true` if `ty` contains any function with a closed (exact) effect row
    /// (`/ {}`, `/ <>`, `/ <Ask>`), which requires covariant effect-row checking.
    pub(super) fn ty_has_closed_effect(&self, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        self.ty_has_closed_effect_inner(ty, &mut visited)
    }

    fn ty_has_closed_effect_inner(
        &self,
        ty: &Ty,
        visited: &mut HashSet<crate::common::TyVarId>,
    ) -> bool {
        match self.prune_ty(ty) {
            Ty::Var(id) => {
                if !visited.insert(id) {
                    return false;
                }
                if let Some(rc) = self.record_constraint_of(id) {
                    if rc
                        .fields
                        .values()
                        .any(|v| self.ty_has_closed_effect_inner(v, visited))
                    {
                        return true;
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        if self.ty_has_closed_effect_inner(hom, visited) {
                            return true;
                        }
                    }
                }
                false
            }
            Ty::Union(ms) | Ty::Intersection(ms) => ms
                .iter()
                .any(|m| self.ty_has_closed_effect_inner(m, visited)),
            Ty::Neg(inner) => self.ty_has_closed_effect_inner(&inner, visited),
            Ty::Tuple(xs) => xs
                .iter()
                .any(|x| self.ty_has_closed_effect_inner(x, visited)),
            Ty::List(e) | Ty::Set(e) => self.ty_has_closed_effect_inner(&e, visited),
            Ty::Map(k, v) => {
                self.ty_has_closed_effect_inner(&k, visited)
                    || self.ty_has_closed_effect_inner(&v, visited)
            }
            Ty::Function { arg, ret, effect } => {
                let (_, tail) = self.flatten_effect_row(&effect);
                tail.is_none()
                    || self.ty_has_closed_effect_inner(&arg, visited)
                    || self.ty_has_closed_effect_inner(&ret, visited)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields
                    .values()
                    .any(|v| self.ty_has_closed_effect_inner(v, visited))
            }
            Ty::Named(_, args) => args
                .iter()
                .any(|a| self.ty_has_closed_effect_inner(a, visited)),
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_closed_effect_inner(&arg, visited)
                    || self.ty_has_closed_effect_inner(&ret, visited)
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
