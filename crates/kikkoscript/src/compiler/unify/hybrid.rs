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
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
        ty::{EffectRow, FieldRow, Scheme, SingletonTy, Ty, VarKind},
    },
    compat::*,
    compiler::{
        exhaust::{self, ArmGuardKind},
        syntax::{Note, Syntax},
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{Base, BinOp, MatchArm, Pattern, ScopedLambda, TypeExpr, UnaryOp, SST},
    },
};

/// Parameter variance for declared algebraic data types (`type Foo a = ...`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Variance {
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

use super::{
    IntersectionArmCtx, TypeDef, Unifier, MAX_HYBRID_BACKTRACK_DEPTH, MAX_HYBRID_CHECK_DEPTH,
    MAX_HYBRID_SUBTYPE_DEPTH, MAX_UNIFY_STEPS,
};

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
    fn extract_atomic_guard(&self, cond: &Spanned<SST>) -> Option<(AtomicGuard, Span)> {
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
                SST::Base(Base::Symbol(fn_sym)) if self.prelude_not_sym == Some(*fn_sym) => {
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
    fn extract_guard_narrowing(&self, cond: &Spanned<SST>) -> Option<GuardNarrowing> {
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
        match self.prune_ty(ty) {
            Ty::Union(_)
            | Ty::Intersection(_)
            | Ty::Neg(_)
            | Ty::Singleton(_)
            | Ty::Never => true,
            Ty::Tuple(xs) => xs.iter().any(|x| self.ty_contains_union(x)),
            Ty::List(e) | Ty::Set(e) => self.ty_contains_union(&e),
            Ty::Map(k, v) => self.ty_contains_union(&k) || self.ty_contains_union(&v),
            Ty::Function { arg, ret, .. } => {
                self.ty_contains_union(&arg) || self.ty_contains_union(&ret)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields.values().any(|v| self.ty_contains_union(v))
            }
            Ty::Named(name, args) => {
                self.is_unsealed_bidirectional_opaque(&name)
                    || args.iter().any(|a| self.ty_contains_union(a))
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_contains_union(&arg) || self.ty_contains_union(&ret)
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
        match self.prune_ty(ty) {
            Ty::Union(ms) | Ty::Intersection(ms) => {
                ms.iter().any(|m| self.ty_has_closed_effect(m))
            }
            Ty::Neg(inner) => self.ty_has_closed_effect(&inner),
            Ty::Tuple(xs) => xs.iter().any(|x| self.ty_has_closed_effect(x)),
            Ty::List(e) | Ty::Set(e) => self.ty_has_closed_effect(&e),
            Ty::Map(k, v) => self.ty_has_closed_effect(&k) || self.ty_has_closed_effect(&v),
            Ty::Function { arg, ret, effect } => {
                let (_, tail) = self.flatten_effect_row(&effect);
                tail.is_none()
                    || self.ty_has_closed_effect(&arg)
                    || self.ty_has_closed_effect(&ret)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields.values().any(|v| self.ty_has_closed_effect(v))
            }
            Ty::Named(_, args) => args.iter().any(|a| self.ty_has_closed_effect(a)),
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_has_closed_effect(&arg) || self.ty_has_closed_effect(&ret)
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

    /// Covariant effect-row subtyping `e1 <: e2`: every effect `e1` may perform
    /// must be permitted by `e2`, without mutating closed source rows (`{} <: <Ask>`
    /// and `<Eff-A> <: <Eff-A, Eff-B>` hold with zero mutation).
    ///
    /// When `self.strict_effect_match` is set (Pass 1 of union candidate search),
    /// rejects any match that would pollute an open `e1` row with extra effects
    /// from `e2`.
    pub(super) fn check_effect_subtype(
        &mut self,
        e1: &EffectRow,
        e2: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags1, tail1) = self.flatten_effect_row(e1);
        let (tags2, tail2) = self.flatten_effect_row(e2);
        let only1: BTreeSet<crate::common::ty::EffectTag> = tags1
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags2))
            .cloned()
            .collect();
        let only2: BTreeSet<crate::common::ty::EffectTag> = tags2
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags1))
            .cloned()
            .collect();

        let eff_err = |missing: &BTreeSet<crate::common::ty::EffectTag>| -> Syntax {
            let names: Vec<&str> = missing.iter().map(|t| t.name.as_str()).collect();
            Syntax::error(
                &format!(
                    "Effect mismatch: unhandled effect(s) `<{}>`",
                    names.join(", ")
                ),
                span,
            )
        };

        if self.strict_effect_match {
            if !only1.is_empty() {
                return Err(eff_err(&only1));
            }
            if tail1.is_some() && !only2.is_empty() {
                return Err(eff_err(&only2));
            }
            return match (tail1, tail2) {
                (None, _) => Ok(()),
                (Some(v1), None) => {
                    self.set_row_var(
                        v1,
                        super::RowVarState::LinkEffect(EffectRow::Empty),
                    );
                    Ok(())
                }
                (Some(_), Some(_)) => self.unify_effect_row(e1, e2, span),
            };
        }

        match (tail1, tail2) {
            (None, None) => {
                if only1.is_empty() {
                    Ok(())
                } else {
                    Err(eff_err(&only1))
                }
            }
            (None, Some(v2)) => {
                if only1.is_empty() {
                    Ok(())
                } else {
                    let v2_lvl = self.row_level(v2);
                    let fresh_id = crate::common::ty::RowVarId(self.row_vars.len());
                    self.row_vars
                        .push(super::RowVarState::UnboundEffect { level: v2_lvl });
                    self.set_row_var(
                        v2,
                        super::RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                    );
                    Ok(())
                }
            }
            (Some(v1), None) => {
                if !only1.is_empty() {
                    return Err(eff_err(&only1));
                }
                self.set_row_var(
                    v1,
                    super::RowVarState::LinkEffect(EffectRow::from_tags(only2, None)),
                );
                Ok(())
            }
            (Some(_), Some(_)) => self.unify_effect_row(e1, e2, span),
        }
    }

    fn ty_matches_pred(&self, ty: &Ty, pred: TypePred) -> bool {
        match (self.prune_ty(ty), pred) {
            (Ty::Unit, TypePred::Unit) => true,
            (Ty::Int | Ty::Singleton(SingletonTy::Int(_)), TypePred::Int) => true,
            (Ty::Float, TypePred::Float) => true,
            (Ty::Rat, TypePred::Rat) => true,
            (Ty::Bool | Ty::Singleton(SingletonTy::Bool(_)), TypePred::Bool) => true,
            (Ty::String | Ty::Singleton(SingletonTy::String(_)), TypePred::String) => true,
            (Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)), TypePred::Keyword) => true,
            (Ty::List(_), TypePred::List) => true,
            (Ty::Record(_), TypePred::Record) => true,
            (Ty::Map(_, _), TypePred::Map) => true,
            (Ty::Set(_), TypePred::Set) => true,
            (Ty::Bytes, TypePred::Bytes) => true,
            (Ty::FloatArray, TypePred::FloatArray) => true,
            (Ty::Regex, TypePred::Regex) => true,
            (Ty::Intersection(members), p) => members
                .iter()
                .any(|m| !matches!(m, Ty::Neg(_)) && self.ty_matches_pred(m, p)),
            _ => false,
        }
    }

    /// Formats a pinpointed set-theoretic type mismatch diagnostic. When
    /// checking inside a Castagna function intersection arm, names the exact
    /// failing arm index/signature, active narrowed input domain, and returned
    /// vs. expected type so the mistake is immediately actionable.
    pub(super) fn format_set_mismatch(&self, actual: &Ty, expected: &Ty, span: &Span) -> Syntax {
        let act_res = self.resolve_ty(actual);
        let exp_res = self.resolve_ty(expected);
        let precision_hint = match (&act_res, &exp_res) {
            (Ty::Bool, Ty::Singleton(SingletonTy::Bool(b))) => format!(
                " (cannot prove value is always `{}`)",
                if *b { "True" } else { "False" }
            ),
            (Ty::Int, Ty::Singleton(SingletonTy::Int(n))) => {
                format!(" (cannot prove integer is always `{}`)", n)
            }
            (Ty::String, Ty::Singleton(SingletonTy::String(_))) => {
                format!(" (cannot prove string is always `{}`)", exp_res)
            }
            (Ty::Keyword, Ty::Singleton(SingletonTy::Keyword(_))) => {
                format!(" (cannot prove keyword is always `{}`)", exp_res)
            }
            _ => String::new(),
        };
        if let Some(ref ctx) = self.intersection_arm_ctx {
            let input_label = match (&ctx.param_name, &ctx.active_input) {
                (Some(name), Some(inp)) => format!("`{} : {}`", name, self.resolve_ty(inp)),
                (None, Some(inp)) => format!("`{}`", self.resolve_ty(inp)),
                _ => String::new(),
            };
            let input_desc = if input_label.is_empty() {
                String::new()
            } else {
                format!("for input {}, ", input_label)
            };
            let reason = format!(
                "Intersection arm {} of {} `{}` failed: {}branch returns `{}` instead of expected `{}`{}",
                ctx.arm_index,
                ctx.total_arms,
                ctx.arm_sig,
                input_desc,
                act_res,
                exp_res,
                precision_hint
            );
            let primary_hint = format!(
                "returns `{}`{} (expected `{}`)",
                act_res,
                if input_label.is_empty() {
                    String::new()
                } else {
                    format!(" when input is {}", input_label)
                },
                exp_res
            );
            let mut err = Syntax::error_with_note(&reason, Note::new_with_hint(&primary_hint, span));
            if let Some(ref pat_span) = ctx.catchall_pat_span {
                if !input_label.is_empty() {
                    let pat_hint = format!(
                        "catch-all pattern intercepted {}; handle it in an earlier match arm",
                        input_label
                    );
                    err = err.add_note(Note::new_with_hint(&pat_hint, pat_span));
                }
            }
            if let Some(ref arm_span) = ctx.arm_span {
                let sig_hint = format!(
                    "required by intersection arm {} of {} `{}`",
                    ctx.arm_index, ctx.total_arms, ctx.arm_sig
                );
                err = err.add_note(Note::new_with_hint(&sig_hint, arm_span));
            }
            return err;
        }
        Syntax::error(
            &format!(
                "Type mismatch: expected `{}`, found `{}`{}",
                exp_res, act_res, precision_hint
            ),
            span,
        )
    }

    fn partition_union_by_pred(&self, members: &[Ty], pred: TypePred) -> (Vec<Ty>, Vec<Ty>) {
        let mut matched = Vec::new();
        let mut rest = Vec::new();
        for m in members {
            if self.ty_matches_pred(m, pred) {
                matched.push(m.clone());
            } else {
                rest.push(m.clone());
            }
        }
        (matched, rest)
    }

    /// Checks `actual <: expected` in Hybrid B mode with bounded WAM-trail
    /// backtracking, unification step metering, and recursion depth caps.
    pub(super) fn check_subtype(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.unify_steps += 1;
        if self.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking union subtype",
                span,
            ));
        }
        if self.hybrid_subtype_depth >= MAX_HYBRID_SUBTYPE_DEPTH {
            return Err(Syntax::error(
                "Union subtyping exceeded maximum recursion depth",
                span,
            ));
        }
        self.hybrid_subtype_depth += 1;
        let res = self.check_subtype_inner(actual, expected, span);
        self.hybrid_subtype_depth -= 1;
        res
    }

    fn check_subtype_inner(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        if !self.strict_effect_match
            && !self.ty_needs_bidirectional(actual)
            && !self.ty_needs_bidirectional(expected)
        {
            return self.unify(actual, expected, span);
        }

        let a = self.prune_ty(actual);
        let b = self.prune_ty(expected);

        match (a, b) {
            // Bottom type `Never` is a subtype of every type.
            (Ty::Never, _) => Ok(()),
            (lhs, Ty::Never) => Err(self.format_set_mismatch(&lhs, &Ty::Never, span)),

            // Right intersection: `lhs` must satisfy EVERY member of `rhs_members`.
            (lhs, Ty::Intersection(rhs_members)) => {
                if let Ty::Var(_) = lhs {
                    return self.unify(&lhs, &Ty::Intersection(rhs_members), span);
                }
                for m in &rhs_members {
                    self.check_subtype(&lhs, m, span)?;
                }
                Ok(())
            }

            // Passing a union/singleton/negation/intersection into a polymorphic type variable:
            // bind directly (`bind_ty_var` validates `Addable`/`Numeric`/`Fractional` vars).
            (lhs @ (Ty::Union(_) | Ty::Intersection(_) | Ty::Neg(_) | Ty::Singleton(_)), Ty::Var(v)) => {
                self.unify(&lhs, &Ty::Var(v), span)
            }

            // Left union: EVERY member of `lhs_members` must satisfy `rhs`.
            (Ty::Union(lhs_members), rhs) => {
                for m in &lhs_members {
                    self.check_subtype(m, &rhs, span)?;
                }
                Ok(())
            }

            // Literal singletons: `"a" <: "a"`, `"a" <: String`, `0 <: Int`, `True <: Bool`.
            (Ty::Singleton(s1), Ty::Singleton(s2)) => {
                if s1 == s2 {
                    Ok(())
                } else {
                    Err(self.format_set_mismatch(
                        &Ty::Singleton(s1),
                        &Ty::Singleton(s2),
                        span,
                    ))
                }
            }
            (Ty::Singleton(s), rhs) if s.base_ty() == rhs => Ok(()),
            (lhs @ (Ty::Bool | Ty::Int | Ty::String | Ty::Keyword), rhs @ Ty::Singleton(_)) => {
                Err(self.format_set_mismatch(&lhs, &rhs, span))
            }
            // Callable keyword subtyping: `:key <: Map Keyword v -> Option v / eff`.
            (
                Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)),
                Ty::Function { arg, ret, effect },
            ) => {
                let val_ty = self.fresh_ty_var(VarKind::Any);
                self.check_subtype(
                    &arg,
                    &Ty::Map(Box::new(Ty::Keyword), Box::new(val_ty.clone())),
                    span,
                )?;
                let opt_ty = self.option_ty(val_ty);
                self.check_subtype(&opt_ty, &ret, span)?;
                self.check_effect_subtype(&EffectRow::Empty, &effect, span)
            }
            // Callable set subtyping: `Set a <: a -> Bool / eff`.
            (Ty::Set(elem_ty), Ty::Function { arg, ret, effect }) => {
                self.check_subtype(&arg, &elem_ty, span)?;
                self.check_subtype(&Ty::Bool, &ret, span)?;
                self.check_effect_subtype(&EffectRow::Empty, &effect, span)
            }

            // Contravariant negation: `not A <: not B` iff `B <: A`.
            (Ty::Neg(a), Ty::Neg(b)) => self.check_subtype(&b, &a, span),
            // Right negation: `lhs <: not inner` iff `lhs & inner == Never`.
            (lhs, Ty::Neg(inner)) => {
                let res_lhs = self.resolve_ty(&lhs);
                let res_inner = self.resolve_ty(&inner);
                let overlap = Ty::intersection(vec![res_lhs.clone(), res_inner.clone()]);
                if matches!(overlap, Ty::Never) {
                    Ok(())
                } else {
                    Err(Syntax::error(
                        &format!(
                            "Type mismatch: `{}` violates `{}` (overlapping slice: `{}`)",
                            res_lhs,
                            Ty::neg(res_inner),
                            overlap
                        ),
                        span,
                    ))
                }
            }

            // Castagna arrow-intersection subtyping:
            // `(A1 -> B1) & ... & (An -> Bn) <: (A -> B / eff)` when `A` is covered
            // by `A1 | ... | An` and the resulting output `<: B`.
            (
                Ty::Intersection(lhs_members),
                Ty::Function {
                    arg: a2,
                    ret: r2,
                    effect: e2,
                },
            ) if lhs_members
                .iter()
                .all(|m| matches!(self.prune_ty(m), Ty::Function { .. })) =>
            {
                let out_ty =
                    self.apply_intersection_arrows(&lhs_members, &a2, &e2, span, span)?;
                self.check_subtype(&out_ty, &r2, span)
            }

            // Left intersection: holds if `lhs \ rhs == Never` or any conjunct `<: rhs`.
            (Ty::Intersection(lhs_members), rhs) => {
                let res_lhs = self.resolve_ty(&Ty::Intersection(lhs_members.clone()));
                let res_rhs = self.resolve_ty(&rhs);
                if matches!(Ty::subtract(&res_lhs, &res_rhs), Ty::Never) {
                    return Ok(());
                }
                for m in &lhs_members {
                    let mark = self.begin_trail();
                    if self.check_subtype(m, &rhs, span).is_ok() {
                        self.commit_trail(mark);
                        return Ok(());
                    }
                    self.rollback_trail(mark);
                }
                Err(self.format_set_mismatch(&res_lhs, &res_rhs, span))
            }

            // Right union: `lhs` must satisfy at least one member of `rhs_members`,
            // OR have empty set-theoretic residual `lhs \ Union(rhs_members) == Never`
            // (covering `Bool <: True | False`, `String <: "a" | (String & not "a")`,
            // and `Int <: 0 | (Int & not 0)`).
            (lhs, Ty::Union(rhs_members)) => {
                if let Ty::Var(_) = lhs {
                    return self.unify(&lhs, &Ty::Union(rhs_members), span);
                }
                if self.hybrid_backtrack_depth >= MAX_HYBRID_BACKTRACK_DEPTH {
                    return Err(Syntax::error(
                        "Union subtyping exceeded maximum backtracking depth",
                        span,
                    ));
                }
                self.hybrid_backtrack_depth += 1;
                let prev_strict = self.strict_effect_match;
                let mut matched = false;
                let mut budget_err: Option<Syntax> = None;

                let passes: &[bool] = if prev_strict { &[true] } else { &[true, false] };
                'passes: for &strict_pass in passes {
                    self.strict_effect_match = strict_pass;
                    for candidate in &rhs_members {
                        let mark = self.begin_trail();
                        match self.check_subtype(&lhs, candidate, span) {
                            Ok(()) => {
                                self.commit_trail(mark);
                                matched = true;
                                break 'passes;
                            }
                            Err(err) => {
                                self.rollback_trail(mark);
                                if err.reason.contains("exceeded") {
                                    budget_err = Some(err);
                                    break 'passes;
                                }
                            }
                        }
                    }
                }
                self.strict_effect_match = prev_strict;
                self.hybrid_backtrack_depth -= 1;
                if let Some(err) = budget_err {
                    return Err(err);
                }
                if matched {
                    Ok(())
                } else {
                    // Exact Castagna subtraction fallback for finite/partitioned domains.
                    let res_lhs = self.resolve_ty(&lhs);
                    let res_rhs = self.resolve_ty(&Ty::Union(rhs_members.clone()));
                    let residual = Ty::subtract(&res_lhs, &res_rhs);
                    if matches!(residual, Ty::Never) {
                        return Ok(());
                    }
                    if self.intersection_arm_ctx.is_some() {
                        return Err(self.format_set_mismatch(&res_lhs, &res_rhs, span));
                    }
                    let extra = if residual != res_lhs {
                        format!(" (uncovered slice: `{}`)", residual)
                    } else {
                        String::new()
                    };
                    Err(Syntax::error(
                        &format!(
                            "Type mismatch: `{}` is not a member of union `{}`{}",
                            res_lhs, res_rhs, extra
                        ),
                        span,
                    ))
                }
            }
            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => {
                self.check_subtype(&x, &y, span)
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.check_subtype(&k1, &k2, span)?;
                self.check_subtype(&v1, &v2, span)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.check_subtype(x, y, span)?;
                }
                Ok(())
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
                // Contravariant argument, covariant return, covariant effects.
                self.check_subtype(&a2, &a1, span)?;
                self.check_subtype(&r1, &r2, span)?;
                self.check_effect_subtype(&e1, &e2, span)
            }
            (Ty::Record(r1), Ty::Record(r2)) => {
                let (f1, t1) = self.flatten_field_row(&r1);
                let (f2, t2) = self.flatten_field_row(&r2);
                for (k, exp_ty) in &f2 {
                    match f1.get(k) {
                        Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if t1.is_some() {
                                self.unify(&Ty::Record(r1.clone()), &Ty::Record(r2.clone()), span)?;
                                return Ok(());
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` is missing required field `{}`",
                                    self.resolve_ty(&Ty::Record(r1)),
                                    k
                                ),
                                span,
                            ));
                        }
                    }
                }
                if t2.is_none() {
                    for k in f1.keys() {
                        if !f2.contains_key(k) {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                                    self.resolve_ty(&Ty::Record(r1)),
                                    k,
                                    self.resolve_ty(&Ty::Record(r2))
                                ),
                                span,
                            ));
                        }
                    }
                    if let Some(t1_rv) = t1 {
                        self.unify_field_row(&FieldRow::Var(t1_rv), &FieldRow::Empty, false, span)?;
                    }
                }
                Ok(())
            }
            (Ty::Variant(r1), Ty::Variant(r2)) => {
                let (f1, t1) = self.flatten_field_row(&r1);
                let (f2, t2) = self.flatten_field_row(&r2);
                for (tag, act_ty) in &f1 {
                    match f2.get(tag) {
                        Some(exp_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if t2.is_some() {
                                self.unify(
                                    &Ty::Variant(r1.clone()),
                                    &Ty::Variant(r2.clone()),
                                    span,
                                )?;
                                return Ok(());
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Variant `{}` has tag `{}` not present in `{}`",
                                    self.resolve_ty(&Ty::Variant(r1)),
                                    tag,
                                    self.resolve_ty(&Ty::Variant(r2))
                                ),
                                span,
                            ));
                        }
                    }
                }
                if t1.is_some() && t2.is_none() {
                    if let Some(t1_rv) = t1 {
                        self.unify_field_row(&FieldRow::Var(t1_rv), &FieldRow::Empty, false, span)?;
                    }
                }
                Ok(())
            }
            (Ty::Named(n1, a1), Ty::Named(n2, a2)) if n1 == n2 && a1.len() == a2.len() => {
                let variances = self.adt_param_variances(&n1);
                for ((x, y), var) in a1.iter().zip(a2.iter()).zip(variances.into_iter()) {
                    match var {
                        Variance::Bivariant => {}
                        Variance::Covariant => self.check_subtype(x, y, span)?,
                        Variance::Contravariant => self.check_subtype(y, x, span)?,
                        Variance::Invariant => self.unify(x, y, span)?,
                    }
                }
                Ok(())
            }
            (Ty::Named(n, args), rhs) => {
                if let Some(unsealed) = self.unseal_opaque_alias_ty(&n, &args) {
                    return self.check_subtype(&unsealed, &rhs, span);
                }
                if let Ty::Named(n2, a2) = &rhs {
                    if let Some(unsealed2) = self.unseal_opaque_alias_ty(n2, a2) {
                        return self.check_subtype(&Ty::Named(n, args), &unsealed2, span);
                    }
                }
                self.unify(&Ty::Named(n, args), &rhs, span)
            }
            (lhs, Ty::Named(n, args)) => {
                if let Some(unsealed) = self.unseal_opaque_alias_ty(&n, &args) {
                    return self.check_subtype(&lhs, &unsealed, span);
                }
                self.unify(&lhs, &Ty::Named(n, args), span)
            }
            (lhs, rhs) => self.unify(&lhs, &rhs, span),
        }
    }

    /// Computes exact parameter variance (`Bivariant`, `Covariant`,
    /// `Contravariant`, or `Invariant`) for declared ADT `adt_name` via a
    /// bounded least fixed-point over all ADTs in scope.
    ///
    /// Prevents the textbook soundness hole where `type Sink a = | Sink (a -> Int)`
    /// would falsely treat `Sink Int` as a subtype of `Sink (Int | String)`.
    fn adt_param_variances(&self, adt_name: &str) -> Vec<Variance> {
        let mut table: HashMap<String, Vec<Variance>> = HashMap::new();
        for (name, def) in &self.type_defs {
            match def {
                TypeDef::Adt(adt) => {
                    table.insert(name.clone(), vec![Variance::Bivariant; adt.params.len()]);
                }
                TypeDef::Alias {
                    params,
                    is_opaque: true,
                    ..
                }
                | TypeDef::Contract {
                    params,
                    is_opaque: true,
                    ..
                } => {
                    table.insert(name.clone(), vec![Variance::Bivariant; params.len()]);
                }
                TypeDef::Record(rec) if rec.is_opaque => {
                    table.insert(name.clone(), vec![Variance::Bivariant; rec.params.len()]);
                }
                _ => {}
            }
        }
        let max_iters = table.len().saturating_mul(4).saturating_add(4);
        for _ in 0..max_iters {
            let mut changed = false;
            for (name, def) in &self.type_defs {
                let next = match def {
                    TypeDef::Adt(adt) => {
                        let mut v = vec![Variance::Bivariant; adt.params.len()];
                        let param_map: HashMap<SharedSymbol, usize> = adt
                            .params
                            .iter()
                            .enumerate()
                            .map(|(i, s)| (*s, i))
                            .collect();
                        for payload in adt.constructors.values().flatten() {
                            self.collect_type_expr_variance(
                                &payload.item,
                                Variance::Covariant,
                                &param_map,
                                &table,
                                &mut v,
                                0,
                            );
                        }
                        v
                    }
                    TypeDef::Alias {
                        params,
                        target,
                        is_opaque: true,
                        ..
                    } => {
                        let mut v = vec![Variance::Bivariant; params.len()];
                        let param_map: HashMap<SharedSymbol, usize> = params
                            .iter()
                            .enumerate()
                            .map(|(i, s)| (*s, i))
                            .collect();
                        self.collect_type_expr_variance(
                            &target.item,
                            Variance::Covariant,
                            &param_map,
                            &table,
                            &mut v,
                            0,
                        );
                        v
                    }
                    TypeDef::Contract {
                        params,
                        base,
                        is_opaque: true,
                        ..
                    } => {
                        let mut v = vec![Variance::Bivariant; params.len()];
                        let param_map: HashMap<SharedSymbol, usize> = params
                            .iter()
                            .enumerate()
                            .map(|(i, s)| (*s, i))
                            .collect();
                        self.collect_type_expr_variance(
                            &base.item,
                            Variance::Covariant,
                            &param_map,
                            &table,
                            &mut v,
                            0,
                        );
                        v
                    }
                    TypeDef::Record(rec) if rec.is_opaque => {
                        let mut v = vec![Variance::Bivariant; rec.params.len()];
                        let param_map: HashMap<SharedSymbol, usize> = rec
                            .params
                            .iter()
                            .enumerate()
                            .map(|(i, s)| (*s, i))
                            .collect();
                        for (_, fte) in &rec.fields {
                            self.collect_type_expr_variance(
                                &fte.item,
                                Variance::Covariant,
                                &param_map,
                                &table,
                                &mut v,
                                0,
                            );
                        }
                        v
                    }
                    _ => continue,
                };
                if table.get(name) != Some(&next) {
                    table.insert(name.clone(), next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        table.remove(adt_name).unwrap_or_default()
    }

    fn collect_type_expr_variance(
        &self,
        te: &TypeExpr,
        polarity: Variance,
        param_map: &HashMap<SharedSymbol, usize>,
        table: &HashMap<String, Vec<Variance>>,
        out: &mut [Variance],
        depth: usize,
    ) {
        if depth > 32 {
            for slot in out.iter_mut() {
                *slot = Variance::Invariant;
            }
            return;
        }
        match te {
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
            TypeExpr::Var(sym) => {
                if let Some(&idx) = param_map.get(sym) {
                    out[idx] = out[idx].join(polarity);
                }
            }
            TypeExpr::Constrained { ty, .. } => {
                self.collect_type_expr_variance(&ty.item, polarity, param_map, table, out, depth + 1);
            }
            TypeExpr::Neg(inner) => {
                self.collect_type_expr_variance(
                    &inner.item,
                    polarity.flip(),
                    param_map,
                    table,
                    out,
                    depth + 1,
                );
            }
            TypeExpr::Tuple(elems) | TypeExpr::Union(elems) | TypeExpr::Intersection(elems) => {
                for e in elems {
                    self.collect_type_expr_variance(&e.item, polarity, param_map, table, out, depth + 1);
                }
            }
            TypeExpr::List(inner) => {
                self.collect_type_expr_variance(
                    &inner.item,
                    polarity,
                    param_map,
                    table,
                    out,
                    depth + 1,
                );
            }
            TypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.collect_type_expr_variance(
                        &fty.item,
                        polarity,
                        param_map,
                        table,
                        out,
                        depth + 1,
                    );
                }
            }
            TypeExpr::Function { arg, ret, .. } => {
                self.collect_type_expr_variance(
                    &arg.item,
                    polarity.flip(),
                    param_map,
                    table,
                    out,
                    depth + 1,
                );
                self.collect_type_expr_variance(
                    &ret.item,
                    polarity,
                    param_map,
                    table,
                    out,
                    depth + 1,
                );
            }
            TypeExpr::Named(name, args) => match self.type_defs.get(name) {
                Some(TypeDef::Adt(_))
                | Some(TypeDef::Alias { is_opaque: true, .. })
                | Some(TypeDef::Contract { is_opaque: true, .. }) => {
                    if let Some(vars) = table.get(name) {
                        for (arg, &v) in args.iter().zip(vars.iter()) {
                            let composed = Variance::compose(polarity, v);
                            if composed != Variance::Bivariant {
                                self.collect_type_expr_variance(
                                    &arg.item,
                                    composed,
                                    param_map,
                                    table,
                                    out,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
                Some(TypeDef::Record(rec)) if rec.is_opaque => {
                    if let Some(vars) = table.get(name) {
                        for (arg, &v) in args.iter().zip(vars.iter()) {
                            let composed = Variance::compose(polarity, v);
                            if composed != Variance::Bivariant {
                                self.collect_type_expr_variance(
                                    &arg.item,
                                    composed,
                                    param_map,
                                    table,
                                    out,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
                Some(TypeDef::Record(rec)) => {
                    let mut rec_vars = vec![Variance::Bivariant; rec.params.len()];
                    let rec_map: HashMap<SharedSymbol, usize> = rec
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, s)| (*s, i))
                        .collect();
                    for (_, fte) in &rec.fields {
                        self.collect_type_expr_variance(
                            &fte.item,
                            Variance::Covariant,
                            &rec_map,
                            table,
                            &mut rec_vars,
                            depth + 1,
                        );
                    }
                    for (arg, v) in args.iter().zip(rec_vars.into_iter()) {
                        let composed = Variance::compose(polarity, v);
                        if composed != Variance::Bivariant {
                            self.collect_type_expr_variance(
                                &arg.item,
                                composed,
                                param_map,
                                table,
                                out,
                                depth + 1,
                            );
                        }
                    }
                }
                Some(TypeDef::Alias { params, target, .. })
                | Some(TypeDef::Contract {
                    params,
                    base: target,
                    ..
                }) => {
                    let mut alias_vars = vec![Variance::Bivariant; params.len()];
                    let alias_map: HashMap<SharedSymbol, usize> =
                        params.iter().enumerate().map(|(i, s)| (*s, i)).collect();
                    self.collect_type_expr_variance(
                        &target.item,
                        Variance::Covariant,
                        &alias_map,
                        table,
                        &mut alias_vars,
                        depth + 1,
                    );
                    for (arg, v) in args.iter().zip(alias_vars.into_iter()) {
                        let composed = Variance::compose(polarity, v);
                        if composed != Variance::Bivariant {
                            self.collect_type_expr_variance(
                                &arg.item,
                                composed,
                                param_map,
                                table,
                                out,
                                depth + 1,
                            );
                        }
                    }
                }
                None => {
                    // Built-in immutable containers (`Map`, `Set`, etc.) are covariant.
                    for arg in args {
                        self.collect_type_expr_variance(
                            &arg.item,
                            polarity,
                            param_map,
                            table,
                            out,
                            depth + 1,
                        );
                    }
                }
            },
        }
    }

    /// Bidirectional expression checking against an expected type containing an
    /// explicit Hybrid B union (`Int | String`, `[Int | String]`,
    /// `Map String (Int | String)`, `Bool -> Int | String`, etc.).
    pub(super) fn check_expr(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        self.unify_steps += 1;
        if self.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during bidirectional union checking",
                &expr.span,
            ));
        }
        if self.hybrid_check_depth >= MAX_HYBRID_CHECK_DEPTH {
            return Err(Syntax::error(
                "Bidirectional union checking exceeded maximum expression depth",
                &expr.span,
            ));
        }
        self.hybrid_check_depth += 1;
        let res = self.check_expr_inner(expr, expected, eff);
        self.hybrid_check_depth -= 1;
        res
    }

    fn check_expr_inner(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let exp = self.prune_ty(expected);
        if let Ty::Named(ref name, ref args) = exp {
            if let Some(unsealed) = self.unseal_opaque_alias_ty(name, args) {
                return self.check_expr(expr, &unsealed, eff);
            }
        }
        let allow_singleton_base_check = (matches!(exp, Ty::Int | Ty::Bool | Ty::String | Ty::Keyword)
            || self.intersection_arm_ctx.is_some())
            && matches!(
                &expr.item,
                SST::Base(Base::Block(_) | Base::If(..) | Base::Match(..) | Base::List(_))
                    | SST::ScopedHandle(_)
                    | SST::ScopedRestart(_)
            );
        if !self.ty_needs_bidirectional(&exp) && !allow_singleton_base_check {
            let actual = self.infer(expr, eff)?;
            return self.check_subtype(&actual, &exp, &expr.span);
        }

        match (&expr.item, &exp) {
            (SST::Base(Base::Block(stmts)), _) => {
                if stmts.is_empty() {
                    return self.check_subtype(&Ty::Unit, &exp, &expr.span);
                }
                let is_root = core::mem::replace(&mut self.in_root_block, false);
                let pre_mut_syms: Vec<UniqueSymbol> = if !is_root && !self.mutable_symbols.is_empty() {
                    self.mutable_symbols
                        .iter()
                        .filter(|s| self.env.contains_key(s))
                        .copied()
                        .collect()
                } else {
                    Vec::new()
                };
                if !is_root {
                    self.effect_scope_stack.push(Vec::new());
                }
                let res = (|| {
                    let last_idx = stmts.len() - 1;
                    if last_idx > 0 {
                        let _ = self.infer_block_inner(&stmts[..last_idx], eff)?;
                    }
                    self.check_expr(&stmts[last_idx], &exp, eff)
                })();
                let local_tags = if !is_root {
                    self.effect_scope_stack.pop().unwrap_or_default()
                } else {
                    Vec::new()
                };
                res?;
                if !is_root {
                    self.check_no_escaping_local_effects(
                        local_tags,
                        &exp,
                        eff,
                        &pre_mut_syms,
                        &expr.span,
                    )?;
                }
                Ok(())
            }
            (SST::Base(Base::If(cond, then_b, else_b)), _) => {
                let _ = self.infer_if_hybrid(cond, then_b, else_b, Some(&exp), eff, &expr.span)?;
                Ok(())
            }
            (SST::Base(Base::Match(scrutinee, arms)), _) => {
                let _ = self.infer_match_with_expected(
                    scrutinee,
                    arms,
                    Some(&exp),
                    eff,
                    &expr.span,
                )?;
                Ok(())
            }
            (SST::ScopedHandle(sh), _) => {
                let _ = self.infer_handle_with_expected(sh, Some(&exp), eff, &expr.span)?;
                Ok(())
            }
            (SST::ScopedRestart(sr), _) => {
                let _ = self.infer_restart_with_expected(sr, Some(&exp), eff)?;
                Ok(())
            }
            (
                SST::ScopedLambda(ScopedLambda { arg, body, .. }),
                Ty::Intersection(arms),
            ) if arms
                .iter()
                .all(|m| matches!(self.prune_ty(m), Ty::Function { .. })) =>
            {
                let param_name = match &arg.item {
                    Pattern::Symbol(sym) => self.symbol_names.get(sym).cloned(),
                    Pattern::Typed(inner, _) => match &inner.item {
                        Pattern::Symbol(sym) => self.symbol_names.get(sym).cloned(),
                        _ => None,
                    },
                    _ => None,
                };
                let arm_spans = self.pending_inter_arm_spans.take();
                let total_arms = arms.len();
                let mut failures: Vec<Syntax> = Vec::new();
                for (idx, arm) in arms.iter().enumerate() {
                    let Ty::Function {
                        arg: exp_arg,
                        ret: exp_ret,
                        effect: exp_eff,
                    } = self.prune_ty(arm)
                    else {
                        unreachable!()
                    };
                    let arm_sig = format!("{}", self.resolve_ty(arm));
                    let arm_span = arm_spans.as_ref().and_then(|v| v.get(idx)).cloned();
                    let prev_ctx = self.intersection_arm_ctx.replace(IntersectionArmCtx {
                        arm_index: idx + 1,
                        total_arms,
                        arm_sig: arm_sig.clone(),
                        arm_span: arm_span.clone(),
                        param_name: param_name.clone(),
                        active_input: Some(self.resolve_ty(&exp_arg)),
                        catchall_pat_span: None,
                    });
                    let mark = self.begin_trail();
                    let saved_env = self.env.clone();
                    let saved_mut_contracts = self.mut_sym_contracts.clone();
                    self.push_ann_scope(HashMap::new());
                    let arm_res = (|| -> Result<(), Syntax> {
                        let mut bound = Vec::new();
                        self.bind_pattern(arg, &exp_arg, &mut bound, false)?;
                        self.attach_pattern_typed_contracts(arg, &exp_eff)?;
                        for (sym, ty) in bound {
                            self.env.insert(sym, Scheme::mono(ty));
                        }
                        self.check_expr(body, &exp_ret, &exp_eff)
                    })();
                    self.env = saved_env;
                    self.mut_sym_contracts = saved_mut_contracts;
                    self.pop_ann_scope();
                    self.intersection_arm_ctx = prev_ctx;
                    match arm_res {
                        Ok(()) => self.commit_trail(mark),
                        Err(mut err) => {
                            self.rollback_trail(mark);
                            if !err.reason.starts_with("Intersection arm ") {
                                err.reason = format!(
                                    "Intersection arm {} of {} `{}` failed: {}",
                                    idx + 1,
                                    total_arms,
                                    arm_sig,
                                    err.reason
                                );
                                if let Some(ref sp) = arm_span {
                                    err = err.add_note(Note::new_with_hint(
                                        &format!(
                                            "required by intersection arm {} of {} `{}`",
                                            idx + 1,
                                            total_arms,
                                            arm_sig
                                        ),
                                        sp,
                                    ));
                                }
                            }
                            failures.push(err);
                        }
                    }
                }
                if failures.is_empty() {
                    Ok(())
                } else if failures.len() == 1 {
                    Err(failures.pop().unwrap())
                } else {
                    let mut primary = failures.remove(0);
                    let extra: Vec<String> = failures
                        .into_iter()
                        .take(3)
                        .map(|e| e.reason)
                        .collect();
                    primary.reason = format!("{}\n  ; also: {}", primary.reason, extra.join("\n  ; also: "));
                    Err(primary)
                }
            }
            (
                SST::ScopedLambda(ScopedLambda { arg, body, .. }),
                Ty::Function {
                    arg: exp_arg,
                    ret: exp_ret,
                    effect: exp_eff,
                },
            ) => {
                self.push_ann_scope(HashMap::new());
                let mut bound = Vec::new();
                if let Err(err) = self.bind_pattern(arg, exp_arg, &mut bound, false) {
                    self.pop_ann_scope();
                    return Err(err);
                }
                if let Err(err) = self.attach_pattern_typed_contracts(arg, exp_eff) {
                    self.pop_ann_scope();
                    return Err(err);
                }
                let mut saved = Vec::with_capacity(bound.len());
                for (sym, ty) in bound {
                    saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
                }
                let res = self.check_expr(body, exp_ret, exp_eff);
                for (sym, prev) in saved {
                    match prev {
                        Some(old) => {
                            self.env.insert(sym, old);
                        }
                        None => {
                            self.env.remove(&sym);
                        }
                    }
                }
                self.pop_ann_scope();
                res
            }
            (SST::Base(Base::List(items)), Ty::List(elem_exp)) => {
                for item in items {
                    self.check_expr(item, elem_exp, eff)?;
                }
                Ok(())
            }
            // List concatenation `[1] + ["two"] : [Int | String]`
            (SST::Base(Base::BinOp(BinOp::Add, left, right)), Ty::List(_)) => {
                self.check_expr(left, &exp, eff)?;
                self.check_expr(right, &exp, eff)
            }
            (SST::Base(Base::Tuple(items)), Ty::Tuple(exp_elems))
                if items.len() == exp_elems.len() =>
            {
                for (item, e_ty) in items.iter().zip(exp_elems.iter()) {
                    self.check_expr(item, e_ty, eff)?;
                }
                Ok(())
            }
            (SST::Base(Base::Record(fields)), Ty::Record(row)) => {
                let (exp_fields, tail) = self.flatten_field_row(row);
                for (k, v) in fields {
                    if let Some(exp_v) = exp_fields.get(k) {
                        self.check_expr(v, exp_v, eff)?;
                    } else if tail.is_some() {
                        let _ = self.infer(v, eff)?;
                    } else {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected record field `{}` (expected `{}`)",
                                k,
                                self.resolve_ty(&exp)
                            ),
                            &v.span,
                        ));
                    }
                }
                for req_k in exp_fields.keys() {
                    if !fields.iter().any(|(k, _)| k == req_k) {
                        return Err(Syntax::error(
                            &format!("Record literal is missing required field `{}`", req_k),
                            &expr.span,
                        ));
                    }
                }
                Ok(())
            }
            (SST::Base(Base::NominalRecord(rec_name, fields)), Ty::Record(_) | Ty::Named(_, _)) => {
                let (expected_fields, _struct_ty, result_ty, checks) =
                    self.instantiate_record_def(rec_name, &expr.span)?;
                let mark = self.begin_trail();
                if self.unify(&result_ty, &exp, &expr.span).is_ok() {
                    self.commit_trail(mark);
                } else {
                    self.rollback_trail(mark);
                }
                let mut seen = HashSet::new();
                for (fname, val) in fields {
                    if !seen.insert(fname.as_str()) {
                        return Err(Syntax::error(
                            &format!("Duplicate field `{}` in record `{}`", fname, rec_name),
                            &val.span,
                        ));
                    }
                    let Some(expected_fty) = expected_fields.get(fname) else {
                        let declared: Vec<&str> =
                            expected_fields.keys().map(|s| s.as_str()).collect();
                        return Err(Syntax::error(
                            &format!(
                                "Unknown field `{}` in record `{}` (declared fields: {})",
                                fname,
                                rec_name,
                                declared.join(", ")
                            ),
                            &val.span,
                        ));
                    };
                    let pruned_fty = self.prune_ty(expected_fty);
                    self.check_expr(val, &pruned_fty, eff)?;
                }
                let missing: Vec<&str> = expected_fields
                    .keys()
                    .filter(|k| !seen.contains(k.as_str()))
                    .map(|s| s.as_str())
                    .collect();
                if !missing.is_empty() {
                    return Err(Syntax::error(
                        &format!(
                            "Missing required field(s) `{}` in record `{}`",
                            missing.join("`, `"),
                            rec_name
                        ),
                        &expr.span,
                    ));
                }
                if !checks.is_empty() {
                    self.add_effect_tag(
                        eff,
                        crate::common::ty::EffectTag::condition(),
                        &expr.span,
                    )?;
                    self.trait_plan
                        .contract_ascribe_sites
                        .insert(expr.span.key(), checks);
                }
                self.check_subtype(&result_ty, &exp, &expr.span)
            }
            (
                SST::Base(Base::NominalRecordUpdate(rec_name, base, fields)),
                Ty::Record(_) | Ty::Named(_, _),
            ) => {
                let (expected_fields, _struct_ty, result_ty, checks) =
                    self.instantiate_record_def(rec_name, &expr.span)?;
                let mark = self.begin_trail();
                if self.unify(&result_ty, &exp, &expr.span).is_ok() {
                    self.commit_trail(mark);
                } else {
                    self.rollback_trail(mark);
                }
                let pruned_res = self.prune_ty(&result_ty);
                self.check_expr(base, &pruned_res, eff)?;
                let mut seen = HashSet::new();
                for (fname, val) in fields {
                    if !seen.insert(fname.as_str()) {
                        return Err(Syntax::error(
                            &format!(
                                "Duplicate field `{}` in update of record `{}`",
                                fname, rec_name
                            ),
                            &val.span,
                        ));
                    }
                    let Some(expected_fty) = expected_fields.get(fname) else {
                        let declared: Vec<&str> =
                            expected_fields.keys().map(|s| s.as_str()).collect();
                        return Err(Syntax::error(
                            &format!(
                                "Unknown field `{}` in record `{}` (declared fields: {})",
                                fname,
                                rec_name,
                                declared.join(", ")
                            ),
                            &val.span,
                        ));
                    };
                    let pruned_fty = self.prune_ty(expected_fty);
                    self.check_expr(val, &pruned_fty, eff)?;
                }
                if !checks.is_empty() {
                    self.add_effect_tag(
                        eff,
                        crate::common::ty::EffectTag::condition(),
                        &expr.span,
                    )?;
                    self.trait_plan
                        .contract_ascribe_sites
                        .insert(expr.span.key(), checks);
                }
                self.check_subtype(&result_ty, &exp, &expr.span)
            }
            // Record update `{ ..base, port: "8080" } : { host: String, port: Int | String }`
            (SST::Base(Base::RecordUpdate(base, fields)), Ty::Record(row)) => {
                let (exp_fields, exp_tail) = self.flatten_field_row(row);
                let mut overridden = HashSet::new();
                let mut extra_fields: BTreeMap<String, Ty> = BTreeMap::new();
                for (k, v) in fields {
                    overridden.insert(k.as_str());
                    if let Some(exp_v) = exp_fields.get(k) {
                        self.check_expr(v, exp_v, eff)?;
                    } else if exp_tail.is_some() {
                        let v_ty = self.infer(v, eff)?;
                        extra_fields.insert(k.clone(), v_ty);
                    } else {
                        return Err(Syntax::error(
                            &format!(
                                "Unexpected record update field `{}` (expected `{}`)",
                                k,
                                self.resolve_ty(&exp)
                            ),
                            &v.span,
                        ));
                    }
                }
                let base_ty = self.infer(base, eff)?;
                let open_row = self.fresh_field_row();
                self.unify(&base_ty, &Ty::Record(open_row.clone()), &base.span)?;
                let (base_fields, base_tail) = self.flatten_field_row(&open_row);
                let mut missing_from_base = BTreeMap::new();
                for (req_k, exp_v) in &exp_fields {
                    if overridden.contains(req_k.as_str()) {
                        continue;
                    }
                    if let Some(base_v) = base_fields.get(req_k) {
                        self.check_subtype(base_v, exp_v, &base.span)?;
                    } else if base_tail.is_some() {
                        missing_from_base.insert(req_k.clone(), exp_v.clone());
                    } else {
                        return Err(Syntax::error(
                            &format!(
                                "Record update is missing required field `{}`",
                                req_k
                            ),
                            &expr.span,
                        ));
                    }
                }
                let mut remaining_base_tail = base_tail;
                if !missing_from_base.is_empty() {
                    if let Some(bt) = base_tail {
                        let next_tail = if exp_tail.is_some() {
                            Some(self.fresh_field_row_var())
                        } else {
                            None
                        };
                        self.unify_field_row(
                            &FieldRow::Var(bt),
                            &FieldRow::from_fields(missing_from_base, next_tail),
                            false,
                            &base.span,
                        )?;
                        remaining_base_tail = next_tail;
                    }
                } else if exp_tail.is_none() {
                    if let Some(bt) = base_tail {
                        self.unify_field_row(
                            &FieldRow::Var(bt),
                            &FieldRow::Empty,
                            false,
                            &base.span,
                        )?;
                    }
                }
                if let Some(et) = exp_tail {
                    // Soundness: unify ALL untouched extra base fields, extra
                    // updated fields, and remaining base row tail against `exp_tail`
                    // (enforcing homogeneous grammar rows, lacks, and Skolem rows).
                    for (k, v_ty) in &base_fields {
                        if !exp_fields.contains_key(k) && !overridden.contains(k.as_str()) {
                            extra_fields.insert(k.clone(), v_ty.clone());
                        }
                    }
                    self.unify_field_row(
                        &FieldRow::Var(et),
                        &FieldRow::from_fields(extra_fields, remaining_base_tail),
                        false,
                        &expr.span,
                    )?;
                } else {
                    for k in base_fields.keys() {
                        if !exp_fields.contains_key(k) {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                                    self.resolve_ty(&base_ty),
                                    k,
                                    self.resolve_ty(&exp)
                                ),
                                &base.span,
                            ));
                        }
                    }
                }
                Ok(())
            }
            // Label / ADT constructor checking (e.g. `Some (if flag then 1 else "x") : Option (Int | String)`).
            (SST::Base(Base::Label(_, tag)), Ty::Variant(row)) => {
                let (fields, tail) = self.flatten_field_row(row);
                if let Some(payload_exp) = fields.get(tag) {
                    self.check_subtype(&Ty::Unit, payload_exp, &expr.span)
                } else if tail.is_some() {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                } else {
                    Err(Syntax::error(
                        &format!(
                            "Variant label `{}` is not permitted by `{}`",
                            tag,
                            self.resolve_ty(&exp)
                        ),
                        &expr.span,
                    ))
                }
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Variant(row))
                if matches!(&fun.item, SST::Base(Base::Label(_, _))) =>
            {
                let SST::Base(Base::Label(_, tag)) = &fun.item else {
                    unreachable!()
                };
                let (fields, tail) = self.flatten_field_row(row);
                if let Some(payload_exp) = fields.get(tag) {
                    self.check_expr(arg, payload_exp, eff)
                } else if tail.is_some() {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                } else {
                    Err(Syntax::error(
                        &format!(
                            "Variant label `{}` is not permitted by `{}`",
                            tag,
                            self.resolve_ty(&exp)
                        ),
                        &expr.span,
                    ))
                }
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Named(adt_name, args))
                if matches!(&fun.item, SST::Base(Base::Label(_, _))) =>
            {
                let SST::Base(Base::Label(_, tag)) = &fun.item else {
                    unreachable!()
                };
                if let Some(payload_exp) =
                    self.adt_ctor_payload_ty(adt_name, args, tag, &expr.span)?
                {
                    if let Some(payload_te) = self.adt_ctor_payload_type_expr(tag) {
                        let checks = self.contract_chain_for_type_expr(&payload_te.item, true);
                        if !checks.is_empty() {
                            self.add_effect_tag(
                                eff,
                                crate::common::ty::EffectTag::condition(),
                                &arg.span,
                            )?;
                            self.trait_plan
                                .contract_ctor_arg_sites
                                .insert(expr.span.key(), checks);
                        }
                    }
                    self.check_expr(arg, &payload_exp, eff)
                } else {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                }
            }
            // Bidirectional map literal checking (`{ :k v, ... }` / `map-from [...]`
            // and `{ ..base, :k v }` / `map-assoc k v base`) against `Map K V`
            // so arbitrarily nested union-typed open maps check cleanly without
            // premature homogeneous unification.
            (SST::Base(Base::Call(fun, arg)), Ty::Map(k_exp, v_exp))
                if matches!(&fun.item, SST::Base(Base::Builtin(Builtin::MapFrom))) =>
            {
                let entry_ty = Ty::Tuple(vec![(**k_exp).clone(), (**v_exp).clone()]);
                self.check_expr(arg, &Ty::List(Box::new(entry_ty)), eff)
            }
            (SST::Base(Base::Call(f2, base_expr)), Ty::Map(k_exp, v_exp))
                if matches!(
                    &f2.item,
                    SST::Base(Base::Call(f1, _))
                        if matches!(
                            &f1.item,
                            SST::Base(Base::Call(callee, _))
                                if matches!(&callee.item, SST::Base(Base::Builtin(Builtin::MapAssoc)))
                        )
                ) =>
            {
                if let SST::Base(Base::Call(f1, val_expr)) = &f2.item {
                    if let SST::Base(Base::Call(_, key_expr)) = &f1.item {
                        self.check_expr(key_expr, k_exp, eff)?;
                        self.check_expr(val_expr, v_exp, eff)?;
                        return self.check_expr(
                            base_expr,
                            &Ty::Map(k_exp.clone(), v_exp.clone()),
                            eff,
                        );
                    }
                }
                unreachable!()
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Set(elem_exp))
                if matches!(&fun.item, SST::Base(Base::Builtin(Builtin::SetFrom))) =>
            {
                self.check_expr(arg, &Ty::List(elem_exp.clone()), eff)
            }
            // Structural `record-to-map` lifts heterogeneous closed records OR
            // homogeneously constrained open rows into `Map String (T1 | T2 | ...)`.
            (SST::Base(Base::Call(fun, arg)), Ty::Map(k_exp, v_exp))
                if matches!(&fun.item, SST::Base(Base::Builtin(Builtin::RecordToMap))) =>
            {
                self.check_subtype(&Ty::String, k_exp, &expr.span)?;
                let rec_ty = self.infer(arg, eff)?;
                match self.prune_ty(&rec_ty) {
                    Ty::Record(row) => {
                        let (fields, tail) = self.flatten_field_row(&row);
                        for field_ty in fields.values() {
                            self.check_subtype(field_ty, v_exp, &arg.span)?;
                        }
                        if let Some(tail_rv) = tail {
                            // Soundness: every field unified into an open row tail
                            // must satisfy `field_ty <: v_exp` (and skolem rows are rejected).
                            self.attach_homogeneous(tail_rv, (**v_exp).clone(), &arg.span)?;
                        }
                        Ok(())
                    }
                    Ty::Var(_) => {
                        let hom_rv = self.fresh_homogeneous_field_row_var((**v_exp).clone());
                        self.unify(&rec_ty, &Ty::Record(FieldRow::Var(hom_rv)), &arg.span)
                    }
                    _ => {
                        let open_row = self.fresh_field_row();
                        self.unify(&rec_ty, &Ty::Record(open_row.clone()), &arg.span)?;
                        let (fields, tail) = self.flatten_field_row(&open_row);
                        for field_ty in fields.values() {
                            self.check_subtype(field_ty, v_exp, &arg.span)?;
                        }
                        if let Some(tail_rv) = tail {
                            self.attach_homogeneous(tail_rv, (**v_exp).clone(), &arg.span)?;
                        }
                        Ok(())
                    }
                }
            }
            // Spine-based bidirectional polymorphic call checking: unwinds curried
            // application spines `(((head a1) a2) ... an)` so expected union types
            // propagate backwards through `map-from`, `map-assoc`, `set-conj`, `set-from`,
            // `id`, and user-defined curried polymorphic functions before checking args.
            (SST::Base(Base::Call(fun, arg)), _)
                if !matches!(exp, Ty::Union(_))
                    && !matches!(
                    &fun.item,
                    SST::Base(Base::Builtin(Builtin::RecordToMap | Builtin::RecordMerge))
                        | SST::Base(Base::Label(_, _))
                ) && !matches!(
                    &fun.item,
                    SST::Base(Base::Call(inner, _))
                        if matches!(&inner.item, SST::Base(Base::Builtin(Builtin::RecordMerge)))
                ) =>
            {
                let mut spine: Vec<(&Spanned<SST>, &Span)> = vec![(arg, &expr.span)];
                let mut head: &Spanned<SST> = fun;
                while let SST::Base(Base::Call(inner_fun, inner_arg)) = &head.item {
                    if matches!(
                        &inner_fun.item,
                        SST::Base(Base::Builtin(Builtin::RecordToMap | Builtin::RecordMerge))
                            | SST::Base(Base::Label(_, _))
                    ) || matches!(
                        &inner_fun.item,
                        SST::Base(Base::Call(grand_fun, _))
                            if matches!(&grand_fun.item, SST::Base(Base::Builtin(Builtin::RecordMerge)))
                    ) {
                        break;
                    }
                    spine.push((inner_arg, &head.span));
                    head = inner_fun;
                }
                spine.reverse();

                let head_ty = self.infer(head, eff)?;
                let mut cur_ty = head_ty.clone();
                let mut arg_params: Vec<(Ty, EffectRow, &Spanned<SST>, &Span)> =
                    Vec::with_capacity(spine.len());
                let mut peeled_all = true;
                for &(arg_node, call_span) in &spine {
                    match self.prune_ty(&cur_ty) {
                        Ty::Function {
                            arg: p_arg,
                            ret: p_ret,
                            effect: p_eff,
                        } => {
                            arg_params.push((*p_arg, p_eff, arg_node, call_span));
                            cur_ty = *p_ret;
                        }
                        _ => {
                            peeled_all = false;
                            break;
                        }
                    }
                }

                if peeled_all {
                    let p_ret = cur_ty;
                    for (_, p_eff, _, call_span) in &arg_params {
                        self.check_effect_subtype(p_eff, eff, call_span)?;
                    }
                    let mark = self.begin_trail();
                    let mut first_err: Option<Syntax> = None;
                    if self.unify(&p_ret, &exp, &expr.span).is_ok() {
                        let mut all_ok = true;
                        for (p_arg, _, arg_node, _) in &arg_params {
                            let p_arg_pruned = self.prune_ty(p_arg);
                            if let Err(err) = self.check_expr(arg_node, &p_arg_pruned, eff) {
                                if self.ty_contains_union(&p_arg_pruned) {
                                    first_err = Some(err);
                                }
                                all_ok = false;
                                break;
                            }
                        }
                        if all_ok {
                            self.commit_trail(mark);
                            return Ok(());
                        }
                    }
                    self.rollback_trail(mark);

                    let mut fallback: Result<(), Syntax> = Ok(());
                    for (p_arg, _, arg_node, _) in &arg_params {
                        let p_arg_pruned = self.prune_ty(p_arg);
                        if let Err(err) = self.check_expr(arg_node, &p_arg_pruned, eff) {
                            fallback = Err(err);
                            break;
                        }
                    }
                    if fallback.is_ok() {
                        fallback = self.check_subtype(&p_ret, &exp, &expr.span);
                    }
                    match (fallback, first_err) {
                        (Ok(()), _) => Ok(()),
                        (Err(_), Some(err)) => Err(err),
                        (Err(err), None) => Err(err),
                    }
                } else {
                    let mut actual = head_ty;
                    for &(arg_node, call_span) in &spine {
                        actual = self.infer_call_applied(actual, arg_node, eff, call_span)?;
                    }
                    self.check_subtype(&actual, &exp, &expr.span)
                }
            }
            (SST::Base(Base::TypeAscribe(inner, ty_expr)), _) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                let checks = self.contract_chain_for_type_expr(&ty_expr.item, true);
                if !checks.is_empty() {
                    self.add_effect_tag(
                        eff,
                        crate::common::ty::EffectTag::condition(),
                        &ty_expr.span,
                    )?;
                    self.trait_plan
                        .contract_ascribe_sites
                        .insert(expr.span.key(), checks);
                }
                let prev_spans = self.pending_inter_arm_spans.take();
                if let TypeExpr::Intersection(arm_exprs) = &ty_expr.item {
                    self.pending_inter_arm_spans =
                        Some(arm_exprs.iter().map(|a| a.span.clone()).collect());
                }
                let check_res = self.check_expr(inner, &ann_ty, eff);
                self.pending_inter_arm_spans = prev_spans;
                check_res?;
                self.check_subtype(&ann_ty, &exp, &ty_expr.span)
            }
            // When checking a compound expression directly against a top-level
            // `Ty::Union(members)`, try members transactionally if standard
            // inference fails (e.g. `Some (if flag then 1 else "x") : Option (Int | String) | Bool`).
            (
                SST::Base(
                    Base::List(_)
                    | Base::Tuple(_)
                    | Base::Record(_)
                    | Base::NominalRecord(_, _)
                    | Base::RecordUpdate(_, _)
                    | Base::NominalRecordUpdate(_, _, _)
                    | Base::Call(_, _)
                    | Base::BinOp(BinOp::Add, _, _),
                )
                | SST::ScopedLambda(_),
                Ty::Union(members),
            ) => {
                if self.hybrid_backtrack_depth >= MAX_HYBRID_BACKTRACK_DEPTH {
                    return Err(Syntax::error(
                        "Union checking exceeded maximum backtracking depth",
                        &expr.span,
                    ));
                }
                self.hybrid_backtrack_depth += 1;
                let mut matched = false;
                let mut budget_err: Option<Syntax> = None;
                for candidate in members {
                    let mark = self.begin_trail();
                    match self.check_expr(expr, candidate, eff) {
                        Ok(()) => {
                            self.commit_trail(mark);
                            matched = true;
                            break;
                        }
                        Err(err) => {
                            self.rollback_trail(mark);
                            if err.reason.contains("exceeded") {
                                budget_err = Some(err);
                                break;
                            }
                        }
                    }
                }
                self.hybrid_backtrack_depth -= 1;
                if let Some(err) = budget_err {
                    return Err(err);
                }
                if matched {
                    Ok(())
                } else {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                }
            }
            _ => {
                let actual = self.refine_expr_ty_shallow(expr, eff)?;
                self.check_subtype(&actual, &exp, &expr.span)
            }
        }
    }

    /// Computes a precise set-theoretic type for literals, unary `-n`,
    /// static singleton equality/inequality (`n != 0`, `s == "a"`), and
    /// boolean `not` when checking against set-theoretic annotations or
    /// calling intersection functions. Falls back to standard HM `infer`
    /// everywhere else so ordinary inference is unaffected.
    pub(super) fn refine_expr_ty_shallow(
        &mut self,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        match &expr.item {
            SST::Base(Base::Lit(Lit::Boolean(b))) => Ok(Ty::singleton_bool(*b)),
            SST::Base(Base::Lit(Lit::Integer(n))) => Ok(Ty::singleton_int(*n)),
            SST::Base(Base::Lit(Lit::String(s))) => Ok(Ty::singleton_str(s.clone())),
            SST::Base(Base::Lit(Lit::Keyword(k))) => Ok(Ty::singleton_keyword(k.clone())),
            SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => {
                if let SST::Base(Base::Lit(Lit::Integer(n))) = &inner.item {
                    if let Some(neg) = n.checked_neg() {
                        return Ok(Ty::singleton_int(neg));
                    }
                }
                self.infer(expr, eff)
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.refine_expr_ty_shallow(&stmts[0], eff)
            }
            SST::Base(Base::BinOp(op @ (BinOp::Equal | BinOp::NotEqual), left, right)) => {
                let lt = self.refine_expr_ty_shallow(left, eff)?;
                let rt = self.refine_expr_ty_shallow(right, eff)?;
                let w_lt = self.widen_singleton_or_refinement(&lt);
                let w_rt = self.widen_singleton_or_refinement(&rt);
                self.unify(&w_lt, &w_rt, &expr.span)?;
                let r_lt = self.resolve_ty(&lt);
                let r_rt = self.resolve_ty(&rt);
                let is_eq = matches!(op, BinOp::Equal);
                if let (Ty::Singleton(s1), Ty::Singleton(s2)) = (&r_lt, &r_rt) {
                    let holds = if is_eq { s1 == s2 } else { s1 != s2 };
                    return Ok(Ty::singleton_bool(holds));
                }
                if matches!(Ty::intersection(vec![r_lt, r_rt]), Ty::Never) {
                    return Ok(Ty::singleton_bool(!is_eq));
                }
                Ok(Ty::Bool)
            }
            SST::Base(Base::Call(fun, arg))
                if matches!(&fun.item, SST::Base(Base::Symbol(s)) if self.symbol_names.get(s).is_some_and(|n| n == "not")) =>
            {
                let arg_ty = self.refine_expr_ty_shallow(arg, eff)?;
                let w_arg = self.widen_singleton_or_refinement(&arg_ty);
                self.unify(&w_arg, &Ty::Bool, &arg.span)?;
                if let Ty::Singleton(SingletonTy::Bool(b)) = self.resolve_ty(&arg_ty) {
                    return Ok(Ty::singleton_bool(!b));
                }
                Ok(Ty::Bool)
            }
            SST::Base(Base::Tuple(elems)) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.refine_expr_ty_shallow(e, eff)?);
                }
                Ok(Ty::Tuple(out))
            }
            _ => self.infer(expr, eff),
        }
    }

    /// Applies a Castagna function intersection `(A1 -> B1) & ... & (An -> Bn)`
    /// to an argument type `arg_ty`, enforcing domain coverage `arg_ty <: A1 | ... | An`
    /// and returning the tightest sound output type (intersection of containing
    /// arms when exact, or union of overlapping arms when split across domains).
    pub(super) fn apply_intersection_arrows(
        &mut self,
        arms: &[Ty],
        arg_ty: &Ty,
        call_eff: &EffectRow,
        call_span: &Span,
        arg_span: &Span,
    ) -> Result<Ty, Syntax> {
        let resolved_arg = self.resolve_ty(arg_ty);
        let mut arm_specs: Vec<(Ty, Ty, EffectRow)> = Vec::with_capacity(arms.len());
        for arm in arms {
            if let Ty::Function { arg, ret, effect } = self.prune_ty(arm) {
                arm_specs.push((*arg, *ret, effect));
            }
        }
        if arm_specs.is_empty() {
            return Err(Syntax::error(
                "Intersection type contains no callable function arms",
                call_span,
            ));
        }

        // Case 1: One or more arms contain `arg_ty` outright (`arg_ty <: arm_arg`).
        // Skip Case 1 when `arg_ty` is an unconstrained type variable so multi-arm
        // intersections do not arbitrarily specialize it to whichever arm is listed first.
        if !matches!(resolved_arg, Ty::Var(_)) {
            let case1_mark = self.begin_trail();
            let mut containing_indices: Vec<usize> = Vec::new();
            for (idx, (a_arg, _, _)) in arm_specs.iter().enumerate() {
                let a_arg_res = self.resolve_ty(a_arg);
                if matches!(Ty::subtract(&resolved_arg, &a_arg_res), Ty::Never) {
                    containing_indices.push(idx);
                } else {
                    let arm_mark = self.begin_trail();
                    if self.check_subtype(&resolved_arg, &a_arg_res, arg_span).is_ok() {
                        // Commit winning arm unification bindings (e.g. `?a := Int`
                        // when matching `Option Int` against `Option ?a -> ?a`).
                        self.commit_trail(arm_mark);
                        containing_indices.push(idx);
                    } else {
                        self.rollback_trail(arm_mark);
                    }
                }
            }
            if !containing_indices.is_empty() {
                // Soundness: an intersection function satisfies EVERY containing arm's
                // effect contract, so it suffices that at least one containing arm's
                // effect row fits `call_eff`.
                let mut eff_ok = false;
                let mut first_eff_err: Option<Syntax> = None;
                for &idx in &containing_indices {
                    let eff = &arm_specs[idx].2;
                    let mark = self.begin_trail();
                    match self.check_effect_subtype(eff, call_eff, call_span) {
                        Ok(()) => {
                            self.commit_trail(mark);
                            eff_ok = true;
                            break;
                        }
                        Err(err) => {
                            self.rollback_trail(mark);
                            if first_eff_err.is_none() {
                                first_eff_err = Some(err);
                            }
                        }
                    }
                }
                if !eff_ok {
                    self.rollback_trail(case1_mark);
                    if let Some(err) = first_eff_err {
                        return Err(err);
                    }
                }
                self.commit_trail(case1_mark);
                let containing_rets: Vec<Ty> = containing_indices
                    .iter()
                    .map(|&idx| self.resolve_ty(&arm_specs[idx].1))
                    .collect();
                return Ok(Ty::intersection(containing_rets));
            }
            self.rollback_trail(case1_mark);
        }

        // Case 2: `arg_ty` splits across multiple arms (e.g. `String` across
        // `"a"` and `String & not "a"`, or `Option Int | Result Int String`
        // across polymorphic `Option ?a` and `Result ?a ?e`). Verify full domain
        // coverage first and preserve polymorphic domain bindings on success.
        let total_domain = Ty::union(
            arm_specs
                .iter()
                .map(|(a, _, _)| self.resolve_ty(a))
                .collect(),
        );
        let uncovered = Ty::subtract(&resolved_arg, &total_domain);
        if !matches!(uncovered, Ty::Never) {
            let mark = self.begin_trail();
            let covered_by_subtype = self
                .check_subtype(&resolved_arg, &total_domain, arg_span)
                .is_ok();
            if covered_by_subtype {
                self.commit_trail(mark);
            } else {
                self.rollback_trail(mark);
                let detail = if uncovered != resolved_arg {
                    format!(" (uncovered slice: `{}`)", uncovered)
                } else {
                    String::new()
                };
                return Err(Syntax::error(
                    &format!(
                        "Argument type `{}` is outside intersection function domain `{}`{}",
                        resolved_arg, total_domain, detail
                    ),
                    arg_span,
                ));
            }
        }

        let resolved_arg = self.resolve_ty(arg_ty);
        let mut overlap_rets: Vec<Ty> = Vec::new();
        for (a_arg, a_ret, a_eff) in &arm_specs {
            let a_arg_res = self.resolve_ty(a_arg);
            let disjoint = matches!(
                Ty::intersection(vec![resolved_arg.clone(), a_arg_res]),
                Ty::Never
            );
            if !disjoint {
                self.check_effect_subtype(a_eff, call_eff, call_span)?;
                overlap_rets.push(self.resolve_ty(a_ret));
            }
        }
        if overlap_rets.is_empty() {
            Ok(Ty::Never)
        } else {
            Ok(Ty::union(overlap_rets))
        }
    }

    /// Instantiates the payload type of constructor `ctor` on ADT `adt_name`
    /// applied to concrete `args` (if `adt_name` is a known ADT owning `ctor`).
    fn adt_ctor_payload_ty(
        &mut self,
        adt_name: &str,
        args: &[Ty],
        ctor: &str,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        let def = match self.type_defs.get(adt_name).cloned() {
            Some(TypeDef::Adt(adt)) => adt,
            _ => return Ok(None),
        };
        if def.is_opaque && def.sealed {
            return Err(Syntax::error(
                &format!(
                    "Cannot construct or pattern-match opaque type `{}` outside its defining module",
                    def.name
                ),
                span,
            ));
        }
        let Some(payload_opt) = def.constructors.get(ctor) else {
            return Ok(None);
        };
        if def.params.len() != args.len() {
            return Ok(None);
        }
        let Some(payload_expr) = payload_opt else {
            return Ok(Some(Ty::Unit));
        };
        let mut scope = HashMap::new();
        for (p, a) in def.params.iter().zip(args.iter()) {
            scope.insert(*p, a.clone());
        }
        self.push_ann_scope(scope);
        let res = self.resolve_type_expr(payload_expr);
        self.pop_ann_scope();
        res.map(Some)
    }

    /// Applies an atomic guard `(sym, pred, negated)` to `self.env`, validating
    /// against dead/impossible union predicates and skipping mutable symbols
    /// soundly. Returns `Some((sym, saved_scheme))` if `self.env` was narrowed.
    fn apply_atomic_guard(
        &mut self,
        guard: AtomicGuard,
        guard_span: &Span,
    ) -> Result<Option<(UniqueSymbol, Scheme)>, Syntax> {
        let Some(orig_scheme) = self.env.get(&guard.sym).cloned() else {
            return Ok(None);
        };
        let pruned = self.prune_ty(&orig_scheme.ty);
        let effective = match &pruned {
            Ty::Named(n, a) => self.unseal_opaque_alias_ty(n, a).unwrap_or(pruned),
            _ => pruned,
        };
        let Ty::Union(members) = self.prune_ty(&effective) else {
            return Ok(None);
        };
        let (matched, rest) = self.partition_union_by_pred(&members, guard.pred);
        if matched.is_empty() {
            let var_name = self
                .symbol_names
                .get(&guard.sym)
                .cloned()
                .unwrap_or_else(|| "value".to_string());
            return Err(Syntax::error(
                &format!(
                    "Impossible type guard: `{}` has union type `{}`, which contains no `{}` member",
                    var_name,
                    self.resolve_ty(&Ty::Union(members)),
                    guard.pred.label()
                ),
                guard_span,
            ));
        }

        // Soundness: never narrow `mut` bindings because an intervening closure
        // or assignment inside the branch can swap the value to another union arm.
        if self.mutable_symbols.contains(&guard.sym) {
            return Ok(None);
        }

        let target_members = if guard.negated { rest } else { matched };
        if target_members.is_empty() {
            return Ok(None);
        }
        self.env
            .insert(guard.sym, Scheme::mono(Ty::union(target_members)));
        Ok(Some((guard.sym, orig_scheme)))
    }

    /// Extracts an equality/inequality singleton guard (`x == <lit>`, `x != <lit>`,
    /// `<lit> == x`, or `not (x == <lit>)`) for flow-sensitive narrowing in `if` and `match`.
    fn extract_eq_literal_guard(&self, cond: &Spanned<SST>) -> Option<(UniqueSymbol, Ty, bool)> {
        match &cond.item {
            SST::Base(Base::BinOp(op @ (BinOp::Equal | BinOp::NotEqual), left, right)) => {
                let negated = matches!(op, BinOp::NotEqual);
                if let (SST::Base(Base::Symbol(sym)), Some(lit_ty)) =
                    (&left.item, sst_singleton_ty(&right.item))
                {
                    Some((*sym, lit_ty, negated))
                } else if let (Some(lit_ty), SST::Base(Base::Symbol(sym))) =
                    (sst_singleton_ty(&left.item), &right.item)
                {
                    Some((*sym, lit_ty, negated))
                } else {
                    None
                }
            }
            SST::Base(Base::Call(fun, arg))
                if matches!(&fun.item, SST::Base(Base::Symbol(fn_sym)) if self.prelude_not_sym == Some(*fn_sym)) =>
            {
                let (sym, lit_ty, negated) = self.extract_eq_literal_guard(arg)?;
                Some((sym, lit_ty, !negated))
            }
            SST::Base(Base::If(inner, then_b, else_b))
                if is_bool_lit(&then_b.item, false) && is_bool_lit(&else_b.item, true) =>
            {
                let (sym, lit_ty, negated) = self.extract_eq_literal_guard(inner)?;
                Some((sym, lit_ty, !negated))
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.extract_eq_literal_guard(&stmts[0])
            }
            _ => None,
        }
    }

    fn collect_conjunctive_eq_guards(
        &self,
        cond: &Spanned<SST>,
        out: &mut Vec<(UniqueSymbol, Ty, bool)>,
    ) {
        if let Some(eq_g) = self.extract_eq_literal_guard(cond) {
            out.push(eq_g);
            return;
        }
        match &cond.item {
            SST::Base(Base::If(c1, c2, else_b)) if is_bool_lit(&else_b.item, false) => {
                self.collect_conjunctive_eq_guards(c1, out);
                self.collect_conjunctive_eq_guards(c2, out);
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.collect_conjunctive_eq_guards(&stmts[0], out);
            }
            _ => {}
        }
    }

    /// Applies flow-sensitive occurrence narrowing from a `match` / `handle`
    /// guard (`| Some v if is-keyword v -> ...`, `| Ok s if is-string s and s == "ok" -> ...`)
    /// to any immutable union-typed variables in `self.env`, returning saved
    /// entries to restore after checking the arm body.
    pub(super) fn apply_guard_narrowing_for_arm(
        &mut self,
        guard: &Spanned<SST>,
    ) -> Result<Vec<(UniqueSymbol, Scheme)>, Syntax> {
        let mut saved = Vec::new();
        if let Some(narrowing) = self.extract_guard_narrowing(guard) {
            for (g, g_span) in &narrowing.then_guards {
                match self.apply_atomic_guard(*g, g_span) {
                    Ok(Some(prev)) => saved.push(prev),
                    Ok(None) => {}
                    Err(err) => {
                        for (sym, old) in saved.into_iter().rev() {
                            self.env.insert(sym, old);
                        }
                        return Err(err);
                    }
                }
            }
        }
        let mut eq_guards = Vec::new();
        self.collect_conjunctive_eq_guards(guard, &mut eq_guards);
        for (sym, lit_ty, negated) in eq_guards {
            if self.mutable_symbols.contains(&sym) {
                continue;
            }
            if let Some(orig_scheme) = self.env.get(&sym).cloned() {
                let orig_ty = self.resolve_ty(&orig_scheme.ty);
                let set_mode =
                    self.intersection_arm_ctx.is_some() || self.ty_contains_union(&orig_ty);
                if set_mode {
                    let narrowed = if negated {
                        Ty::subtract(&orig_ty, &lit_ty)
                    } else {
                        Ty::intersection(vec![orig_ty.clone(), lit_ty.clone()])
                    };
                    if !matches!(narrowed, Ty::Never) {
                        if let Some(old) = self.env.insert(sym, Scheme::mono(narrowed)) {
                            saved.push((sym, old));
                        }
                    }
                }
            }
        }
        Ok(saved)
    }

    /// Hybrid B `if` inference with flow-sensitive occurrence typing on
    /// `is-* x`, `not (is-* x)`, `and (is-* x) cond2`, and singleton `x == lit` /
    /// `x != lit` guards, plus dead-branch skipping inside Castagna intersection arms.
    pub(super) fn infer_if_hybrid(
        &mut self,
        cond: &Spanned<SST>,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let cond_ty = self.infer(cond, eff)?;
        self.unify(&cond_ty, &Ty::Bool, &cond.span)?;

        // Singleton equality / inequality narrowing (`if s == "a" then ... else ...`).
        // Hybrid B invariant: only introduce singleton/negation narrowing when
        // already inside a Castagna intersection arm, checking against an explicit
        // set-theoretic expected type, or narrowing a variable whose type already
        // carries a set-theoretic union/intersection/singleton/negation.
        if let Some((sym, lit_ty, negated)) = self.extract_eq_literal_guard(cond) {
            if !self.mutable_symbols.contains(&sym) {
                if let Some(orig_scheme) = self.env.get(&sym).cloned() {
                    let orig_ty = self.resolve_ty(&orig_scheme.ty);
                    let in_inter = self.intersection_arm_ctx.is_some();
                    let set_mode = in_inter
                        || self.ty_contains_union(&orig_ty)
                        || expected.is_some_and(|e| self.ty_contains_union(e));
                    if !set_mode {
                        // Stay in pure Hindley-Milner mode so `if n == 0` never
                        // contaminates unannotated container keys with `Int & not 0`.
                    } else {
                        let (then_ty_sym, else_ty_sym) = if negated {
                            (
                                Ty::subtract(&orig_ty, &lit_ty),
                                Ty::intersection(vec![orig_ty.clone(), lit_ty.clone()]),
                            )
                        } else {
                            (
                                Ty::intersection(vec![orig_ty.clone(), lit_ty.clone()]),
                                Ty::subtract(&orig_ty, &lit_ty),
                            )
                        };
                        let check_then = !in_inter || !matches!(then_ty_sym, Ty::Never);
                        let check_else = !in_inter || !matches!(else_ty_sym, Ty::Never);

                        let mut then_out: Option<Ty> = None;
                        if check_then {
                            let prev_inp = self
                                .intersection_arm_ctx
                                .as_mut()
                                .map(|c| core::mem::replace(&mut c.active_input, Some(then_ty_sym.clone())));
                            self.env.insert(sym, Scheme::mono(then_ty_sym));
                            let res = match expected {
                                Some(exp) => self.check_expr(then_b, exp, eff).map(|()| exp.clone()),
                                None => self.infer(then_b, eff),
                            };
                            self.env.insert(sym, orig_scheme.clone());
                            if let (Some(ctx), Some(old)) = (self.intersection_arm_ctx.as_mut(), prev_inp) {
                                ctx.active_input = old;
                            }
                            then_out = Some(res?);
                        }
                        let mut else_out: Option<Ty> = None;
                        if check_else {
                            let prev_inp = self
                                .intersection_arm_ctx
                                .as_mut()
                                .map(|c| core::mem::replace(&mut c.active_input, Some(else_ty_sym.clone())));
                            self.env.insert(sym, Scheme::mono(else_ty_sym));
                            let res = match expected {
                                Some(exp) => self.check_expr(else_b, exp, eff).map(|()| exp.clone()),
                                None => self.infer(else_b, eff),
                            };
                            self.env.insert(sym, orig_scheme);
                            if let (Some(ctx), Some(old)) = (self.intersection_arm_ctx.as_mut(), prev_inp) {
                                ctx.active_input = old;
                            }
                            else_out = Some(res?);
                        }
                        return match (then_out, else_out) {
                            (Some(t), Some(e)) => {
                                if expected.is_none() {
                                    self.unify(&t, &e, span)?;
                                }
                                Ok(t)
                            }
                            (Some(t), None) => Ok(t),
                            (None, Some(e)) => Ok(e),
                            (None, None) => Ok(expected.cloned().unwrap_or(Ty::Never)),
                        };
                    }
                }
            }
        }

        if let Some(narrowing) = self.extract_guard_narrowing(cond) {
            // Inside a Castagna intersection arm, handle exact set-theoretic
            // narrowing even on non-union types (e.g. `is-string s` when `s : 0`
            // skips the unreachable `then` branch cleanly).
            if self.intersection_arm_ctx.is_some()
                && narrowing.then_guards.len() == 1
                && narrowing.else_guard.is_some()
            {
                let (g, _) = narrowing.then_guards[0];
                if !self.mutable_symbols.contains(&g.sym) {
                    if let Some(orig_scheme) = self.env.get(&g.sym).cloned() {
                        let orig_ty = self.resolve_ty(&orig_scheme.ty);
                        if let Some(pred_ty) = g.pred.primitive_ty() {
                            let (then_sym_ty, else_sym_ty) = if g.negated {
                                (
                                    Ty::subtract(&orig_ty, &pred_ty),
                                    Ty::intersection(vec![orig_ty.clone(), pred_ty]),
                                )
                            } else {
                                (
                                    Ty::intersection(vec![orig_ty.clone(), pred_ty.clone()]),
                                    Ty::subtract(&orig_ty, &pred_ty),
                                )
                            };
                            let mut then_out: Option<Ty> = None;
                            if !matches!(then_sym_ty, Ty::Never) {
                                let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                                    core::mem::replace(&mut c.active_input, Some(then_sym_ty.clone()))
                                });
                                self.env.insert(g.sym, Scheme::mono(then_sym_ty));
                                let res = match expected {
                                    Some(exp) => {
                                        self.check_expr(then_b, exp, eff).map(|()| exp.clone())
                                    }
                                    None => self.infer(then_b, eff),
                                };
                                self.env.insert(g.sym, orig_scheme.clone());
                                if let (Some(ctx), Some(old)) =
                                    (self.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                then_out = Some(res?);
                            }
                            let mut else_out: Option<Ty> = None;
                            if !matches!(else_sym_ty, Ty::Never) {
                                let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                                    core::mem::replace(&mut c.active_input, Some(else_sym_ty.clone()))
                                });
                                self.env.insert(g.sym, Scheme::mono(else_sym_ty));
                                let res = match expected {
                                    Some(exp) => {
                                        self.check_expr(else_b, exp, eff).map(|()| exp.clone())
                                    }
                                    None => self.infer(else_b, eff),
                                };
                                self.env.insert(g.sym, orig_scheme);
                                if let (Some(ctx), Some(old)) =
                                    (self.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                else_out = Some(res?);
                            }
                            return match (then_out, else_out) {
                                (Some(t), Some(e)) => {
                                    if expected.is_none() {
                                        self.unify(&t, &e, span)?;
                                    }
                                    Ok(t)
                                }
                                (Some(t), None) => Ok(t),
                                (None, Some(e)) => Ok(e),
                                (None, None) => Ok(expected.cloned().unwrap_or(Ty::Never)),
                            };
                        }
                    }
                }
            }

            let mut saved_then: Vec<(UniqueSymbol, Scheme)> = Vec::new();
            for (g, g_span) in &narrowing.then_guards {
                match self.apply_atomic_guard(*g, g_span) {
                    Ok(Some(prev)) => saved_then.push(prev),
                    Ok(None) => {}
                    Err(err) => {
                        for (sym, old) in saved_then.into_iter().rev() {
                            self.env.insert(sym, old);
                        }
                        return Err(err);
                    }
                }
            }
            let then_res = match expected {
                Some(exp) => self.check_expr(then_b, exp, eff).map(|()| exp.clone()),
                None => self.infer(then_b, eff),
            };
            for (sym, old) in saved_then.into_iter().rev() {
                self.env.insert(sym, old);
            }

            let mut saved_else: Option<(UniqueSymbol, Scheme)> = None;
            if let Some((eg, eg_span)) = narrowing.else_guard {
                if let Ok(Some(prev)) = self.apply_atomic_guard(eg, &eg_span) {
                    saved_else = Some(prev);
                }
            }
            let else_res = match expected {
                Some(exp) => self.check_expr(else_b, exp, eff).map(|()| exp.clone()),
                None => self.infer(else_b, eff),
            };
            if let Some((sym, old)) = saved_else {
                self.env.insert(sym, old);
            }

            let then_ty = then_res?;
            let else_ty = else_res?;
            if expected.is_none() {
                self.unify(&then_ty, &else_ty, span)?;
            }
            return Ok(then_ty);
        }

        if let Some(exp) = expected {
            self.check_expr(then_b, exp, eff)?;
            self.check_expr(else_b, exp, eff)?;
            Ok(exp.clone())
        } else {
            let then_ty = self.infer(then_b, eff)?;
            let else_ty = self.infer(else_b, eff)?;
            self.unify(&then_ty, &else_ty, span)?;
            Ok(then_ty)
        }
    }

    /// Flow-sensitive occurrence-typed `match` over a `Ty::Union` scrutinee in
    /// Hybrid B mode, verifying arm narrowing and delegating Castagna structural
    /// subtraction, dead-arm redundancy, and exhaustiveness directly to the
    /// unified Maranget pattern-matrix engine in [`exhaust`].
    pub(super) fn infer_union_match_hybrid(
        &mut self,
        scrut_members: Vec<Ty>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let initial_resolved: Vec<Ty> = scrut_members.iter().map(|m| self.resolve_ty(m)).collect();
        let mut remaining = scrut_members;
        let result_ty = match expected {
            Some(exp) => exp.clone(),
            None => self.fresh_ty_var(VarKind::Any),
        };

        let mut guard_kinds: Vec<ArmGuardKind> = Vec::with_capacity(arms.len());
        let mut covered_arm_indices: Vec<usize> = Vec::new();

        for (arm_idx, arm) in arms.iter().enumerate() {
            if remaining.is_empty() {
                return Err(Syntax::error(
                    "Unreachable match arm: all union members have already been covered",
                    &arm.pattern.span,
                ));
            }

            // Case 1: Type-predicate guarded binder
            //   `| s if is-string s -> ...`
            //   `| x if not (is-string x) -> ...`
            //   `| s if and (is-string s) (str-len s > 0) -> ...`
            if let (Pattern::Symbol(sym), Some(guard)) = (&arm.pattern.item, &arm.guard) {
                if let Some(narrowing) = self.extract_guard_narrowing(guard) {
                    let matching_guards: Vec<(AtomicGuard, Span)> = narrowing
                        .then_guards
                        .iter()
                        .filter(|(g, _)| g.sym == *sym)
                        .cloned()
                        .collect();
                    if !matching_guards.is_empty() {
                        let is_pure_type_guard = narrowing.else_guard.is_some();
                        let mut cur_matched = remaining.clone();
                        for (g, g_span) in &matching_guards {
                            let (m, r) = self.partition_union_by_pred(&cur_matched, g.pred);
                            if m.is_empty() {
                                return Err(Syntax::error(
                                    "Unreachable match arm: no remaining union member matches this type guard",
                                    g_span,
                                ));
                            }
                            cur_matched = if g.negated { r } else { m };
                        }
                        if cur_matched.is_empty() {
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining union member satisfies this type guard",
                                &guard.span,
                            ));
                        }

                        // Typecheck the guard with `sym` bound to `remaining` so
                        // `and (is-string s) (str-len s > 0)` narrows naturally inside
                        // `infer_if_hybrid`, then bind `sym` to `cur_matched` for the body.
                        let orig_for_guard = Ty::union(remaining.clone());
                        let prev = self.env.insert(*sym, Scheme::mono(orig_for_guard));
                        let g_res = self
                            .infer(guard, eff)
                            .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &guard.span));
                        let body_res = g_res.and_then(|()| {
                            self.env
                                .insert(*sym, Scheme::mono(Ty::union(cur_matched.clone())));
                            match expected {
                                Some(exp) => {
                                    self.check_expr(&arm.body, exp, eff).map(|()| exp.clone())
                                }
                                None => self.infer(&arm.body, eff),
                            }
                        });
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        let resolved_matched: Vec<Ty> =
                            cur_matched.iter().map(|m| self.resolve_ty(m)).collect();
                        if is_pure_type_guard {
                            guard_kinds.push(ArmGuardKind::PureTypeGuard(resolved_matched));
                            covered_arm_indices.push(arm_idx);
                            remaining = self.recompute_remaining_union(
                                &initial_resolved,
                                arms,
                                &guard_kinds,
                                &covered_arm_indices,
                                span,
                            )?;
                        } else {
                            guard_kinds.push(ArmGuardKind::PartialTypeGuard(resolved_matched));
                        }
                        continue;
                    }
                }
            }

            // Case 2: Unconditional catch-all (`_` or bare symbol `x` without guard)
            if arm.guard.is_none() {
                match &arm.pattern.item {
                    Pattern::Wildcard => {
                        let body_ty = match expected {
                            Some(exp) => {
                                self.check_expr(&arm.body, exp, eff)?;
                                exp.clone()
                            }
                            None => self.infer(&arm.body, eff)?,
                        };
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        guard_kinds.push(ArmGuardKind::Normal);
                        covered_arm_indices.push(arm_idx);
                        remaining.clear();
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let cur_ty = Ty::union(remaining.clone());
                        let prev = self.env.insert(*sym, Scheme::mono(cur_ty));
                        let body_res = match expected {
                            Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                            None => self.infer(&arm.body, eff),
                        };
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        guard_kinds.push(ArmGuardKind::Normal);
                        covered_arm_indices.push(arm_idx);
                        remaining.clear();
                        continue;
                    }
                    _ => {}
                }
            }

            // Case 3: Concrete literal or structural pattern matching member(s) of `remaining`.
            let matched_members = self.filter_union_for_pattern(&remaining, &arm.pattern.item);
            let target_ty = if let Some(matched) = matched_members {
                if matched.is_empty() {
                    return Err(Syntax::error(
                        "Pattern does not match any remaining member of union type",
                        &arm.pattern.span,
                    ));
                }
                self.synthesize_pattern_target_ty(&matched, &arm.pattern.item)
            } else {
                Ty::union(remaining.clone())
            };

            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &target_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
            }
            let arm_res = (|| -> Result<Ty, Syntax> {
                if let Some(guard) = &arm.guard {
                    let g_ty = self.infer(guard, eff)?;
                    self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                }
                match expected {
                    Some(exp) => {
                        self.check_expr(&arm.body, exp, eff)?;
                        Ok(exp.clone())
                    }
                    None => self.infer(&arm.body, eff),
                }
            })();
            for (sym, prev) in saved {
                match prev {
                    Some(old) => {
                        self.env.insert(sym, old);
                    }
                    None => {
                        self.env.remove(&sym);
                    }
                }
            }
            let body_ty = arm_res?;
            if expected.is_none() {
                self.unify(&result_ty, &body_ty, &arm.body.span)?;
            }

            guard_kinds.push(ArmGuardKind::Normal);
            if arm.guard.is_none() {
                covered_arm_indices.push(arm_idx);
                remaining = self.recompute_remaining_union(
                    &initial_resolved,
                    arms,
                    &guard_kinds,
                    &covered_arm_indices,
                    span,
                )?;
            }
        }

        // Run unified Maranget redundancy and exhaustiveness verification over
        // the resolved union scrutinee and all recorded arm guard kinds.
        let resolved_scrut = Ty::union(initial_resolved.iter().map(|m| self.resolve_ty(m)).collect());
        exhaust::check_match_with_guards(
            arms,
            &guard_kinds,
            &resolved_scrut,
            span,
            &mut |name, args| self.resolve_adt_ctors_for_exhaust(name, args),
        )?;

        Ok(result_ty)
    }

    fn recompute_remaining_union(
        &mut self,
        initial_members: &[Ty],
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        guard_kinds: &[ArmGuardKind],
        covered_arm_indices: &[usize],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let resolved_members: Vec<Ty> = initial_members.iter().map(|m| self.resolve_ty(m)).collect();
        let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> = covered_arm_indices
            .iter()
            .map(|&idx| (&arms[idx].pattern.item, &guard_kinds[idx]))
            .collect();
        exhaust::uncovered_union_members(&covered_pairs, &resolved_members, &mut |name, args| {
            self.resolve_adt_ctors_for_exhaust(name, args)
        })
        .map_err(|()| {
            Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            )
        })
    }

    /// Filters `remaining` union members to those structurally compatible with
    /// `pat`, returning `None` only for wildcard/symbol/unclassified patterns.
    pub(super) fn filter_union_for_pattern(
        &self,
        remaining: &[Ty],
        pat: &Pattern<UniqueSymbol>,
    ) -> Option<Vec<Ty>> {
        match pat {
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
            } => {
                let req_fields: Vec<(&str, &Pattern<UniqueSymbol>)> = pat_fields
                    .iter()
                    .map(|(k, p)| (k.as_str(), &p.item))
                    .collect();
                let matched = remaining
                    .iter()
                    .filter(|m| match self.prune_ty(m) {
                        Ty::Named(n, _) => pat_rec_name.as_deref() == Some(n.as_str()),
                        Ty::Record(row) => {
                            let (rec_fields, tail) = self.flatten_field_row(&row);
                            req_fields.iter().all(|(k, p)| match rec_fields.get(*k) {
                                Some(ft) => {
                                    if let Some(ex) = pattern_exact_ty(p) {
                                        !matches!(
                                            Ty::intersection(vec![self.resolve_ty(ft), ex]),
                                            Ty::Never
                                        )
                                    } else {
                                        true
                                    }
                                }
                                None => tail.is_some(),
                            })
                        }
                        _ => false,
                    })
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Tuple(elems) => {
                let matched = remaining
                    .iter()
                    .filter(|m| match self.prune_ty(m) {
                        Ty::Tuple(ts) if ts.len() == elems.len() => {
                            elems.iter().zip(ts.iter()).all(|(e, t)| {
                                if let Some(ex) = pattern_exact_ty(&e.item) {
                                    !matches!(
                                        Ty::intersection(vec![self.resolve_ty(t), ex]),
                                        Ty::Never
                                    )
                                } else {
                                    true
                                }
                            })
                        }
                        _ => false,
                    })
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Label(tag, _) => {
                let matched = remaining
                    .iter()
                    .filter(|m| match self.prune_ty(m) {
                        Ty::Named(adt_name, _) => matches!(
                            self.type_defs.get(&adt_name),
                            Some(TypeDef::Adt(adt)) if adt.constructors.contains_key(tag)
                        ),
                        Ty::Variant(row) => {
                            let (fields, tail) = self.flatten_field_row(&row);
                            fields.contains_key(tag) || tail.is_some()
                        }
                        _ => false,
                    })
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.filter_union_for_pattern(remaining, &inner.item)
            }
            other => pattern_type_pred(other).map(|pred| {
                let (matched, _) = self.partition_union_by_pred(remaining, pred);
                matched
            }),
        }
    }

    /// Synthesizes a structural target type when multiple union members match a
    /// structural pattern (e.g., `(Int, Int) | (Int, String)` matched by `(a, b)`
    /// yields `(Int, Int | String)`; `{ a: Int } | { a: String }` matched by `{ a }`
    /// yields `{ a: Int | String | r }`; `[Int] | [String]` matched by `[h, ..t]`
    /// yields `[Int | String]`).
    pub(super) fn synthesize_pattern_target_ty(
        &mut self,
        matched: &[Ty],
        pat: &Pattern<UniqueSymbol>,
    ) -> Ty {
        if matched.len() == 1 {
            return matched[0].clone();
        }
        match pat {
            Pattern::Record {
                fields: pat_fields,
                ..
            } => {
                let mut combined_fields = BTreeMap::new();
                for (k, _) in pat_fields {
                    let mut vals = Vec::new();
                    for m in matched {
                        if let Ty::Record(row) = self.prune_ty(m) {
                            let (rec_fields, _) = self.flatten_field_row(&row);
                            if let Some(ft) = rec_fields.get(k) {
                                vals.push(ft.clone());
                            } else {
                                vals.push(self.fresh_ty_var(VarKind::Any));
                            }
                        }
                    }
                    if !vals.is_empty() {
                        combined_fields.insert(k.clone(), Ty::union(vals));
                    }
                }
                let tail = Some(self.fresh_field_row_var());
                Ty::Record(FieldRow::from_fields(combined_fields, tail))
            }
            Pattern::Tuple(elems) => {
                let mut slots = Vec::with_capacity(elems.len());
                for i in 0..elems.len() {
                    let mut col = Vec::new();
                    for m in matched {
                        if let Ty::Tuple(ts) = self.prune_ty(m) {
                            if let Some(t) = ts.get(i) {
                                col.push(t.clone());
                            }
                        }
                    }
                    slots.push(if col.is_empty() {
                        self.fresh_ty_var(VarKind::Any)
                    } else {
                        Ty::union(col)
                    });
                }
                Ty::Tuple(slots)
            }
            Pattern::List { .. } => {
                let mut elem_tys = Vec::new();
                for m in matched {
                    if let Ty::List(e) = self.prune_ty(m) {
                        elem_tys.push(*e);
                    }
                }
                if !elem_tys.is_empty() {
                    Ty::List(Box::new(Ty::union(elem_tys)))
                } else {
                    Ty::union(matched.to_vec())
                }
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.synthesize_pattern_target_ty(matched, &inner.item)
            }
            _ => Ty::union(matched.to_vec()),
        }
    }

    fn narrow_set_by_pred(&self, ty: &Ty, pred: TypePred, negated: bool) -> Ty {
        if let Some(prim) = pred.primitive_ty() {
            if negated {
                Ty::subtract(ty, &prim)
            } else {
                Ty::intersection(vec![ty.clone(), prim])
            }
        } else {
            let members = match self.prune_ty(ty) {
                Ty::Union(ms) => ms,
                other => vec![other],
            };
            let (matched, rest) = self.partition_union_by_pred(&members, pred);
            let chosen = if negated { rest } else { matched };
            if chosen.is_empty() {
                Ty::Never
            } else {
                Ty::union(chosen)
            }
        }
    }

    /// Set-theoretic `match` checking for singleton, negated, intersection, and
    /// Castagna function-intersection domains. Skips provably disjoint match arms
    /// within an active intersection arm, narrows scrutinee slices via exact
    /// set subtraction (`A \ B`), and emits pinpointed non-exhaustiveness /
    /// arm-failure diagnostics naming the exact uncovered slice.
    pub(super) fn infer_set_match_hybrid(
        &mut self,
        scrut_ty: Ty,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut remaining = self.resolve_ty(&scrut_ty);
        let result_ty = match expected {
            Some(exp) => exp.clone(),
            None => self.fresh_ty_var(VarKind::Any),
        };
        let in_inter = self.intersection_arm_ctx.is_some();
        let mut inter_inferred_outputs: Vec<Ty> = Vec::new();
        let mut covered_structural: Vec<usize> = Vec::new();

        for (arm_idx, arm) in arms.iter().enumerate() {
            if matches!(remaining, Ty::Never) {
                if in_inter {
                    continue;
                }
                return Err(Syntax::error(
                    "Unreachable match arm: all input values have already been covered",
                    &arm.pattern.span,
                ));
            }

            // Case 1: Type-predicate guarded binder (`| x if is-* x`, `| x if not (is-* x)`).
            if let (Pattern::Symbol(sym), Some(guard)) = (&arm.pattern.item, &arm.guard) {
                if let Some(narrowing) = self.extract_guard_narrowing(guard) {
                    let matching_guards: Vec<(AtomicGuard, Span)> = narrowing
                        .then_guards
                        .iter()
                        .filter(|(g, _)| g.sym == *sym)
                        .cloned()
                        .collect();
                    if !matching_guards.is_empty() {
                        let is_pure = narrowing.else_guard.is_some();
                        let mut matched = remaining.clone();
                        for (g, _) in &matching_guards {
                            matched = self.narrow_set_by_pred(&matched, g.pred, g.negated);
                        }
                        if matches!(matched, Ty::Never) {
                            if in_inter {
                                continue;
                            }
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining value matches this type guard",
                                &guard.span,
                            ));
                        }
                        let prev = self.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let g_res = self
                            .infer(guard, eff)
                            .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &guard.span));
                        let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                            core::mem::replace(&mut c.active_input, Some(matched.clone()))
                        });
                        let body_res = g_res.and_then(|()| {
                            self.env.insert(*sym, Scheme::mono(matched.clone()));
                            match expected {
                                Some(exp) => {
                                    self.check_expr(&arm.body, exp, eff).map(|()| exp.clone())
                                }
                                None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                                None => self.infer(&arm.body, eff),
                            }
                        });
                        if let (Some(ctx), Some(old)) =
                            (self.intersection_arm_ctx.as_mut(), prev_inp)
                        {
                            ctx.active_input = old;
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                self.unify(&result_ty, &body_ty, &arm.body.span)?;
                            }
                        }
                        if is_pure {
                            remaining = Ty::subtract(&remaining, &matched);
                        }
                        continue;
                    }
                }

                // Case 2: Singleton equality/inequality guard (`| n if n == 0`, `| n if n != 0`).
                if let Some((g_sym, lit_ty, negated)) = self.extract_eq_literal_guard(guard) {
                    if g_sym == *sym {
                        let matched = if negated {
                            Ty::subtract(&remaining, &lit_ty)
                        } else {
                            Ty::intersection(vec![remaining.clone(), lit_ty.clone()])
                        };
                        if matches!(matched, Ty::Never) {
                            if in_inter {
                                continue;
                            }
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining value satisfies this guard",
                                &guard.span,
                            ));
                        }
                        let prev = self.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let g_res = self
                            .infer(guard, eff)
                            .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &guard.span));
                        let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                            core::mem::replace(&mut c.active_input, Some(matched.clone()))
                        });
                        let body_res = g_res.and_then(|()| {
                            self.env.insert(*sym, Scheme::mono(matched.clone()));
                            match expected {
                                Some(exp) => {
                                    self.check_expr(&arm.body, exp, eff).map(|()| exp.clone())
                                }
                                None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                                None => self.infer(&arm.body, eff),
                            }
                        });
                        if let (Some(ctx), Some(old)) =
                            (self.intersection_arm_ctx.as_mut(), prev_inp)
                        {
                            ctx.active_input = old;
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                self.unify(&result_ty, &body_ty, &arm.body.span)?;
                            }
                        }
                        remaining = Ty::subtract(&remaining, &matched);
                        continue;
                    }
                }
            }

            // Case 3: Unconditional catch-all (`_` or bare symbol `x`).
            if arm.guard.is_none() {
                match &arm.pattern.item {
                    Pattern::Wildcard => {
                        let prev_state = self.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                core::mem::replace(&mut c.active_input, Some(remaining.clone())),
                                core::mem::replace(
                                    &mut c.catchall_pat_span,
                                    Some(arm.pattern.span.clone()),
                                ),
                            )
                        });
                        let body_res = match expected {
                            Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                            None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                            None => self.infer(&arm.body, eff),
                        };
                        if let (Some(ctx), Some((old_inp, old_pat))) =
                            (self.intersection_arm_ctx.as_mut(), prev_state)
                        {
                            ctx.active_input = old_inp;
                            ctx.catchall_pat_span = old_pat;
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                self.unify(&result_ty, &body_ty, &arm.body.span)?;
                            }
                        }
                        remaining = Ty::Never;
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let prev = self.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let prev_state = self.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                core::mem::replace(&mut c.active_input, Some(remaining.clone())),
                                core::mem::replace(
                                    &mut c.catchall_pat_span,
                                    Some(arm.pattern.span.clone()),
                                ),
                            )
                        });
                        let body_res = match expected {
                            Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                            None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                            None => self.infer(&arm.body, eff),
                        };
                        if let (Some(ctx), Some((old_inp, old_pat))) =
                            (self.intersection_arm_ctx.as_mut(), prev_state)
                        {
                            ctx.active_input = old_inp;
                            ctx.catchall_pat_span = old_pat;
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                self.unify(&result_ty, &body_ty, &arm.body.span)?;
                            }
                        }
                        remaining = Ty::Never;
                        continue;
                    }
                    _ => {}
                }
            }

            // Case 4: Exact singleton / unit literal pattern (`"a"`, `0`, `True`, `False`, `()`).
            if let Some(pat_ty) = pattern_exact_ty(&arm.pattern.item) {
                let matched = Ty::intersection(vec![remaining.clone(), pat_ty.clone()]);
                if matches!(matched, Ty::Never) {
                    if in_inter {
                        continue;
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Pattern `{}` cannot match any remaining value of type `{}`",
                            pat_ty, remaining
                        ),
                        &arm.pattern.span,
                    ));
                }
                let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                    core::mem::replace(&mut c.active_input, Some(matched.clone()))
                });
                let arm_res = (|| -> Result<Ty, Syntax> {
                    if let Some(guard) = &arm.guard {
                        let g_ty = self.infer(guard, eff)?;
                        self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                    }
                    match expected {
                        Some(exp) => {
                            self.check_expr(&arm.body, exp, eff)?;
                            Ok(exp.clone())
                        }
                        None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                        None => self.infer(&arm.body, eff),
                    }
                })();
                if let (Some(ctx), Some(old)) = (self.intersection_arm_ctx.as_mut(), prev_inp) {
                    ctx.active_input = old;
                }
                let body_ty = arm_res?;
                if expected.is_none() {
                    if in_inter {
                        inter_inferred_outputs.push(body_ty);
                    } else {
                        self.unify(&result_ty, &body_ty, &arm.body.span)?;
                    }
                }
                if arm.guard.is_none() {
                    remaining = Ty::subtract(&remaining, &pat_ty);
                }
                continue;
            }

            // Case 5: Exact arbitrary-arity tuple pattern with literal / wildcard / symbol slots
            // (enabling exact Castagna Cartesian subtraction across k-argument multi-dispatch).
            if let Pattern::Tuple(_) = &arm.pattern.item {
                if let Some(pat_dom) = pattern_domain_against(&arm.pattern.item, &remaining) {
                    let matched = Ty::intersection(vec![remaining.clone(), pat_dom.clone()]);
                    if matches!(matched, Ty::Never) {
                        if in_inter {
                            continue;
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Tuple pattern `{}` cannot match any remaining value of type `{}`",
                                pat_dom, remaining
                            ),
                            &arm.pattern.span,
                        ));
                    }
                    let bind_target = match &matched {
                        Ty::Union(ms) => self.synthesize_pattern_target_ty(ms, &arm.pattern.item),
                        other => other.clone(),
                    };
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &bind_target, &mut bound, true)?;
                    let mut saved = Vec::with_capacity(bound.len());
                    for (sym, ty) in bound {
                        saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
                    }
                    let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                        core::mem::replace(&mut c.active_input, Some(matched.clone()))
                    });
                    let arm_res = (|| -> Result<Ty, Syntax> {
                        if let Some(guard) = &arm.guard {
                            let g_ty = self.infer(guard, eff)?;
                            self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                        }
                        match expected {
                            Some(exp) => {
                                self.check_expr(&arm.body, exp, eff)?;
                                Ok(exp.clone())
                            }
                            None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                            None => self.infer(&arm.body, eff),
                        }
                    })();
                    if let (Some(ctx), Some(old)) = (self.intersection_arm_ctx.as_mut(), prev_inp) {
                        ctx.active_input = old;
                    }
                    for (sym, prev) in saved {
                        match prev {
                            Some(old) => {
                                self.env.insert(sym, old);
                            }
                            None => {
                                self.env.remove(&sym);
                            }
                        }
                    }
                    let body_ty = arm_res?;
                    if expected.is_none() {
                        if in_inter {
                            inter_inferred_outputs.push(body_ty);
                        } else {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                    }
                    if arm.guard.is_none() {
                        remaining = Ty::subtract(&remaining, &pat_dom);
                    }
                    continue;
                }
            }

            // Case 6: General structural pattern or general guarded binder.
            let cands = match &remaining {
                Ty::Union(ms) => ms.clone(),
                other => vec![other.clone()],
            };
            let matched_members = self.filter_union_for_pattern(&cands, &arm.pattern.item);
            let target_ty = if let Some(matched) = matched_members {
                if matched.is_empty() {
                    if in_inter {
                        continue;
                    }
                    return Err(Syntax::error(
                        "Pattern does not match any remaining member of type",
                        &arm.pattern.span,
                    ));
                }
                self.synthesize_pattern_target_ty(&matched, &arm.pattern.item)
            } else {
                remaining.clone()
            };

            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &target_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
            }
            let prev_inp = self.intersection_arm_ctx.as_mut().map(|c| {
                core::mem::replace(&mut c.active_input, Some(target_ty.clone()))
            });
            let arm_res = (|| -> Result<Ty, Syntax> {
                if let Some(guard) = &arm.guard {
                    let g_ty = self.infer(guard, eff)?;
                    self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                }
                match expected {
                    Some(exp) => {
                        self.check_expr(&arm.body, exp, eff)?;
                        Ok(exp.clone())
                    }
                    None if in_inter => self.refine_expr_ty_shallow(&arm.body, eff),
                    None => self.infer(&arm.body, eff),
                }
            })();
            if let (Some(ctx), Some(old)) = (self.intersection_arm_ctx.as_mut(), prev_inp) {
                ctx.active_input = old;
            }
            for (sym, prev) in saved {
                match prev {
                    Some(old) => {
                        self.env.insert(sym, old);
                    }
                    None => {
                        self.env.remove(&sym);
                    }
                }
            }
            let body_ty = arm_res?;
            if expected.is_none() {
                if in_inter {
                    inter_inferred_outputs.push(body_ty);
                } else {
                    self.unify(&result_ty, &body_ty, &arm.body.span)?;
                }
            }
            if arm.guard.is_none() {
                if self.is_irrefutable_for_ty(&arm.pattern.item, &target_ty) {
                    remaining = Ty::subtract(&remaining, &target_ty);
                } else {
                    covered_structural.push(arm_idx);
                    let rem_members = match &remaining {
                        Ty::Union(ms) => ms.clone(),
                        other => vec![other.clone()],
                    };
                    let normal_kind = ArmGuardKind::Normal;
                    let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> =
                        covered_structural
                            .iter()
                            .map(|&idx| (&arms[idx].pattern.item, &normal_kind))
                            .collect();
                    if let Ok(uncovered) = exhaust::uncovered_union_members(
                        &covered_pairs,
                        &rem_members,
                        &mut |name, args| self.resolve_adt_ctors_for_exhaust(name, args),
                    ) {
                        remaining = if uncovered.is_empty() {
                            Ty::Never
                        } else {
                            Ty::union(uncovered)
                        };
                    }
                }
            }
        }

        if !matches!(remaining, Ty::Never) {
            if let Some(ref ctx) = self.intersection_arm_ctx {
                let input_desc = match &ctx.param_name {
                    Some(name) => format!("`{} : {}`", name, self.resolve_ty(&remaining)),
                    None => format!("`{}`", self.resolve_ty(&remaining)),
                };
                let mut err = Syntax::error_with_note(
                    &format!(
                        "Intersection arm {} of {} `{}` failed: non-exhaustive match does not handle input {}",
                        ctx.arm_index, ctx.total_arms, ctx.arm_sig, input_desc
                    ),
                    Note::new_with_hint(
                        &format!("unhandled input {}", input_desc),
                        span,
                    ),
                );
                if let Some(ref arm_span) = ctx.arm_span {
                    err = err.add_note(Note::new_with_hint(
                        &format!(
                            "required by intersection arm {} of {} `{}`",
                            ctx.arm_index, ctx.total_arms, ctx.arm_sig
                        ),
                        arm_span,
                    ));
                }
                return Err(err);
            }
            return Err(Syntax::error(
                &format!(
                    "Non-exhaustive match: unhandled input `{}`",
                    self.resolve_ty(&remaining)
                ),
                span,
            ));
        }

        if expected.is_none() && in_inter {
            return Ok(if inter_inferred_outputs.is_empty() {
                Ty::Never
            } else {
                let resolved: Vec<Ty> = inter_inferred_outputs
                    .iter()
                    .map(|t| self.resolve_ty(t))
                    .collect();
                Ty::union(resolved)
            });
        }
        Ok(result_ty)
    }

    /// Sound, type-aware irrefutability check: returns `true` only when `pat` is
    /// guaranteed to match EVERY runtime value of type `ty`.
    ///
    /// Crucially, `Pattern::Lit(Lit::Unit)` is irrefutable ONLY against `Ty::Unit`,
    /// never against a union like `Int | ()`.
    pub(super) fn is_irrefutable_for_ty(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> bool {
        let pruned = self.prune_ty(ty);
        if let Some(exact) = pattern_exact_ty(pat) {
            if exact == pruned {
                return true;
            }
        }
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => true,
            Pattern::Lit(Lit::Unit) => matches!(pruned, Ty::Unit),
            Pattern::Tuple(elems) => match pruned {
                Ty::Tuple(ts) if ts.len() == elems.len() => elems
                    .iter()
                    .zip(ts.iter())
                    .all(|(e, t)| self.is_irrefutable_for_ty(&e.item, t)),
                _ => false,
            },
            Pattern::Record {
                fields: pat_fields,
                ..
            } => match pruned {
                Ty::Record(row) => {
                    let (rec_fields, _) = self.flatten_field_row(&row);
                    pat_fields.iter().all(|(k, p)| {
                        rec_fields
                            .get(k)
                            .is_some_and(|ft| self.is_irrefutable_for_ty(&p.item, ft))
                    })
                }
                _ => false,
            },
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.is_irrefutable_for_ty(&inner.item, &pruned)
            }
            _ => false,
        }
    }
}

fn is_bool_lit(sst: &SST, expected: bool) -> bool {
    match sst {
        SST::Base(Base::Lit(Lit::Boolean(b))) => *b == expected,
        SST::Base(Base::Block(stmts)) if stmts.len() == 1 => is_bool_lit(&stmts[0].item, expected),
        _ => false,
    }
}

fn sst_singleton_ty(sst: &SST) -> Option<Ty> {
    match sst {
        SST::Base(Base::Lit(Lit::Unit)) => Some(Ty::Unit),
        SST::Base(Base::Lit(Lit::Boolean(b))) => Some(Ty::singleton_bool(*b)),
        SST::Base(Base::Lit(Lit::Integer(n))) => Some(Ty::singleton_int(*n)),
        SST::Base(Base::Lit(Lit::String(s))) => Some(Ty::singleton_str(s.clone())),
        SST::Base(Base::Lit(Lit::Keyword(k))) => Some(Ty::singleton_keyword(k.clone())),
        SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match &inner.item {
            SST::Base(Base::Lit(Lit::Integer(n))) => n.checked_neg().map(Ty::singleton_int),
            _ => None,
        },
        SST::Base(Base::Block(stmts)) if stmts.len() == 1 => sst_singleton_ty(&stmts[0].item),
        _ => None,
    }
}

fn pattern_exact_ty(pat: &Pattern<UniqueSymbol>) -> Option<Ty> {
    match pat {
        Pattern::Lit(Lit::Unit) => Some(Ty::Unit),
        Pattern::Lit(Lit::Boolean(b)) => Some(Ty::singleton_bool(*b)),
        Pattern::Lit(Lit::Integer(n)) => Some(Ty::singleton_int(*n)),
        Pattern::Lit(Lit::String(s)) => Some(Ty::singleton_str(s.clone())),
        Pattern::Lit(Lit::Keyword(k)) => Some(Ty::singleton_keyword(k.clone())),
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => pattern_exact_ty(&inner.item),
        _ => None,
    }
}

/// Computes the exact set-theoretic domain matched by `pat` against `ty` for
/// arbitrary-arity tuples built from literals, wildcards, symbols, and nested tuples.
fn pattern_domain_against(pat: &Pattern<UniqueSymbol>, ty: &Ty) -> Option<Ty> {
    if let Ty::Union(members) = ty {
        let mut slices = Vec::new();
        for m in members {
            if let Some(sub) = pattern_domain_against(pat, m) {
                let inter = Ty::intersection(vec![m.clone(), sub]);
                if !matches!(inter, Ty::Never) {
                    slices.push(inter);
                }
            }
        }
        return Some(Ty::union(slices));
    }
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => Some(ty.clone()),
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
            pattern_domain_against(&inner.item, ty)
        }
        Pattern::Tuple(elems) => match ty {
            Ty::Tuple(ts) if ts.len() == elems.len() => {
                let mut slots = Vec::with_capacity(elems.len());
                for (e, t) in elems.iter().zip(ts.iter()) {
                    slots.push(pattern_domain_against(&e.item, t)?);
                }
                if slots.iter().any(|s| matches!(s, Ty::Never)) {
                    Some(Ty::Never)
                } else {
                    Some(Ty::Tuple(slots))
                }
            }
            _ => Some(Ty::Never),
        },
        other => pattern_exact_ty(other),
    }
}

fn pattern_type_pred(pat: &Pattern<UniqueSymbol>) -> Option<TypePred> {
    match pat {
        Pattern::Lit(Lit::Unit) => Some(TypePred::Unit),
        Pattern::Lit(Lit::Integer(_)) => Some(TypePred::Int),
        Pattern::Lit(Lit::Float(_)) => Some(TypePred::Float),
        Pattern::Lit(Lit::Rat(_)) => Some(TypePred::Rat),
        Pattern::Lit(Lit::Regex(_)) => Some(TypePred::Regex),
        Pattern::Lit(Lit::Decimal(_)) => None,
        Pattern::Lit(Lit::Boolean(_)) => Some(TypePred::Bool),
        Pattern::Lit(Lit::String(_)) => Some(TypePred::String),
        Pattern::Lit(Lit::Keyword(_)) => Some(TypePred::Keyword),
        Pattern::List { .. } => Some(TypePred::List),
        Pattern::Record { .. } => Some(TypePred::Record),
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => pattern_type_pred(&inner.item),
        _ => None,
    }
}
