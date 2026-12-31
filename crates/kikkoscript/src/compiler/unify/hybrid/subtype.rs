use crate::{
    common::{
        Span,
        EffectRow, FieldRow, SingletonTy, Ty, VarKind,
    },
    compat::*,
    compiler::{
        syntax::{Note, Syntax},
        unify::{
            RowVarState, TypeDef, Unifier, MAX_HYBRID_BACKTRACK_DEPTH, MAX_HYBRID_SUBTYPE_DEPTH,
            MAX_UNIFY_STEPS,
        },
    },
};

use super::{TypePred, Variance};

/// Maximum cumulative node/expansion steps allowed inside a single read-only
/// runtime-representation walk (overlap, predicate, literal, or pattern match).
pub(super) const REP_WALK_BUDGET: usize = 512;
pub(super) const REP_WALK_MAX_DEPTH: usize = 16;

/// Shared step budget and active-alias cycle guard threaded through all
/// read-only runtime-representation and trait-resolution walkers so cyclic or
/// exponentially expanding aliases always fail closed in bounded time and memory.
pub(in crate::compiler::unify) struct RepWalkCtx {
    pub(in crate::compiler::unify) budget: usize,
    pub(in crate::compiler::unify) str_steps: usize,
    pub(in crate::compiler::unify) visited: HashSet<String>,
}

impl RepWalkCtx {
    pub(in crate::compiler::unify) fn new() -> Self {
        Self::with_budget(REP_WALK_BUDGET)
    }

    pub(in crate::compiler::unify) fn with_budget(budget: usize) -> Self {
        Self {
            budget,
            str_steps: 0,
            visited: HashSet::new(),
        }
    }

    #[inline]
    pub(in crate::compiler::unify) fn tick(&mut self) -> bool {
        if self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        true
    }

    #[inline]
    pub(in crate::compiler::unify) fn str_eq(&mut self, a: &str, b: &str) -> bool {
        if a.len() != b.len() {
            return false;
        }
        if core::ptr::eq(a.as_ptr(), b.as_ptr()) {
            return true;
        }
        self.str_steps = self
            .str_steps
            .saturating_add(super::super::cost::str_cost(a));
        a == b
    }

    #[inline]
    pub(in crate::compiler::unify) fn consumed_steps(&self, initial_budget: usize) -> usize {
        initial_budget
            .saturating_sub(self.budget)
            .saturating_add(self.str_steps)
    }
}

/// Zero-copy borrowed view of an exact unit or singleton literal for
/// read-only representation walks without heap-cloning string or keyword payloads.
#[derive(Clone, Copy)]
pub(super) enum ExactLitRef<'a> {
    Unit,
    Bool(bool),
    Int(i64),
    String(&'a str),
    Keyword(&'a str),
}

impl<'a> ExactLitRef<'a> {
    #[inline]
    pub(super) fn from_ty(ty: &'a Ty) -> Option<Self> {
        match ty {
            Ty::Unit => Some(Self::Unit),
            Ty::Singleton(SingletonTy::Bool(b)) => Some(Self::Bool(*b)),
            Ty::Singleton(SingletonTy::Int(n)) => Some(Self::Int(*n)),
            Ty::Singleton(SingletonTy::String(s)) => Some(Self::String(s.as_ref())),
            Ty::Singleton(SingletonTy::Keyword(k)) => Some(Self::Keyword(k.as_ref())),
            _ => None,
        }
    }
}

#[inline]
fn singleton_eq(a: &SingletonTy, b: &SingletonTy, ctx: &mut RepWalkCtx) -> bool {
    match (a, b) {
        (SingletonTy::Bool(x), SingletonTy::Bool(y)) => x == y,
        (SingletonTy::Int(x), SingletonTy::Int(y)) => x == y,
        (SingletonTy::String(x), SingletonTy::String(y)) => ctx.str_eq(x.as_ref(), y.as_ref()),
        (SingletonTy::Keyword(x), SingletonTy::Keyword(y)) => ctx.str_eq(x.as_ref(), y.as_ref()),
        _ => false,
    }
}

#[inline]
fn ty_covers_exact_lit(ty: &Ty, lit: ExactLitRef<'_>, ctx: &mut RepWalkCtx) -> bool {
    match (ty, lit) {
        (Ty::Unit, ExactLitRef::Unit)
        | (Ty::Bool, ExactLitRef::Bool(_))
        | (Ty::Int, ExactLitRef::Int(_))
        | (Ty::String, ExactLitRef::String(_))
        | (Ty::Keyword, ExactLitRef::Keyword(_)) => true,
        (Ty::Singleton(SingletonTy::Bool(a)), ExactLitRef::Bool(b)) => *a == b,
        (Ty::Singleton(SingletonTy::Int(a)), ExactLitRef::Int(b)) => *a == b,
        (Ty::Singleton(SingletonTy::String(a)), ExactLitRef::String(b)) => {
            ctx.str_eq(a.as_ref(), b)
        }
        (Ty::Singleton(SingletonTy::Keyword(a)), ExactLitRef::Keyword(b)) => {
            ctx.str_eq(a.as_ref(), b)
        }
        _ => false,
    }
}

/// Read-only type argument binding used while inspecting the underlying runtime
/// representation of nested `PortableTypeExpr` aliases and contracts without
/// mutating the unifier's type-variable arena.
#[derive(Clone)]
pub(super) enum PortableRepArg {
    Ty(Ty),
    Portable(crate::compiler::interface::PortableTypeExpr),
}

#[derive(Clone, Copy)]
enum RepView<'a> {
    Ty(&'a Ty),
    Portable(
        &'a crate::compiler::interface::PortableTypeExpr,
        &'a [PortableRepArg],
    ),
}

#[inline]
fn is_singleton_strict_subtype(sub: &Ty, sup: &Ty) -> bool {
    matches!(
        (sub, sup),
        (Ty::Singleton(SingletonTy::Bool(_)), Ty::Bool)
            | (Ty::Singleton(SingletonTy::Int(_)), Ty::Int)
            | (Ty::Singleton(SingletonTy::String(_)), Ty::String)
            | (Ty::Singleton(SingletonTy::Keyword(_)), Ty::Keyword)
    )
}

#[inline]
fn is_concrete_leaf_scalar(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Singleton(_)
            | Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Float
            | Ty::Rat
            | Ty::Bytes
            | Ty::Regex
            | Ty::FloatArray
    )
}

#[inline]
fn is_leaf_scalar_subtype(leaf: &Ty, sup: &Ty) -> bool {
    leaf == sup || is_singleton_strict_subtype(leaf, sup)
}

#[inline]
fn is_o1_equal_leaf(a: &Ty, b: &Ty) -> bool {
    matches!(
        (a, b),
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
            | (Ty::Never, Ty::Never)
    ) || matches!(
        (a, b),
        (
            Ty::Singleton(SingletonTy::Bool(x)),
            Ty::Singleton(SingletonTy::Bool(y))
        ) if x == y
    ) || matches!(
        (a, b),
        (
            Ty::Singleton(SingletonTy::Int(x)),
            Ty::Singleton(SingletonTy::Int(y))
        ) if x == y
    ) || matches!(
        (a, b),
        (
            Ty::Singleton(SingletonTy::String(x)),
            Ty::Singleton(SingletonTy::String(y))
        ) if Arc::ptr_eq(x, y)
    ) || matches!(
        (a, b),
        (
            Ty::Singleton(SingletonTy::Keyword(x)),
            Ty::Singleton(SingletonTy::Keyword(y))
        ) if Arc::ptr_eq(x, y)
    ) || matches!(
        (a, b),
        (Ty::Skolem(id1, _), Ty::Skolem(id2, _)) if id1 == id2
    ) || matches!(
        (a, b),
        (Ty::Var(v1), Ty::Var(v2)) if v1 == v2
    )
}

/// Returns `true` when `members` provably covers the entire runtime universe
/// (`Top`), e.g. `0 | not 0`, `Int | not Int`, `true | not true`, or
/// `Bool | not true`, without trusting raw `Ty::subtract` on opaque `Ty::Named`.
pub(super) fn is_universal_union(members: &[Ty]) -> bool {
    let mut flat: Vec<&Ty> = Vec::new();
    fn collect<'a>(t: &'a Ty, out: &mut Vec<&'a Ty>, depth: usize) {
        if depth > 16 {
            return;
        }
        match t {
            Ty::Union(ms) => {
                for m in ms {
                    collect(m, out, depth + 1);
                }
            }
            other => out.push(other),
        }
    }
    for m in members {
        collect(m, &mut flat, 0);
    }
    fn covered_by_members(target: &Ty, flat: &[&Ty], depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        if matches!(target, Ty::Never) {
            return true;
        }
        if flat
            .iter()
            .any(|&m| m == target || is_singleton_strict_subtype(target, m))
        {
            return true;
        }
        match target {
            Ty::Union(parts) => parts
                .iter()
                .all(|p| covered_by_members(p, flat, depth + 1)),
            Ty::Bool => {
                covered_by_members(&Ty::singleton_bool(true), flat, depth + 1)
                    && covered_by_members(&Ty::singleton_bool(false), flat, depth + 1)
            }
            _ => false,
        }
    }
    for m in &flat {
        if let Ty::Neg(inner) = m {
            if covered_by_members(inner, &flat, 0) {
                return true;
            }
        }
    }
    false
}

fn portable_covers_exact_lit(
    te: &crate::compiler::interface::PortableTypeExpr,
    lit: ExactLitRef<'_>,
    ctx: &mut RepWalkCtx,
) -> bool {
    use crate::compiler::interface::PortableTypeExpr;
    match (te, lit) {
        (PortableTypeExpr::Unit, ExactLitRef::Unit)
        | (PortableTypeExpr::Bool, ExactLitRef::Bool(_))
        | (PortableTypeExpr::Int, ExactLitRef::Int(_))
        | (PortableTypeExpr::String, ExactLitRef::String(_)) => true,
        (PortableTypeExpr::LitBool(b1), ExactLitRef::Bool(b2)) => *b1 == b2,
        (PortableTypeExpr::LitInt(n1), ExactLitRef::Int(n2)) => *n1 == n2,
        (PortableTypeExpr::LitString(s1), ExactLitRef::String(s2)) => ctx.str_eq(s1.as_str(), s2),
        (PortableTypeExpr::LitKeyword(k1), ExactLitRef::Keyword(k2)) => {
            ctx.str_eq(k1.as_str(), k2)
        }
        (PortableTypeExpr::Named(name, _), ExactLitRef::Unit) => name == "Unit",
        (PortableTypeExpr::Named(name, _), ExactLitRef::Bool(_)) => name == "Bool",
        (PortableTypeExpr::Named(name, _), ExactLitRef::Int(_)) => name == "Int",
        (PortableTypeExpr::Named(name, _), ExactLitRef::String(_)) => name == "String",
        (PortableTypeExpr::Named(name, _), ExactLitRef::Keyword(_)) => name == "Keyword",
        _ => false,
    }
}

/// Returns `true` if `root` structurally contains any `Ty::Neg(_)` node
/// (used to flag set-theoretic negation / universal-union subsumption that
/// could otherwise erase local `EffectTag`s).
pub(super) fn ty_contains_neg(root: &Ty) -> bool {
    crate::compiler::unify::walk::visit_ty_structural(
        root,
        Some(1024),
        || core::ops::ControlFlow::Break(true),
        |ev| match ev {
            crate::compiler::unify::walk::StructuralEvent::Ty(Ty::Neg(_)) => {
                core::ops::ControlFlow::Break(true)
            }
            _ => core::ops::ControlFlow::Continue(()),
        },
    )
    .unwrap_or(false)
}

/// Returns `true` if `root` structurally contains any `Ty::Intersection(_)`
/// node (used to flag set-theoretic `Ty::subtract` subsumption paths that
/// could otherwise drop an intersection conjunct carrying a local `EffectTag`
/// when wrapped inside a compound type such as a tuple).
pub(super) fn ty_contains_intersection(root: &Ty) -> bool {
    crate::compiler::unify::walk::visit_ty_structural(
        root,
        Some(1024),
        || core::ops::ControlFlow::Break(true),
        |ev| match ev {
            crate::compiler::unify::walk::StructuralEvent::Ty(Ty::Intersection(_)) => {
                core::ops::ControlFlow::Break(true)
            }
            _ => core::ops::ControlFlow::Continue(()),
        },
    )
    .unwrap_or(false)
}

impl Unifier {
    /// Covariant effect-row subtyping `e1 <: e2`: every effect `e1` may perform
    /// must be permitted by `e2`, without mutating closed source rows (`{} <: <Ask>`
    /// and `<Eff-A> <: <Eff-A, Eff-B>` hold with zero mutation).
    ///
    /// When `self.effects.strict_effect_match` is set (Pass 1 of union candidate search),
    /// rejects any match that would pollute an open `e1` row with extra effects
    /// from `e2`.
    pub(in crate::compiler::unify) fn check_effect_subtype(
        &mut self,
        e1: &EffectRow,
        e2: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags1, tail1) = self.flatten_effect_row(e1);
        let (tags2, tail2) = self.flatten_effect_row(e2);
        for t in &tags1 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }
        for t in &tags2 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }
        let only1: BTreeSet<crate::common::EffectTag> = tags1
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags2))
            .cloned()
            .collect();
        let only2: BTreeSet<crate::common::EffectTag> = tags2
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags1))
            .cloned()
            .collect();

        let eff_err = |missing: &BTreeSet<crate::common::EffectTag>| -> Syntax {
            let names: Vec<&str> = missing.iter().map(|t| t.name.as_str()).collect();
            Syntax::error(
                &format!(
                    "Effect mismatch: unhandled effect(s) `<{}>`",
                    names.join(", ")
                ),
                span,
            )
        };

        if self.effects.strict_effect_match {
            if !only1.is_empty() {
                return Err(eff_err(&only1));
            }
            if tail1.is_some() && !only2.is_empty() {
                return Err(eff_err(&only2));
            }
            return match (tail1, tail2) {
                (None, _) => Ok(()),
                (Some(v1), None) => {
                    self.set_row_var_checked(
                        v1,
                        RowVarState::LinkEffect(EffectRow::Empty),
                        span,
                    )?;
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
                    if let Some((min_id, ref mut cands)) = self.effects.closed_eff_candidates {
                        if v2.0 >= min_id {
                            cands.push(v2);
                        }
                    }
                    Ok(())
                } else {
                    let v2_lvl = self.row_level(v2);
                    self.check_skolem_effect_tags(&only1, v2_lvl, span)?;
                    let fresh_id = crate::common::RowVarId(self.arena.row_vars.len());
                    self.arena.row_vars
                        .push(RowVarState::UnboundEffect { level: v2_lvl });
                    self.set_row_var_checked(
                        v2,
                        RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                        span,
                    )?;
                    if let Some((min_id, ref mut cands)) = self.effects.closed_eff_candidates {
                        if v2.0 >= min_id {
                            cands.push(fresh_id);
                        }
                    }
                    Ok(())
                }
            }
            (Some(v1), None) => {
                if !only1.is_empty() {
                    return Err(eff_err(&only1));
                }
                let v1_lvl = self.row_level(v1);
                self.check_skolem_effect_tags(&only2, v1_lvl, span)?;
                self.set_row_var_checked(
                    v1,
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, None)),
                    span,
                )?;
                Ok(())
            }
            (Some(v1), Some(v2)) if v1 == v2 => {
                if only1.is_empty() {
                    // `tags1 ∪ v ⊆ tags2 ∪ v` holds for every instantiation of `v`
                    // whenever `tags1 ⊆ tags2` (`only1` is empty). Avoid collapsing
                    // subtyping into row equality, which would trigger a spurious
                    // `Infinite effect row cycle` when a monomorphic callback or
                    // scope handle is invoked both outside and inside an effect
                    // handler (`handle`, `run-state`, `with-mock-term`, etc.).
                    Ok(())
                } else {
                    // `only1 ∪ v ⊆ v` requires `v` to already carry every tag in
                    // `only1`, i.e. `v = only1 ∪ v_fresh` (for example when
                    // `k.decline ()` with `Extend(tag, outer_eff)` is invoked
                    // inside an open-row handler whose ambient row is `outer_eff`).
                    crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(only1.len()),
                        "Type inference exceeded unification complexity limit while widening open effect row",
                        span,
                    )?;
                    let v1_lvl = self.row_level(v1);
                    self.check_skolem_effect_tags(&only1, v1_lvl, span)?;
                    let fresh_id = crate::common::RowVarId(self.arena.row_vars.len());
                    self.arena
                        .row_vars
                        .push(RowVarState::UnboundEffect { level: v1_lvl });
                    self.set_row_var_checked(
                        v1,
                        RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                        span,
                    )?;
                    if let Some((min_id, ref mut cands)) = self.effects.closed_eff_candidates {
                        if v1.0 >= min_id {
                            cands.push(fresh_id);
                        }
                    }
                    Ok(())
                }
            }
            (Some(_), Some(_)) => self.unify_effect_row(e1, e2, span),
        }
    }

    /// Joins two effect rows covariantly (`e1 ⊔ e2`), widening closed/narrower
    /// rows to their normalized union without mutating open row tails or
    /// unrelated base types.
    fn join_effect_rows(
        &mut self,
        e1: &EffectRow,
        e2: &EffectRow,
        span: &Span,
    ) -> Result<EffectRow, Syntax> {
        let (tags1, tail1) = self.flatten_effect_row(e1);
        let (tags2, tail2) = self.flatten_effect_row(e2);
        for t in &tags1 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }
        for t in &tags2 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }
        let mut union_tags = tags1;
        union_tags.extend(tags2);
        crate::common::EffectTag::normalize_set(&mut union_tags);
        match (tail1, tail2) {
            (None, None) => Ok(EffectRow::from_tags(union_tags, None)),
            (None, Some(v2)) => Ok(EffectRow::from_tags(union_tags, Some(v2))),
            (Some(v1), None) => Ok(EffectRow::from_tags(union_tags, Some(v1))),
            (Some(v1), Some(v2)) if v1 == v2 => Ok(EffectRow::from_tags(union_tags, Some(v1))),
            (Some(_), Some(_)) => {
                self.unify_effect_row(e1, e2, span)?;
                Ok(e1.clone())
            }
        }
    }

    /// Joins two branch/element types (`if`, `match`, list literals), permitting
    /// covariant effect-row widening between structurally identical function
    /// types while preserving strict Hybrid B rejection of distinct base types
    /// (zero implicit union widening).
    pub(in crate::compiler::unify) fn join_effect_types(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if self.ty_needs_bidirectional(a) || self.ty_needs_bidirectional(b) {
            let join_mark = self.begin_trail();
            let mut memo_ty: HashMap<(crate::common::TyVarId, crate::common::TyVarId), Ty> =
                HashMap::new();
            let mut memo_row: HashMap<
                (crate::common::RowVarId, crate::common::RowVarId),
                FieldRow,
            > = HashMap::new();
            match self.with_silent_mismatch(|u| {
                u.join_effect_types_inner(a, b, span, 0, &mut memo_ty, &mut memo_row)
            }) {
                Ok(joined) => {
                    self.commit_trail(join_mark);
                    return Ok(joined);
                }
                Err(err) => {
                    self.rollback_trail(join_mark);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
                }
            }
        }
        self.unify(a, b, span)?;
        Ok(a.clone())
    }

    fn join_field_rows_inner(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        span: &Span,
        depth: usize,
        memo_ty: &mut HashMap<(crate::common::TyVarId, crate::common::TyVarId), Ty>,
        memo_row: &mut HashMap<(crate::common::RowVarId, crate::common::RowVarId), FieldRow>,
    ) -> Result<Option<FieldRow>, Syntax> {
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        if depth > 64 {
            return Ok(None);
        }
        let rv1_opt = self.follow_row_var_link_chain(r1);
        let rv2_opt = self.follow_row_var_link_chain(r2);
        if let (Some(rv1), Some(rv2)) = (rv1_opt, rv2_opt) {
            if rv1 == rv2 {
                return Ok(Some(FieldRow::Var(rv1)));
            }
            if let Some(cached) = memo_row.get(&(rv1, rv2)) {
                return Ok(Some(cached.clone()));
            }
        }

        let step_row = |u: &Unifier, r: &FieldRow, rv_opt: Option<crate::common::RowVarId>| -> Option<FieldRow> {
            if let Some(rv) = rv_opt {
                match u.arena.row_vars.get(rv.0) {
                    Some(RowVarState::LinkField(next)) => Some(next.clone()),
                    _ => None,
                }
            } else {
                Some(r.clone())
            }
        };
        let (Some(s1), Some(s2)) = (step_row(self, r1, rv1_opt), step_row(self, r2, rv2_opt)) else {
            return Ok(None);
        };

        let joined_row = match (&s1, &s2) {
            (FieldRow::Empty, FieldRow::Empty) => FieldRow::Empty,
            (
                FieldRow::Extend {
                    label: l1,
                    ty: v1,
                    tail: t1,
                },
                FieldRow::Extend {
                    label: l2,
                    ty: v2,
                    tail: t2,
                },
            ) if l1 == l2 => {
                let jv = self.join_effect_types_inner(
                    v1,
                    v2,
                    span,
                    depth + 1,
                    memo_ty,
                    memo_row,
                )?;
                let Some(jt) = self.join_field_rows_inner(
                    t1,
                    t2,
                    span,
                    depth + 1,
                    memo_ty,
                    memo_row,
                )?
                else {
                    return Ok(None);
                };
                FieldRow::Extend {
                    label: l1.clone(),
                    ty: Box::new(jv),
                    tail: Box::new(jt),
                }
            }
            (row1, row2) => {
                let flatten_closed = |u: &mut Unifier,
                                      start: &FieldRow|
                 -> Result<Option<BTreeMap<String, Ty>>, Syntax> {
                    let mut fields = BTreeMap::new();
                    let mut cur = start;
                    loop {
                        u.limits.unify_steps += 1;
                        if u.limits.unify_steps > MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                span,
                            ));
                        }
                        match cur {
                            FieldRow::Empty => return Ok(Some(fields)),
                            FieldRow::Extend { label, ty, tail } => {
                                fields
                                    .entry(label.clone())
                                    .or_insert_with(|| (**ty).clone());
                                cur = tail;
                            }
                            FieldRow::Var(rv) => match u.arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkField(next)) => cur = next,
                                _ => return Ok(None),
                            },
                        }
                    }
                };
                let (Some(f1), Some(f2)) =
                    (flatten_closed(self, row1)?, flatten_closed(self, row2)?)
                else {
                    return Ok(None);
                };
                if f1.len() != f2.len() || !f1.keys().all(|k| f2.contains_key(k)) {
                    return Ok(None);
                }
                let mut out = BTreeMap::new();
                for (k, v1) in &f1 {
                    let v2 = &f2[k];
                    out.insert(
                        k.clone(),
                        self.join_effect_types_inner(v1, v2, span, depth + 1, memo_ty, memo_row)?,
                    );
                }
                FieldRow::from_fields(out, None)
            }
        };

        if let (Some(rv1), Some(rv2)) = (rv1_opt, rv2_opt) {
            let fresh_rv = crate::common::RowVarId(self.arena.row_vars.len());
            self.arena.row_vars.push(RowVarState::LinkField(joined_row));
            let wrapped = FieldRow::Var(fresh_rv);
            memo_row.insert((rv1, rv2), wrapped.clone());
            Ok(Some(wrapped))
        } else {
            Ok(Some(joined_row))
        }
    }

    fn join_effect_types_inner(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: &Span,
        depth: usize,
        memo_ty: &mut HashMap<(crate::common::TyVarId, crate::common::TyVarId), Ty>,
        memo_row: &mut HashMap<(crate::common::RowVarId, crate::common::RowVarId), FieldRow>,
    ) -> Result<Ty, Syntax> {
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        let a_var = self.follow_ty_var_link_chain(a);
        let b_var = self.follow_ty_var_link_chain(b);
        if let (Some(id1), Some(id2)) = (a_var, b_var) {
            if id1 == id2 {
                return Ok(Ty::Var(id1));
            }
            if let Some(cached) = memo_ty.get(&(id1, id2)) {
                return Ok(cached.clone());
            }
        }
        if depth > 64 {
            self.unify(a, b, span)?;
            return Ok(a.clone());
        }
        let pa = self.prune_ty(a);
        let pb = self.prune_ty(b);
        let joined = match (pa, pb) {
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
                let ret =
                    self.join_effect_types_inner(&r1, &r2, span, depth + 1, memo_ty, memo_row)?;
                let effect = self.join_effect_rows(&e1, &e2, span)?;
                Ty::Function {
                    arg: a1,
                    ret: Box::new(ret),
                    effect,
                }
            }
            (
                Ty::Function {
                    arg,
                    ret,
                    effect,
                },
                Ty::Var(tv),
            )
            | (
                Ty::Var(tv),
                Ty::Function {
                    arg,
                    ret,
                    effect,
                },
            ) => {
                let (tags, tail) = self.flatten_effect_row(&effect);
                if tail.is_none() {
                    let fresh_v = self.fresh_effect_row_var();
                    let ret_var = self.fresh_ty_var(crate::common::VarKind::Any);
                    let var_fn = Ty::Function {
                        arg: arg.clone(),
                        ret: Box::new(ret_var.clone()),
                        effect: EffectRow::Var(fresh_v),
                    };
                    self.unify(&Ty::Var(tv), &var_fn, span)?;
                    let joined_ret = self.join_effect_types_inner(
                        &ret,
                        &ret_var,
                        span,
                        depth + 1,
                        memo_ty,
                        memo_row,
                    )?;
                    Ty::Function {
                        arg,
                        ret: Box::new(joined_ret),
                        effect: EffectRow::from_tags(tags, Some(fresh_v)),
                    }
                } else {
                    let fn_ty = Ty::Function { arg, ret, effect };
                    self.unify(&Ty::Var(tv), &fn_ty, span)?;
                    fn_ty
                }
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                let mut out = Vec::with_capacity(xs.len());
                for (x, y) in xs.iter().zip(ys.iter()) {
                    out.push(self.join_effect_types_inner(
                        x,
                        y,
                        span,
                        depth + 1,
                        memo_ty,
                        memo_row,
                    )?);
                }
                Ty::Tuple(out)
            }
            (Ty::List(x), Ty::List(y)) => Ty::List(Box::new(self.join_effect_types_inner(
                &x,
                &y,
                span,
                depth + 1,
                memo_ty,
                memo_row,
            )?)),
            (Ty::Set(x), Ty::Set(y)) => Ty::Set(Box::new(self.join_effect_types_inner(
                &x,
                &y,
                span,
                depth + 1,
                memo_ty,
                memo_row,
            )?)),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify(&k1, &k2, span)?;
                let v =
                    self.join_effect_types_inner(&v1, &v2, span, depth + 1, memo_ty, memo_row)?;
                Ty::Map(k1, Box::new(v))
            }
            (Ty::Record(r1), Ty::Record(r2)) => {
                if let Some(joined_row) =
                    self.join_field_rows_inner(&r1, &r2, span, depth + 1, memo_ty, memo_row)?
                {
                    Ty::Record(joined_row)
                } else {
                    self.unify(&Ty::Record(r1), &Ty::Record(r2), span)?;
                    a.clone()
                }
            }
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                let variances = self.adt_param_variances(&n1).map_err(|()| {
                    Syntax::error(
                        "Type inference exceeded unification complexity limit while computing type variance",
                        span,
                    )
                })?;
                if variances.len() == a1.len() {
                    let mut out = Vec::with_capacity(a1.len());
                    for ((x, y), var) in a1.iter().zip(a2.iter()).zip(variances) {
                        match var {
                            Variance::Covariant => {
                                out.push(self.join_effect_types_inner(
                                    x,
                                    y,
                                    span,
                                    depth + 1,
                                    memo_ty,
                                    memo_row,
                                )?);
                            }
                            Variance::Bivariant
                            | Variance::Contravariant
                            | Variance::Invariant => {
                                self.unify(x, y, span)?;
                                out.push(x.clone());
                            }
                        }
                    }
                    Ty::Named(n1, out)
                } else {
                    self.unify(&Ty::Named(n1.clone(), a1.clone()), &Ty::Named(n2, a2), span)?;
                    Ty::Named(n1, a1)
                }
            }
            (pa, pb) => {
                self.unify(&pa, &pb, span)?;
                pa
            }
        };
        let boxed = self.box_mono_ty(joined);
        if let (Some(id1), Some(id2)) = (a_var, b_var) {
            memo_ty.insert((id1, id2), boxed.clone());
        }
        Ok(boxed)
    }

    /// Replaces closed effect rows in strictly covariant positions of an
    /// unannotated `mut` binding's initial type with fresh open effect row
    /// variables (preserving all explicit tags) so subsequent `:=` reassignments
    /// to wider-effect functions typecheck while keeping closed-pure calls sound.
    pub(in crate::compiler::unify) fn open_covariant_closed_effects(&mut self, ty: Ty) -> Ty {
        use crate::common::{RowVarId, TyVarId};
        use crate::compiler::unify::TyVarState;

        struct OpenEffectsCtx {
            has_closed_ty: HashMap<TyVarId, Option<bool>>,
            has_closed_row: HashMap<RowVarId, Option<bool>>,
            visiting_vars: HashSet<TyVarId>,
            unchanged_vars: HashSet<TyVarId>,
            visiting_rows: HashSet<RowVarId>,
            unchanged_rows: HashMap<RowVarId, bool>,
            budget: usize,
        }

        impl OpenEffectsCtx {
            fn new() -> Self {
                Self {
                    has_closed_ty: HashMap::new(),
                    has_closed_row: HashMap::new(),
                    visiting_vars: HashSet::new(),
                    unchanged_vars: HashSet::new(),
                    visiting_rows: HashSet::new(),
                    unchanged_rows: HashMap::new(),
                    budget: 20_000,
                }
            }

            #[inline]
            fn tick(&mut self, unify_steps: &mut usize) -> Result<(), ()> {
                if self.budget == 0 || *unify_steps >= MAX_UNIFY_STEPS {
                    self.budget = 0;
                    return Err(());
                }
                self.budget -= 1;
                *unify_steps += 1;
                Ok(())
            }

            fn charge_clone_ty(&mut self, ty: &Ty, unify_steps: &mut usize) -> Result<Ty, ()> {
                let limit = self.budget.min(MAX_UNIFY_STEPS.saturating_sub(*unify_steps));
                let cost = crate::common::ty_node_count_capped(ty, limit.saturating_add(1));
                if cost > limit {
                    self.budget = 0;
                    return Err(());
                }
                self.budget -= cost;
                *unify_steps += cost;
                Ok(ty.clone())
            }

            fn charge_clone_field_row(
                &mut self,
                row: &FieldRow,
                unify_steps: &mut usize,
            ) -> Result<FieldRow, ()> {
                let limit = self.budget.min(MAX_UNIFY_STEPS.saturating_sub(*unify_steps));
                let mut cost = 0usize;
                let mut cur = row;
                loop {
                    cost = cost.saturating_add(1);
                    if cost > limit {
                        self.budget = 0;
                        return Err(());
                    }
                    match cur {
                        FieldRow::Empty | FieldRow::Var(_) => break,
                        FieldRow::Extend { ty, tail, .. } => {
                            let rem = limit - cost;
                            let tc =
                                crate::common::ty_node_count_capped(ty, rem.saturating_add(1));
                            if tc > rem {
                                self.budget = 0;
                                return Err(());
                            }
                            cost += tc;
                            cur = tail;
                        }
                    }
                }
                self.budget -= cost;
                *unify_steps += cost;
                Ok(row.clone())
            }

            fn effect_row_is_closed(
                &mut self,
                row_vars: &[RowVarState],
                row: &EffectRow,
                unify_steps: &mut usize,
            ) -> Result<bool, ()> {
                let mut cur = row;
                loop {
                    self.tick(unify_steps)?;
                    match cur {
                        EffectRow::Empty => return Ok(true),
                        EffectRow::Extend { tail, .. } => cur = tail,
                        EffectRow::Var(rv) => match row_vars.get(rv.0) {
                            Some(RowVarState::LinkEffect(next)) => cur = next,
                            _ => return Ok(false),
                        },
                    }
                }
            }

            fn has_closed_eff(
                &mut self,
                ty_vars: &[TyVarState],
                row_vars: &[RowVarState],
                ty: &Ty,
                unify_steps: &mut usize,
                depth: usize,
            ) -> Result<bool, ()> {
                if depth > crate::compiler::unify::MAX_TY_WALK_DEPTH {
                    return Err(());
                }
                self.tick(unify_steps)?;
                match ty {
                    Ty::Var(start_id) => {
                        if let Some(entry) = self.has_closed_ty.get(start_id) {
                            return Ok(entry.unwrap_or(false));
                        }
                        self.has_closed_ty.insert(*start_id, None);
                        let res = match ty_vars.get(start_id.0) {
                            Some(TyVarState::Link(target)) => {
                                self.has_closed_eff(ty_vars, row_vars, target, unify_steps, depth + 1)?
                            }
                            Some(TyVarState::Unbound {
                                record: Some(rc), ..
                            }) => {
                                let mut found = false;
                                for v in rc.fields.values() {
                                    if self.has_closed_eff(
                                        ty_vars,
                                        row_vars,
                                        v,
                                        unify_steps,
                                        depth + 1,
                                    )? {
                                        found = true;
                                        break;
                                    }
                                }
                                if !found {
                                    if let Some(ref hom) = rc.homogeneous {
                                        found = self.has_closed_eff(
                                            ty_vars,
                                            row_vars,
                                            hom,
                                            unify_steps,
                                            depth + 1,
                                        )?;
                                    }
                                }
                                found
                            }
                            _ => false,
                        };
                        self.has_closed_ty.insert(*start_id, Some(res));
                        Ok(res)
                    }
                    Ty::Union(ms) | Ty::Intersection(ms) | Ty::Tuple(ms) | Ty::Named(_, ms) => {
                        for m in ms {
                            if self.has_closed_eff(ty_vars, row_vars, m, unify_steps, depth + 1)? {
                                return Ok(true);
                            }
                        }
                        Ok(false)
                    }
                    Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                        self.has_closed_eff(ty_vars, row_vars, inner, unify_steps, depth + 1)
                    }
                    Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => Ok(self
                        .has_closed_eff(ty_vars, row_vars, k, unify_steps, depth + 1)?
                        || self.has_closed_eff(ty_vars, row_vars, v, unify_steps, depth + 1)?),
                    Ty::Function { arg, ret, effect } => {
                        if self.effect_row_is_closed(row_vars, effect, unify_steps)? {
                            return Ok(true);
                        }
                        Ok(
                            self.has_closed_eff(ty_vars, row_vars, arg, unify_steps, depth + 1)?
                                || self.has_closed_eff(
                                    ty_vars,
                                    row_vars,
                                    ret,
                                    unify_steps,
                                    depth + 1,
                                )?,
                        )
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        let mut pending_rvs: Vec<RowVarId> = Vec::new();
                        let mut cur_row = row;
                        let res = loop {
                            self.tick(unify_steps)?;
                            match cur_row {
                                FieldRow::Empty => break false,
                                FieldRow::Extend { ty: fty, tail, .. } => {
                                    if self.has_closed_eff(
                                        ty_vars,
                                        row_vars,
                                        fty,
                                        unify_steps,
                                        depth + 1,
                                    )? {
                                        break true;
                                    }
                                    cur_row = tail;
                                }
                                FieldRow::Var(rv) => {
                                    if let Some(entry) = self.has_closed_row.get(rv) {
                                        break entry.unwrap_or(false);
                                    }
                                    self.has_closed_row.insert(*rv, None);
                                    pending_rvs.push(*rv);
                                    match row_vars.get(rv.0) {
                                        Some(RowVarState::LinkField(next)) => cur_row = next,
                                        Some(RowVarState::UnboundField {
                                            homogeneous: Some(hom),
                                            ..
                                        }) => {
                                            break self.has_closed_eff(
                                                ty_vars,
                                                row_vars,
                                                hom,
                                                unify_steps,
                                                depth + 1,
                                            )?;
                                        }
                                        _ => break false,
                                    }
                                }
                            }
                        };
                        for rv in pending_rvs {
                            self.has_closed_row.insert(rv, Some(res));
                        }
                        Ok(res)
                    }
                    _ => Ok(false),
                }
            }

            fn walk_field_row(
                &mut self,
                u: &mut Unifier,
                row: &FieldRow,
                depth: usize,
            ) -> Result<(bool, Option<FieldRow>), ()> {
                if depth > 64 {
                    return Err(());
                }
                self.tick(&mut u.limits.unify_steps)?;
                match row {
                    FieldRow::Empty => Ok((true, None)),
                    FieldRow::Var(rv) => {
                        if self.visiting_rows.contains(rv) {
                            return Ok((false, None));
                        }
                        if let Some(&is_closed) = self.unchanged_rows.get(rv) {
                            return Ok((is_closed, None));
                        }
                        let next_row = match u.arena.row_vars.get(rv.0) {
                            Some(RowVarState::LinkField(next)) => {
                                self.charge_clone_field_row(next, &mut u.limits.unify_steps)?
                            }
                            _ => {
                                self.unchanged_rows.insert(*rv, false);
                                return Ok((false, None));
                            }
                        };
                        self.visiting_rows.insert(*rv);
                        let res = self.walk_field_row(u, &next_row, depth + 1);
                        self.visiting_rows.remove(rv);
                        let (is_closed, new_next) = res?;
                        if !is_closed {
                            self.unchanged_rows.insert(*rv, false);
                            return Ok((false, None));
                        }
                        // Never memoize reopened rows: each distinct covariant
                        // occurrence must receive independent fresh effect row vars.
                        if let Some(opened_next) = new_next {
                            let fresh_rv = RowVarId(u.arena.row_vars.len());
                            u.arena.row_vars.push(RowVarState::LinkField(opened_next));
                            Ok((true, Some(FieldRow::Var(fresh_rv))))
                        } else {
                            self.unchanged_rows.insert(*rv, true);
                            Ok((true, None))
                        }
                    }
                    FieldRow::Extend { label, ty, tail } => {
                        let (is_closed, new_tail) = self.walk_field_row(u, tail, depth + 1)?;
                        if !is_closed {
                            return Ok((false, None));
                        }
                        let new_ty = self.walk_ty(u, ty, depth + 1)?;
                        if new_ty.is_none() && new_tail.is_none() {
                            return Ok((true, None));
                        }
                        let out_ty = match new_ty {
                            Some(t) => t,
                            None => self.charge_clone_ty(ty, &mut u.limits.unify_steps)?,
                        };
                        let out_tail = match new_tail {
                            Some(t) => t,
                            None => self.charge_clone_field_row(tail, &mut u.limits.unify_steps)?,
                        };
                        Ok((
                            true,
                            Some(FieldRow::Extend {
                                label: label.clone(),
                                ty: Box::new(out_ty),
                                tail: Box::new(out_tail),
                            }),
                        ))
                    }
                }
            }

            fn walk_ty(
                &mut self,
                u: &mut Unifier,
                ty: &Ty,
                depth: usize,
            ) -> Result<Option<Ty>, ()> {
                if depth > 64 {
                    return Err(());
                }
                self.tick(&mut u.limits.unify_steps)?;
                if !self.has_closed_eff(
                    &u.arena.ty_vars,
                    &u.arena.row_vars,
                    ty,
                    &mut u.limits.unify_steps,
                    0,
                )? {
                    return Ok(None);
                }
                match ty {
                    Ty::Var(id) => {
                        if self.visiting_vars.contains(id) || self.unchanged_vars.contains(id) {
                            return Ok(None);
                        }
                        match u.arena.ty_vars.get(id.0) {
                            Some(TyVarState::Link(Ty::Var(next))) => {
                                let next_ty = Ty::Var(*next);
                                self.visiting_vars.insert(*id);
                                let res = self.walk_ty(u, &next_ty, depth + 1);
                                self.visiting_vars.remove(id);
                                let opened = res?;
                                if opened.is_none() {
                                    self.unchanged_vars.insert(*id);
                                }
                                Ok(opened)
                            }
                            Some(TyVarState::Link(target)) => {
                                let target_cloned =
                                    self.charge_clone_ty(target, &mut u.limits.unify_steps)?;
                                self.visiting_vars.insert(*id);
                                let res = self.walk_ty(u, &target_cloned, depth + 1);
                                self.visiting_vars.remove(id);
                                // Never memoize reopened `Some(wrapped)` across
                                // distinct covariant slots so each slot gets its
                                // own independent fresh effect row variable.
                                if let Some(new_target) = res? {
                                    Ok(Some(u.box_mono_ty(new_target)))
                                } else {
                                    self.unchanged_vars.insert(*id);
                                    Ok(None)
                                }
                            }
                            _ => {
                                self.unchanged_vars.insert(*id);
                                Ok(None)
                            }
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        let (tags, tail) = u.flatten_effect_row(effect);
                        let opened_eff = if tail.is_none() {
                            let fresh = u.fresh_effect_row_var();
                            Some(EffectRow::from_tags(tags, Some(fresh)))
                        } else {
                            None
                        };
                        let opened_ret = self.walk_ty(u, ret, depth + 1)?;
                        if opened_eff.is_none() && opened_ret.is_none() {
                            return Ok(None);
                        }
                        let out_arg = self.charge_clone_ty(arg, &mut u.limits.unify_steps)?;
                        let out_ret = match opened_ret {
                            Some(r) => r,
                            None => self.charge_clone_ty(ret, &mut u.limits.unify_steps)?,
                        };
                        Ok(Some(Ty::Function {
                            arg: Box::new(out_arg),
                            ret: Box::new(out_ret),
                            effect: opened_eff.unwrap_or_else(|| effect.clone()),
                        }))
                    }
                    Ty::Tuple(xs) => {
                        let mut results: Vec<Option<Ty>> = Vec::with_capacity(xs.len());
                        let mut any_changed = false;
                        for x in xs {
                            let r = self.walk_ty(u, x, depth + 1)?;
                            any_changed |= r.is_some();
                            results.push(r);
                        }
                        if !any_changed {
                            return Ok(None);
                        }
                        let mut out = Vec::with_capacity(xs.len());
                        for (x, r) in xs.iter().zip(results) {
                            match r {
                                Some(nx) => out.push(nx),
                                None => out.push(self.charge_clone_ty(x, &mut u.limits.unify_steps)?),
                            }
                        }
                        Ok(Some(Ty::Tuple(out)))
                    }
                    Ty::List(e) => Ok(self.walk_ty(u, e, depth + 1)?.map(|ne| Ty::List(Box::new(ne)))),
                    Ty::Set(e) => Ok(self.walk_ty(u, e, depth + 1)?.map(|ne| Ty::Set(Box::new(ne)))),
                    Ty::Map(k, v) => {
                        let Some(nv) = self.walk_ty(u, v, depth + 1)? else {
                            return Ok(None);
                        };
                        let nk = self.charge_clone_ty(k, &mut u.limits.unify_steps)?;
                        Ok(Some(Ty::Map(Box::new(nk), Box::new(nv))))
                    }
                    Ty::Record(r) => {
                        let (is_closed, new_row) = self.walk_field_row(u, r, depth + 1)?;
                        Ok(if is_closed { new_row.map(Ty::Record) } else { None })
                    }
                    Ty::Named(name, args) => {
                        let variances = u.adt_param_variances(name)?;
                        if variances.len() != args.len() {
                            return Ok(None);
                        }
                        let mut results: Vec<Option<Ty>> = Vec::with_capacity(args.len());
                        let mut any_changed = false;
                        for (a, var) in args.iter().zip(variances) {
                            let r = match var {
                                Variance::Covariant => self.walk_ty(u, a, depth + 1)?,
                                _ => None,
                            };
                            any_changed |= r.is_some();
                            results.push(r);
                        }
                        if !any_changed {
                            return Ok(None);
                        }
                        let mut out = Vec::with_capacity(args.len());
                        for (a, r) in args.iter().zip(results) {
                            match r {
                                Some(na) => out.push(na),
                                None => out.push(self.charge_clone_ty(a, &mut u.limits.unify_steps)?),
                            }
                        }
                        Ok(Some(Ty::Named(name.clone(), out)))
                    }
                    _ => Ok(None),
                }
            }
        }

        let mut ctx = OpenEffectsCtx::new();
        match ctx.has_closed_eff(
            &self.arena.ty_vars,
            &self.arena.row_vars,
            &ty,
            &mut self.limits.unify_steps,
            0,
        ) {
            Ok(true) => {}
            Ok(false) | Err(()) => return ty,
        }
        match ctx.walk_ty(self, &ty, 0) {
            Ok(Some(opened)) => opened,
            Ok(None) | Err(()) => ty,
        }
    }

    /// Returns `(may_match, may_fail)` describing whether a runtime value of
    /// type `ty` can return `true` and/or `false` for runtime type predicate
    /// `pred`.
    pub(super) fn ty_pred_outcome(&self, ty: &Ty, pred: TypePred) -> (bool, bool) {
        let mut ctx = RepWalkCtx::new();
        self.ty_pred_outcome_inner(ty, pred, 0, &mut ctx)
    }

    pub(super) fn ty_contains_named_or_var(&self, ty: &Ty) -> bool {
        let opts = crate::compiler::unify::walk::TyDagWalkOpts::default_depth()
            .with_max_depth(Some(16))
            .with_record_constraints(false)
            .with_effect_rows(true)
            .with_homogeneous_rows(false);
        self.ty_dag_any(ty, opts, true, |ev| {
            matches!(
                ev,
                crate::compiler::unify::walk::TyDagEvent::UnboundTyVar(_, _)
                    | crate::compiler::unify::walk::TyDagEvent::Ty(
                        Ty::Named(_, _) | Ty::Skolem(_, _)
                    )
                    | crate::compiler::unify::walk::TyDagEvent::EffectRowTail(_, _)
                    | crate::compiler::unify::walk::TyDagEvent::FieldRowTail(_, _)
            )
        })
    }

    /// Charges `ctx.budget` once per AST node in `ty` before cloning a
    /// substituted `Ty` during read-only representation walks, failing closed
    /// (`false`) immediately if `ctx.budget` is exhausted.
    pub(in crate::compiler::unify) fn charge_ty_rep_nodes(ty: &Ty, ctx: &mut RepWalkCtx) -> bool {
        let cost = crate::common::ty_node_count_capped(ty, ctx.budget.saturating_add(1));
        crate::compiler::unify::cost::debit_budget(&mut ctx.budget, cost).is_ok()
    }

    /// Charges `ctx.budget` for string-weighted AST nodes in `pe` before
    /// cloning a substituted `PortableTypeExpr` during read-only
    /// representation walks, failing closed (`false`) if `ctx.budget` is
    /// exhausted.
    pub(super) fn charge_portable_rep_nodes(
        pe: &crate::compiler::interface::PortableTypeExpr,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        let cost = crate::compiler::unify::cost::portable_type_expr_cost_capped(
            pe,
            ctx.budget.saturating_add(1),
        );
        crate::compiler::unify::cost::debit_budget(&mut ctx.budget, cost).is_ok()
    }

    /// Converts a slice of `Ty` arguments into `Vec<PortableRepArg>` after
    /// charging every AST node against `ctx.budget`, returning `None` if the
    /// budget is exhausted.
    pub(super) fn rep_args_from_tys(args: &[Ty], ctx: &mut RepWalkCtx) -> Option<Vec<PortableRepArg>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            if !Self::charge_ty_rep_nodes(a, ctx) {
                return None;
            }
            out.push(PortableRepArg::Ty(a.clone()));
        }
        Some(out)
    }

    fn portable_to_ty_with_rep_args(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Option<Ty> {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return None;
        }
        match te {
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
            PortableTypeExpr::Wildcard => None,
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    if !Self::charge_ty_rep_nodes(t, ctx) {
                        return None;
                    }
                    Some(t.clone())
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_to_ty_with_rep_args(pe, &[], depth + 1, ctx)
                }
                None => None,
            },
            PortableTypeExpr::Tuple(elems) => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(self.portable_to_ty_with_rep_args(e, args, depth + 1, ctx)?);
                }
                Some(Ty::Tuple(ts))
            }
            PortableTypeExpr::List(inner) => Some(Ty::List(Box::new(
                self.portable_to_ty_with_rep_args(inner, args, depth + 1, ctx)?,
            ))),
            PortableTypeExpr::Record { fields, open } => {
                if *open {
                    // Keep open portable records as `PortableRepArg::Portable`
                    // instead of fabricating an out-of-arena sentinel `RowVarId`.
                    return None;
                }
                let mut map = BTreeMap::new();
                for (k, v) in fields {
                    let vt = self.portable_to_ty_with_rep_args(v, args, depth + 1, ctx)?;
                    map.insert(k.clone(), vt);
                }
                Some(Ty::Record(FieldRow::from_fields(map, None)))
            }
            PortableTypeExpr::Function { arg, ret, .. } => Some(Ty::Function {
                arg: Box::new(self.portable_to_ty_with_rep_args(arg, args, depth + 1, ctx)?),
                ret: Box::new(self.portable_to_ty_with_rep_args(ret, args, depth + 1, ctx)?),
                effect: EffectRow::Empty,
            }),
            PortableTypeExpr::Neg(inner) => {
                let res = Ty::neg(self.portable_to_ty_with_rep_args(
                    inner,
                    args,
                    depth + 1,
                    ctx,
                )?);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Union(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.portable_to_ty_with_rep_args(m, args, depth + 1, ctx)?);
                }
                let res = Ty::union(out);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.portable_to_ty_with_rep_args(m, args, depth + 1, ctx)?);
                }
                let res = Ty::intersection(out);
                if !Self::charge_ty_rep_nodes(&res, ctx) {
                    return None;
                }
                Some(res)
            }
            PortableTypeExpr::Named(name, nargs) => {
                if name == "Unit" && nargs.is_empty() {
                    return Some(Ty::Unit);
                }
                let mut resolved = Vec::with_capacity(nargs.len());
                for a in nargs {
                    resolved.push(self.portable_to_ty_with_rep_args(a, args, depth + 1, ctx)?);
                }
                if crate::common::builtin_type_arity(name).is_some() {
                    return crate::common::builtin_type_from_name(name, resolved);
                }
                let qname = self
                    .lookup_canonical_type_def(name)
                    .map(|d| d.qualified_name().to_string())
                    .unwrap_or_else(|| name.clone());
                Some(Ty::Named(qname, resolved))
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_to_ty_with_rep_args(ty, args, depth + 1, ctx)
            }
        }
    }

    fn ty_to_portable_readonly(
        &self,
        ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> crate::compiler::interface::PortableTypeExpr {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return PortableTypeExpr::Wildcard;
        }
        match self.prune_ty(ty) {
            Ty::Unit => PortableTypeExpr::Unit,
            Ty::Int => PortableTypeExpr::Int,
            Ty::Float => PortableTypeExpr::Float,
            Ty::Bool => PortableTypeExpr::Bool,
            Ty::String => PortableTypeExpr::String,
            Ty::Never => PortableTypeExpr::Never,
            Ty::Rat => PortableTypeExpr::Named("Rat".to_string(), Vec::new()),
            Ty::Keyword => PortableTypeExpr::Named("Keyword".to_string(), Vec::new()),
            Ty::Bytes => PortableTypeExpr::Named("Bytes".to_string(), Vec::new()),
            Ty::FloatArray => PortableTypeExpr::Named("F64Array".to_string(), Vec::new()),
            Ty::Regex => PortableTypeExpr::Named("Regex".to_string(), Vec::new()),
            Ty::Singleton(SingletonTy::Bool(b)) => PortableTypeExpr::LitBool(b),
            Ty::Singleton(SingletonTy::Int(n)) => PortableTypeExpr::LitInt(n),
            Ty::Singleton(SingletonTy::String(s)) => PortableTypeExpr::LitString(s.to_string()),
            Ty::Singleton(SingletonTy::Keyword(k)) => PortableTypeExpr::LitKeyword(k.to_string()),
            Ty::List(e) => PortableTypeExpr::List(Box::new(
                self.ty_to_portable_readonly(&e, depth + 1, ctx),
            )),
            Ty::Set(e) => PortableTypeExpr::Named(
                "Set".to_string(),
                vec![self.ty_to_portable_readonly(&e, depth + 1, ctx)],
            ),
            Ty::Map(k, v) => PortableTypeExpr::Named(
                "Map".to_string(),
                vec![
                    self.ty_to_portable_readonly(&k, depth + 1, ctx),
                    self.ty_to_portable_readonly(&v, depth + 1, ctx),
                ],
            ),
            Ty::Tuple(ts) => PortableTypeExpr::Tuple(
                ts.iter()
                    .map(|t| self.ty_to_portable_readonly(t, depth + 1, ctx))
                    .collect(),
            ),
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                PortableTypeExpr::Record {
                    fields: fields
                        .iter()
                        .map(|(k, v)| {
                            (k.clone(), self.ty_to_portable_readonly(v, depth + 1, ctx))
                        })
                        .collect(),
                    open: tail.is_some(),
                }
            }
            Ty::Function { arg, ret, .. } => PortableTypeExpr::Function {
                arg: Box::new(self.ty_to_portable_readonly(&arg, depth + 1, ctx)),
                ret: Box::new(self.ty_to_portable_readonly(&ret, depth + 1, ctx)),
                effects: None,
            },
            Ty::Named(n, args) => PortableTypeExpr::Named(
                n,
                args.iter()
                    .map(|a| self.ty_to_portable_readonly(a, depth + 1, ctx))
                    .collect(),
            ),
            Ty::Union(ms) => PortableTypeExpr::Union(
                ms.iter()
                    .map(|m| self.ty_to_portable_readonly(m, depth + 1, ctx))
                    .collect(),
            ),
            Ty::Intersection(ms) => PortableTypeExpr::Intersection(
                ms.iter()
                    .map(|m| self.ty_to_portable_readonly(m, depth + 1, ctx))
                    .collect(),
            ),
            Ty::Neg(inner) => PortableTypeExpr::Neg(Box::new(
                self.ty_to_portable_readonly(&inner, depth + 1, ctx),
            )),
            _ => PortableTypeExpr::Wildcard,
        }
    }

    pub(super) fn subst_portable_with_rep_args(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> crate::compiler::interface::PortableTypeExpr {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return PortableTypeExpr::Wildcard;
        }
        match te {
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => self.ty_to_portable_readonly(t, depth + 1, ctx),
                Some(PortableRepArg::Portable(pe)) => {
                    if !Self::charge_portable_rep_nodes(pe, ctx) {
                        return PortableTypeExpr::Wildcard;
                    }
                    pe.clone()
                }
                None => PortableTypeExpr::Wildcard,
            },
            PortableTypeExpr::Tuple(es) => PortableTypeExpr::Tuple(
                es.iter()
                    .map(|e| self.subst_portable_with_rep_args(e, args, depth + 1, ctx))
                    .collect(),
            ),
            PortableTypeExpr::List(e) => PortableTypeExpr::List(Box::new(
                self.subst_portable_with_rep_args(e, args, depth + 1, ctx),
            )),
            PortableTypeExpr::Record { fields, open } => PortableTypeExpr::Record {
                fields: fields
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            self.subst_portable_with_rep_args(v, args, depth + 1, ctx),
                        )
                    })
                    .collect(),
                open: *open,
            },
            PortableTypeExpr::Function { arg, ret, effects } => PortableTypeExpr::Function {
                arg: Box::new(self.subst_portable_with_rep_args(arg, args, depth + 1, ctx)),
                ret: Box::new(self.subst_portable_with_rep_args(ret, args, depth + 1, ctx)),
                effects: effects.clone(),
            },
            PortableTypeExpr::Named(name, nargs) => PortableTypeExpr::Named(
                name.clone(),
                nargs
                    .iter()
                    .map(|a| self.subst_portable_with_rep_args(a, args, depth + 1, ctx))
                    .collect(),
            ),
            PortableTypeExpr::Neg(inner) => PortableTypeExpr::Neg(Box::new(
                self.subst_portable_with_rep_args(inner, args, depth + 1, ctx),
            )),
            PortableTypeExpr::Union(ms) => PortableTypeExpr::Union(
                ms.iter()
                    .map(|m| self.subst_portable_with_rep_args(m, args, depth + 1, ctx))
                    .collect(),
            ),
            PortableTypeExpr::Intersection(ms) => PortableTypeExpr::Intersection(
                ms.iter()
                    .map(|m| self.subst_portable_with_rep_args(m, args, depth + 1, ctx))
                    .collect(),
            ),
            PortableTypeExpr::Constrained { ty, .. } => {
                self.subst_portable_with_rep_args(ty, args, depth + 1, ctx)
            }
            other => other.clone(),
        }
    }

    pub(super) fn resolve_portable_rep_arg(
        &self,
        a: &crate::compiler::interface::PortableTypeExpr,
        outer_args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> PortableRepArg {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return PortableRepArg::Portable(PortableTypeExpr::Wildcard);
        }
        if let PortableTypeExpr::Var(idx) = a {
            return match outer_args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    if Self::charge_ty_rep_nodes(t, ctx) {
                        PortableRepArg::Ty(t.clone())
                    } else {
                        PortableRepArg::Portable(PortableTypeExpr::Wildcard)
                    }
                }
                Some(PortableRepArg::Portable(pe)) => {
                    if Self::charge_portable_rep_nodes(pe, ctx) {
                        PortableRepArg::Portable(pe.clone())
                    } else {
                        PortableRepArg::Portable(PortableTypeExpr::Wildcard)
                    }
                }
                None => PortableRepArg::Portable(PortableTypeExpr::Wildcard),
            };
        }
        if let Some(ty) = self.portable_to_ty_with_rep_args(a, outer_args, depth + 1, ctx) {
            PortableRepArg::Ty(ty)
        } else {
            PortableRepArg::Portable(self.subst_portable_with_rep_args(
                a,
                outer_args,
                depth + 1,
                ctx,
            ))
        }
    }

    pub(super) fn resolve_portable_rep_args(
        &self,
        nargs: &[crate::compiler::interface::PortableTypeExpr],
        outer_args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Vec<PortableRepArg> {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return vec![PortableRepArg::Portable(PortableTypeExpr::Wildcard); nargs.len()];
        }
        nargs
            .iter()
            .map(|a| self.resolve_portable_rep_arg(a, outer_args, depth + 1, ctx))
            .collect()
    }

    pub(super) fn ty_pred_outcome_inner(
        &self,
        ty: &Ty,
        pred: TypePred,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return (true, true);
        }
        let exact = |matches: bool| (matches, !matches);
        match self.prune_ty_ref(ty) {
            Ty::Never => (false, false),
            Ty::Unit => exact(pred == TypePred::Unit),
            Ty::Int | Ty::Singleton(SingletonTy::Int(_)) => exact(pred == TypePred::Int),
            Ty::Float => exact(pred == TypePred::Float),
            Ty::Rat => exact(pred == TypePred::Rat),
            Ty::Bool | Ty::Singleton(SingletonTy::Bool(_)) => exact(pred == TypePred::Bool),
            Ty::String | Ty::Singleton(SingletonTy::String(_)) => exact(pred == TypePred::String),
            Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)) => {
                exact(pred == TypePred::Keyword)
            }
            Ty::List(_) => exact(pred == TypePred::List),
            Ty::Record(_) => exact(pred == TypePred::Record),
            Ty::Map(_, _) => exact(pred == TypePred::Map),
            Ty::Set(_) => exact(pred == TypePred::Set),
            Ty::Bytes => exact(pred == TypePred::Bytes),
            Ty::FloatArray => exact(pred == TypePred::FloatArray),
            Ty::Regex => exact(pred == TypePred::Regex),
            Ty::Function { .. } => {
                if matches!(pred, TypePred::Set | TypePred::Keyword | TypePred::Regex) {
                    (true, true)
                } else {
                    (false, true)
                }
            }
            Ty::Tuple(_) | Ty::Variant(_) | Ty::EffectHandle { .. } => (false, true),
            Ty::Named(n, _) => match self.lookup_canonical_type_def(n) {
                Some(TypeDef::Record(_)) => exact(pred == TypePred::Record),
                Some(TypeDef::Adt(_)) => (false, true),
                Some(TypeDef::Alias { .. } | TypeDef::Contract { .. }) => (true, true),
                None => {
                    let base_name = crate::common::nominal_display_name(n);
                    if matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                    ) {
                        (false, true)
                    } else {
                        (true, true)
                    }
                }
            },
            Ty::Union(members) => {
                let mut may_match = false;
                let mut may_fail = false;
                for m in members {
                    let (mm, mf) = self.ty_pred_outcome_inner(m, pred, depth + 1, ctx);
                    may_match |= mm;
                    may_fail |= mf;
                }
                (may_match, may_fail)
            }
            Ty::Intersection(members) => {
                let mut may_match = true;
                let mut may_fail = true;
                let mut saw_positive = false;
                let mut neg_cap = super::narrow::NEG_CONTAINER_STEP_LIMIT;
                for m in members {
                    match self.peel_double_neg(m) {
                        Ty::Neg(inner) => {
                            if let Some(prim) = pred.primitive_ty() {
                                if self.prune_ty_ref(inner) == &prim {
                                    may_match = false;
                                }
                            } else if matches!(
                                pred,
                                TypePred::List | TypePred::Set | TypePred::Map | TypePred::Record
                            ) {
                                let initial = neg_cap.min(ctx.budget);
                                let mut neg_steps = initial;
                                let rel = self.classify_negated_member_for_container(
                                    inner,
                                    pred,
                                    0,
                                    &mut neg_steps,
                                );
                                let spent = initial.saturating_sub(neg_steps);
                                neg_cap = neg_cap.saturating_sub(spent);
                                ctx.budget = ctx.budget.saturating_sub(spent);
                                if rel == super::narrow::NegContainerRelation::Full {
                                    may_match = false;
                                }
                            }
                        }
                        pos => {
                            saw_positive = true;
                            let (mm, mf) = self.ty_pred_outcome_inner(pos, pred, depth + 1, ctx);
                            may_match &= mm;
                            may_fail &= mf;
                        }
                    }
                }
                if !saw_positive {
                    (may_match, true)
                } else {
                    (may_match, may_fail)
                }
            }
            Ty::Neg(inner) => {
                if let Ty::Neg(pos) = self.prune_ty_ref(inner) {
                    return self.ty_pred_outcome_inner(pos, pred, depth + 1, ctx);
                }
                if let Some(prim) = pred.primitive_ty() {
                    if self.prune_ty_ref(inner) == &prim {
                        return (false, true);
                    }
                } else if matches!(
                    pred,
                    TypePred::List | TypePred::Set | TypePred::Map | TypePred::Record
                ) {
                    let initial = super::narrow::NEG_CONTAINER_STEP_LIMIT.min(ctx.budget);
                    let mut neg_steps = initial;
                    let rel =
                        self.classify_negated_member_for_container(inner, pred, 0, &mut neg_steps);
                    ctx.budget = ctx.budget.saturating_sub(initial.saturating_sub(neg_steps));
                    if rel == super::narrow::NegContainerRelation::Full {
                        return (false, true);
                    }
                }
                (true, true)
            }
            Ty::Var(id) => {
                if self.record_constraint_of(*id).is_some() {
                    return exact(pred == TypePred::Record);
                }
                match self.arena.ty_vars.get(id.0) {
                    Some(crate::compiler::unify::TyVarState::Unbound { kind, .. }) => match kind {
                        crate::common::VarKind::Numeric => (
                            matches!(pred, TypePred::Int | TypePred::Float | TypePred::Rat),
                            true,
                        ),
                        crate::common::VarKind::Fractional => (
                            matches!(pred, TypePred::Float | TypePred::Rat),
                            true,
                        ),
                        crate::common::VarKind::Seq => (
                            matches!(pred, TypePred::List | TypePred::Bytes),
                            true,
                        ),
                        crate::common::VarKind::Any | crate::common::VarKind::DeepMergeClosed => {
                            (true, true)
                        }
                    },
                    _ => (true, true),
                }
            }
            Ty::Skolem(_, _) | _ => (true, true),
        }
    }

    pub(super) fn portable_ty_pred_outcome_rep(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        pred: TypePred,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return (true, true);
        }
        let exact = |matches: bool| (matches, !matches);
        match te {
            PortableTypeExpr::Never => (false, false),
            PortableTypeExpr::Unit => exact(pred == TypePred::Unit),
            PortableTypeExpr::Int | PortableTypeExpr::LitInt(_) => exact(pred == TypePred::Int),
            PortableTypeExpr::Float => exact(pred == TypePred::Float),
            PortableTypeExpr::Bool | PortableTypeExpr::LitBool(_) => exact(pred == TypePred::Bool),
            PortableTypeExpr::String | PortableTypeExpr::LitString(_) => {
                exact(pred == TypePred::String)
            }
            PortableTypeExpr::LitKeyword(_) => exact(pred == TypePred::Keyword),
            PortableTypeExpr::List(_) => exact(pred == TypePred::List),
            PortableTypeExpr::Record { .. } => exact(pred == TypePred::Record),
            PortableTypeExpr::Function { .. } => {
                if matches!(pred, TypePred::Set | TypePred::Keyword | TypePred::Regex) {
                    (true, true)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::Tuple(_) => (false, true),
            PortableTypeExpr::Wildcard => (true, true),
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(arg_ty)) => {
                    self.ty_pred_outcome_inner(arg_ty, pred, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_pred_outcome_rep(pe, &[], pred, depth + 1, ctx)
                }
                None => (true, true),
            },
            PortableTypeExpr::Named(name, nargs) => match name.as_str() {
                "Unit" => exact(pred == TypePred::Unit),
                "Int" => exact(pred == TypePred::Int),
                "Float" => exact(pred == TypePred::Float),
                "Rat" => exact(pred == TypePred::Rat),
                "Bool" => exact(pred == TypePred::Bool),
                "String" => exact(pred == TypePred::String),
                "Keyword" => exact(pred == TypePred::Keyword),
                "Bytes" => exact(pred == TypePred::Bytes),
                "F64Array" => exact(pred == TypePred::FloatArray),
                "Regex" => exact(pred == TypePred::Regex),
                "Set" => exact(pred == TypePred::Set),
                "Map" => exact(pred == TypePred::Map),
                "Never" => (false, false),
                "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read" => (false, true),
                _ => match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Record(_)) => exact(pred == TypePred::Record),
                    Some(TypeDef::Adt(_)) => (false, true),
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return (true, true);
                        }
                        let resolved_args =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_ty_pred_outcome_rep(
                            target,
                            &resolved_args,
                            pred,
                            depth + 1,
                            ctx,
                        );
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    None => (true, true),
                },
            },
            PortableTypeExpr::Union(ms) => {
                let mut may_match = false;
                let mut may_fail = false;
                for m in ms {
                    let (mm, mf) =
                        self.portable_ty_pred_outcome_rep(m, args, pred, depth + 1, ctx);
                    may_match |= mm;
                    may_fail |= mf;
                }
                (may_match, may_fail)
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut may_match = true;
                let mut may_fail = true;
                let mut saw_positive = false;
                for m in ms {
                    if let PortableTypeExpr::Neg(_) = m {
                        continue;
                    }
                    saw_positive = true;
                    let (mm, mf) =
                        self.portable_ty_pred_outcome_rep(m, args, pred, depth + 1, ctx);
                    may_match &= mm;
                    may_fail &= mf;
                }
                if !saw_positive {
                    (true, true)
                } else {
                    (may_match, may_fail)
                }
            }
            PortableTypeExpr::Neg(_) => (true, true),
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_pred_outcome_rep(ty, args, pred, depth + 1, ctx)
            }
        }
    }

    /// Returns `(may_match, may_fail)` describing whether a runtime value of
    /// type `ty` can equal the exact singleton/unit literal `lit` and/or
    /// differ from it, metering traversal and string comparisons in `ctx`.
    pub(super) fn ty_exact_lit_outcome_inner(
        &self,
        ty: &Ty,
        lit: ExactLitRef<'_>,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return (true, true);
        }
        match self.prune_ty_ref(ty) {
            Ty::Never => (false, false),
            Ty::Unit => {
                if matches!(lit, ExactLitRef::Unit) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            Ty::Bool => (matches!(lit, ExactLitRef::Bool(_)), true),
            Ty::Int => (matches!(lit, ExactLitRef::Int(_)), true),
            Ty::String => (matches!(lit, ExactLitRef::String(_)), true),
            Ty::Keyword => (matches!(lit, ExactLitRef::Keyword(_)), true),
            Ty::Singleton(s) => {
                let eq = match (s, lit) {
                    (SingletonTy::Bool(a), ExactLitRef::Bool(b)) => *a == b,
                    (SingletonTy::Int(a), ExactLitRef::Int(b)) => *a == b,
                    (SingletonTy::String(a), ExactLitRef::String(b)) => ctx.str_eq(a.as_ref(), b),
                    (SingletonTy::Keyword(a), ExactLitRef::Keyword(b)) => ctx.str_eq(a.as_ref(), b),
                    _ => false,
                };
                if eq {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            Ty::Function { .. } => (matches!(lit, ExactLitRef::Keyword(_)), true),
            Ty::Float
            | Ty::Rat
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::List(_)
            | Ty::Map(_, _)
            | Ty::Set(_)
            | Ty::Tuple(_)
            | Ty::Record(_)
            | Ty::Variant(_)
            | Ty::EffectHandle { .. } => (false, true),
            Ty::Named(n, _) => match self.lookup_canonical_type_def(n) {
                Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => (false, true),
                Some(TypeDef::Alias { .. } | TypeDef::Contract { .. }) | None => {
                    let base_name = crate::common::nominal_display_name(n);
                    if matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read"
                    ) {
                        (false, true)
                    } else {
                        (true, true)
                    }
                }
            },
            Ty::Union(members) => {
                let mut may_match = false;
                let mut may_fail = false;
                for m in members {
                    let (mm, mf) = self.ty_exact_lit_outcome_inner(m, lit, depth + 1, ctx);
                    may_match |= mm;
                    may_fail |= mf;
                }
                (may_match, may_fail)
            }
            Ty::Intersection(members) => {
                let mut may_match = true;
                let mut may_fail = true;
                let mut saw_positive = false;
                for m in members {
                    match self.prune_ty_ref(m) {
                        Ty::Neg(inner) => {
                            let pi = self.prune_ty_ref(inner);
                            if ty_covers_exact_lit(pi, lit, ctx) {
                                may_match = false;
                            }
                        }
                        pos => {
                            saw_positive = true;
                            let (mm, mf) =
                                self.ty_exact_lit_outcome_inner(pos, lit, depth + 1, ctx);
                            may_match &= mm;
                            may_fail &= mf;
                        }
                    }
                }
                if !saw_positive {
                    (may_match, true)
                } else {
                    (may_match, may_fail)
                }
            }
            Ty::Neg(inner) => {
                let pi = self.prune_ty_ref(inner);
                if ty_covers_exact_lit(pi, lit, ctx) {
                    (false, true)
                } else {
                    (true, true)
                }
            }
            Ty::Var(id) => {
                if self.record_constraint_of(*id).is_some() {
                    return (false, true);
                }
                match self.arena.ty_vars.get(id.0) {
                    Some(crate::compiler::unify::TyVarState::Unbound { kind, .. }) => match kind {
                        crate::common::VarKind::Numeric => {
                            (matches!(lit, ExactLitRef::Int(_)), true)
                        }
                        crate::common::VarKind::Fractional | crate::common::VarKind::Seq => {
                            (false, true)
                        }
                        crate::common::VarKind::Any | crate::common::VarKind::DeepMergeClosed => {
                            (true, true)
                        }
                    },
                    _ => (true, true),
                }
            }
            Ty::Skolem(_, _) | _ => (true, true),
        }
    }

    pub(super) fn portable_ty_exact_lit_outcome(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        lit: ExactLitRef<'_>,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return (true, true);
        }
        match te {
            PortableTypeExpr::Never => (false, false),
            PortableTypeExpr::Unit => {
                if matches!(lit, ExactLitRef::Unit) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::Bool => (matches!(lit, ExactLitRef::Bool(_)), true),
            PortableTypeExpr::Int => (matches!(lit, ExactLitRef::Int(_)), true),
            PortableTypeExpr::String => (matches!(lit, ExactLitRef::String(_)), true),
            PortableTypeExpr::LitBool(b) => {
                if matches!(lit, ExactLitRef::Bool(lb) if *b == lb) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitInt(n) => {
                if matches!(lit, ExactLitRef::Int(ln) if *n == ln) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitString(s) => {
                if matches!(lit, ExactLitRef::String(ls) if ctx.str_eq(s.as_str(), ls)) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitKeyword(k) => {
                if matches!(lit, ExactLitRef::Keyword(lk) if ctx.str_eq(k.as_str(), lk)) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::Function { .. } => (matches!(lit, ExactLitRef::Keyword(_)), true),
            PortableTypeExpr::Float
            | PortableTypeExpr::List(_)
            | PortableTypeExpr::Record { .. }
            | PortableTypeExpr::Tuple(_) => (false, true),
            PortableTypeExpr::Wildcard => (true, true),
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(arg_ty)) => {
                    self.ty_exact_lit_outcome_inner(arg_ty, lit, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_exact_lit_outcome(pe, &[], lit, depth + 1, ctx)
                }
                None => (true, true),
            },
            PortableTypeExpr::Named(name, nargs) => match name.as_str() {
                "Unit" => {
                    if matches!(lit, ExactLitRef::Unit) {
                        (true, false)
                    } else {
                        (false, true)
                    }
                }
                "Int" => (matches!(lit, ExactLitRef::Int(_)), true),
                "Bool" => (matches!(lit, ExactLitRef::Bool(_)), true),
                "String" => (matches!(lit, ExactLitRef::String(_)), true),
                "Keyword" => (matches!(lit, ExactLitRef::Keyword(_)), true),
                "Never" => (false, false),
                "Float"
                | "Rat"
                | "Bytes"
                | "F64Array"
                | "Regex"
                | "Set"
                | "Map"
                | "UserData"
                | "Option"
                | "Result"
                | "Ordering"
                | "Json"
                | "II"
                | "Tcp-Read" => (false, true),
                _ => match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => (false, true),
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return (true, true);
                        }
                        let resolved_args =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_ty_exact_lit_outcome(
                            target,
                            &resolved_args,
                            lit,
                            depth + 1,
                            ctx,
                        );
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    None => (true, true),
                },
            },
            PortableTypeExpr::Union(ms) => {
                let mut may_match = false;
                let mut may_fail = false;
                for m in ms {
                    let (mm, mf) =
                        self.portable_ty_exact_lit_outcome(m, args, lit, depth + 1, ctx);
                    may_match |= mm;
                    may_fail |= mf;
                }
                (may_match, may_fail)
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut may_match = true;
                let mut may_fail = true;
                let mut saw_positive = false;
                for m in ms {
                    if let PortableTypeExpr::Neg(inner) = m {
                        if portable_covers_exact_lit(inner, lit, ctx) {
                            may_match = false;
                        }
                        continue;
                    }
                    saw_positive = true;
                    let (mm, mf) =
                        self.portable_ty_exact_lit_outcome(m, args, lit, depth + 1, ctx);
                    may_match &= mm;
                    may_fail &= mf;
                }
                if !saw_positive {
                    (may_match, true)
                } else {
                    (may_match, may_fail)
                }
            }
            PortableTypeExpr::Neg(inner) => {
                if portable_covers_exact_lit(inner, lit, ctx) {
                    (false, true)
                } else {
                    (true, true)
                }
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_exact_lit_outcome(ty, args, lit, depth + 1, ctx)
            }
        }
    }

    /// Returns `(may_overlap, consumed_steps)` describing whether runtime values
    /// of types `a` and `b` may overlap, inspecting underlying `TypeDef::Alias`,
    /// `TypeDef::Contract`, and `TypeDef::Record` representations (including
    /// sealed `opaque` defs) under a strict shared step budget and active-alias
    /// cycle guard, failing closed (`true`) on ambiguity, cycle, or budget
    /// exhaustion.
    pub(in crate::compiler::unify) fn types_may_overlap_metered(
        &self,
        a: &Ty,
        b: &Ty,
    ) -> (bool, usize) {
        let mut ctx = RepWalkCtx::new();
        let hit = self.rep_view_may_overlap(RepView::Ty(a), RepView::Ty(b), 0, &mut ctx);
        (hit, ctx.consumed_steps(REP_WALK_BUDGET))
    }

    /// Budgeted, iterative structural equality on `Ty` trees for conservative
    /// `rep_view_definitely_subset_of` checks. Decrements `ctx.budget` per node
    /// and routes all string, keyword, label, nominal, and effect-tag
    /// comparisons through `ctx.str_eq`, returning `false` (conservative) on
    /// budget exhaustion.
    fn ty_eq_budgeted(&self, a: &Ty, b: &Ty, ctx: &mut RepWalkCtx) -> bool {
        let mut stack: Vec<(&Ty, &Ty)> = vec![(a, b)];
        while let Some((lhs, rhs)) = stack.pop() {
            if !ctx.tick() {
                return false;
            }
            if core::ptr::eq(lhs, rhs) {
                continue;
            }
            match (lhs, rhs) {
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
                | (Ty::Never, Ty::Never) => {}
                (Ty::Singleton(s1), Ty::Singleton(s2)) => {
                    if !singleton_eq(s1, s2, ctx) {
                        return false;
                    }
                }
                (Ty::Var(v1), Ty::Var(v2)) => {
                    if v1 != v2 {
                        return false;
                    }
                }
                (Ty::Skolem(id1, n1), Ty::Skolem(id2, n2)) => {
                    if id1 != id2 || !ctx.str_eq(n1.as_str(), n2.as_str()) {
                        return false;
                    }
                }
                (Ty::Neg(x), Ty::Neg(y))
                | (Ty::List(x), Ty::List(y))
                | (Ty::Set(x), Ty::Set(y)) => {
                    if stack.len() >= ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    stack.push((x.as_ref(), y.as_ref()));
                }
                (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                    if stack.len().saturating_add(2) > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    stack.push((v1.as_ref(), v2.as_ref()));
                    stack.push((k1.as_ref(), k2.as_ref()));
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
                    if t1.id != t2.id || !ctx.str_eq(t1.name.as_str(), t2.name.as_str()) {
                        return false;
                    }
                    if stack.len().saturating_add(2) > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    stack.push((r1.as_ref(), r2.as_ref()));
                    stack.push((a1.as_ref(), a2.as_ref()));
                }
                (Ty::Tuple(xs), Ty::Tuple(ys))
                | (Ty::Union(xs), Ty::Union(ys))
                | (Ty::Intersection(xs), Ty::Intersection(ys)) => {
                    if xs.len() != ys.len() {
                        return false;
                    }
                    if stack.len().saturating_add(xs.len()) > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    for (x, y) in xs.iter().zip(ys.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (Ty::Named(n1, a1), Ty::Named(n2, a2)) => {
                    if a1.len() != a2.len() {
                        return false;
                    }
                    let names_eq = if n1.len() == n2.len() {
                        ctx.str_eq(n1.as_str(), n2.as_str())
                    } else {
                        ctx.str_steps = ctx.str_steps.saturating_add(
                            super::super::cost::str_cost(n1)
                                .saturating_add(super::super::cost::str_cost(n2)),
                        );
                        self.named_types_match(n1, n2)
                    };
                    if !names_eq {
                        return false;
                    }
                    if stack.len().saturating_add(a1.len()) > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    for (x, y) in a1.iter().zip(a2.iter()).rev() {
                        stack.push((x, y));
                    }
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
                    let mut er1 = e1;
                    let mut er2 = e2;
                    loop {
                        match (er1, er2) {
                            (EffectRow::Empty, EffectRow::Empty) => break,
                            (EffectRow::Var(v1), EffectRow::Var(v2)) => {
                                if v1 != v2 {
                                    return false;
                                }
                                break;
                            }
                            (
                                EffectRow::Extend {
                                    tag: t1,
                                    tail: tail1,
                                },
                                EffectRow::Extend {
                                    tag: t2,
                                    tail: tail2,
                                },
                            ) => {
                                if !ctx.tick() {
                                    return false;
                                }
                                if t1.id != t2.id
                                    || !ctx.str_eq(t1.name.as_str(), t2.name.as_str())
                                {
                                    return false;
                                }
                                er1 = tail1;
                                er2 = tail2;
                            }
                            _ => return false,
                        }
                    }
                    if stack.len().saturating_add(2) > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    stack.push((r1.as_ref(), r2.as_ref()));
                    stack.push((a1.as_ref(), a2.as_ref()));
                }
                (Ty::Record(r1), Ty::Record(r2)) | (Ty::Variant(r1), Ty::Variant(r2)) => {
                    let mut fr1 = r1;
                    let mut fr2 = r2;
                    loop {
                        match (fr1, fr2) {
                            (FieldRow::Empty, FieldRow::Empty) => break,
                            (FieldRow::Var(v1), FieldRow::Var(v2)) => {
                                if v1 != v2 {
                                    return false;
                                }
                                break;
                            }
                            (
                                FieldRow::Extend {
                                    label: l1,
                                    ty: t1,
                                    tail: tail1,
                                },
                                FieldRow::Extend {
                                    label: l2,
                                    ty: t2,
                                    tail: tail2,
                                },
                            ) => {
                                if !ctx.tick() {
                                    return false;
                                }
                                if !ctx.str_eq(l1.as_str(), l2.as_str()) {
                                    return false;
                                }
                                if stack.len() >= ctx.budget {
                                    ctx.budget = 0;
                                    return false;
                                }
                                stack.push((t1.as_ref(), t2.as_ref()));
                                fr1 = tail1;
                                fr2 = tail2;
                            }
                            _ => return false,
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Conservative subset test used strictly to prove `sub ∩ (not sup) = ∅`
    /// without piercing sealed `opaque` types.
    fn rep_view_definitely_subset_of(
        &self,
        sub: RepView<'_>,
        sup: RepView<'_>,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return false;
        }
        // Unwrap links / Constrained / Var bindings.
        if let RepView::Ty(t) = sub {
            if matches!(t, Ty::Var(_)) {
                let pruned = self.prune_ty_ref(t);
                if !core::ptr::eq(pruned, t) {
                    return self.rep_view_definitely_subset_of(
                        RepView::Ty(pruned),
                        sup,
                        depth + 1,
                        ctx,
                    );
                }
            }
        }
        if let RepView::Ty(t) = sup {
            if matches!(t, Ty::Var(_)) {
                let pruned = self.prune_ty_ref(t);
                if !core::ptr::eq(pruned, t) {
                    return self.rep_view_definitely_subset_of(
                        sub,
                        RepView::Ty(pruned),
                        depth + 1,
                        ctx,
                    );
                }
            }
        }
        if let RepView::Portable(PortableTypeExpr::Constrained { ty, .. }, args) = sub {
            return self.rep_view_definitely_subset_of(
                RepView::Portable(ty, args),
                sup,
                depth + 1,
                ctx,
            );
        }
        if let RepView::Portable(PortableTypeExpr::Var(idx), args) = sub {
            return match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.rep_view_definitely_subset_of(RepView::Ty(t), sup, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => self.rep_view_definitely_subset_of(
                    RepView::Portable(pe, &[]),
                    sup,
                    depth + 1,
                    ctx,
                ),
                None => false,
            };
        }
        if let RepView::Portable(PortableTypeExpr::Var(idx), args) = sup {
            return match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.rep_view_definitely_subset_of(sub, RepView::Ty(t), depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => self.rep_view_definitely_subset_of(
                    sub,
                    RepView::Portable(pe, &[]),
                    depth + 1,
                    ctx,
                ),
                None => false,
            };
        }

        // Union on RHS: `sub ⊆ sup1 | sup2` if `sub ⊆ sup_i`.
        match sup {
            RepView::Ty(Ty::Union(ms))
                if ms.iter().any(|m| {
                    self.rep_view_definitely_subset_of(sub, RepView::Ty(m), depth + 1, ctx)
                }) =>
            {
                return true;
            }
            RepView::Portable(PortableTypeExpr::Union(ms), sargs)
                if ms.iter().any(|m| {
                    self.rep_view_definitely_subset_of(
                        sub,
                        RepView::Portable(m, sargs),
                        depth + 1,
                        ctx,
                    )
                }) =>
            {
                return true;
            }
            _ => {}
        }

        // Union on LHS: `sub1 | sub2 ⊆ sup` iff every member is `⊆ sup`.
        match sub {
            RepView::Ty(Ty::Union(ms)) => {
                return ms
                    .iter()
                    .all(|m| self.rep_view_definitely_subset_of(RepView::Ty(m), sup, depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Union(ms), sargs) => {
                return ms.iter().all(|m| {
                    self.rep_view_definitely_subset_of(
                        RepView::Portable(m, sargs),
                        sup,
                        depth + 1,
                        ctx,
                    )
                });
            }
            RepView::Ty(Ty::Intersection(ms)) => {
                return ms
                    .iter()
                    .any(|m| self.rep_view_definitely_subset_of(RepView::Ty(m), sup, depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Intersection(ms), sargs) => {
                return ms.iter().any(|m| {
                    self.rep_view_definitely_subset_of(
                        RepView::Portable(m, sargs),
                        sup,
                        depth + 1,
                        ctx,
                    )
                });
            }
            _ => {}
        }

        match (sub, sup) {
            (RepView::Ty(a), RepView::Ty(b)) => {
                matches!(a, Ty::Never)
                    || is_singleton_strict_subtype(a, b)
                    || self.ty_eq_budgeted(a, b, ctx)
            }
            (RepView::Ty(Ty::Never), _) | (RepView::Portable(PortableTypeExpr::Never, _), _) => {
                true
            }
            (RepView::Portable(pe, _), RepView::Ty(t)) => match (pe, t) {
                (PortableTypeExpr::Unit, Ty::Unit)
                | (PortableTypeExpr::Int, Ty::Int)
                | (PortableTypeExpr::Float, Ty::Float)
                | (PortableTypeExpr::Bool, Ty::Bool)
                | (PortableTypeExpr::String, Ty::String)
                | (PortableTypeExpr::LitBool(_), Ty::Bool)
                | (PortableTypeExpr::LitInt(_), Ty::Int)
                | (PortableTypeExpr::LitString(_), Ty::String)
                | (PortableTypeExpr::LitKeyword(_), Ty::Keyword) => true,
                (PortableTypeExpr::LitBool(b1), Ty::Singleton(SingletonTy::Bool(b2))) => b1 == b2,
                (PortableTypeExpr::LitInt(n1), Ty::Singleton(SingletonTy::Int(n2))) => n1 == n2,
                (PortableTypeExpr::LitString(s1), Ty::Singleton(SingletonTy::String(s2))) => {
                    ctx.str_eq(s1.as_str(), s2.as_ref())
                }
                (PortableTypeExpr::LitKeyword(k1), Ty::Singleton(SingletonTy::Keyword(k2))) => {
                    ctx.str_eq(k1.as_str(), k2.as_ref())
                }
                _ => false,
            },
            (RepView::Ty(t), RepView::Portable(pe, _)) => match (t, pe) {
                (Ty::Unit, PortableTypeExpr::Unit)
                | (Ty::Int, PortableTypeExpr::Int)
                | (Ty::Float, PortableTypeExpr::Float)
                | (Ty::Bool, PortableTypeExpr::Bool)
                | (Ty::String, PortableTypeExpr::String) => true,
                (Ty::Singleton(SingletonTy::Bool(b1)), PortableTypeExpr::LitBool(b2)) => b1 == b2,
                (Ty::Singleton(SingletonTy::Int(n1)), PortableTypeExpr::LitInt(n2)) => n1 == n2,
                (Ty::Singleton(SingletonTy::String(s1)), PortableTypeExpr::LitString(s2)) => {
                    ctx.str_eq(s1.as_ref(), s2.as_str())
                }
                (Ty::Singleton(SingletonTy::Keyword(k1)), PortableTypeExpr::LitKeyword(k2)) => {
                    ctx.str_eq(k1.as_ref(), k2.as_str())
                }
                (Ty::Singleton(SingletonTy::Bool(_)), PortableTypeExpr::Bool)
                | (Ty::Singleton(SingletonTy::Int(_)), PortableTypeExpr::Int)
                | (Ty::Singleton(SingletonTy::String(_)), PortableTypeExpr::String) => true,
                _ => false,
            },
            (RepView::Portable(p1, _), RepView::Portable(p2, _)) => match (p1, p2) {
                (PortableTypeExpr::Unit, PortableTypeExpr::Unit)
                | (PortableTypeExpr::Int, PortableTypeExpr::Int)
                | (PortableTypeExpr::Float, PortableTypeExpr::Float)
                | (PortableTypeExpr::Bool, PortableTypeExpr::Bool)
                | (PortableTypeExpr::String, PortableTypeExpr::String)
                | (PortableTypeExpr::LitBool(_), PortableTypeExpr::Bool)
                | (PortableTypeExpr::LitInt(_), PortableTypeExpr::Int)
                | (PortableTypeExpr::LitString(_), PortableTypeExpr::String) => true,
                (PortableTypeExpr::LitBool(a), PortableTypeExpr::LitBool(b)) => a == b,
                (PortableTypeExpr::LitInt(a), PortableTypeExpr::LitInt(b)) => a == b,
                (PortableTypeExpr::LitString(a), PortableTypeExpr::LitString(b)) => {
                    ctx.str_eq(a.as_str(), b.as_str())
                }
                (PortableTypeExpr::LitKeyword(a), PortableTypeExpr::LitKeyword(b)) => {
                    ctx.str_eq(a.as_str(), b.as_str())
                }
                _ => false,
            },
        }
    }

    fn rep_view_may_overlap(
        &self,
        lhs: RepView<'_>,
        rhs: RepView<'_>,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }

        // Step 1: Prune linked type variables and unwrap `Constrained` / `PortableTypeExpr::Var`.
        if let RepView::Ty(t) = lhs {
            if matches!(t, Ty::Var(_)) {
                let pruned = self.prune_ty_ref(t);
                if !core::ptr::eq(pruned, t) {
                    return self.rep_view_may_overlap(RepView::Ty(pruned), rhs, depth + 1, ctx);
                }
            }
        }
        if let RepView::Ty(t) = rhs {
            if matches!(t, Ty::Var(_)) {
                let pruned = self.prune_ty_ref(t);
                if !core::ptr::eq(pruned, t) {
                    return self.rep_view_may_overlap(lhs, RepView::Ty(pruned), depth + 1, ctx);
                }
            }
        }
        if let RepView::Portable(PortableTypeExpr::Constrained { ty, .. }, args) = lhs {
            return self.rep_view_may_overlap(RepView::Portable(ty, args), rhs, depth + 1, ctx);
        }
        if let RepView::Portable(PortableTypeExpr::Constrained { ty, .. }, args) = rhs {
            return self.rep_view_may_overlap(lhs, RepView::Portable(ty, args), depth + 1, ctx);
        }
        if let RepView::Portable(PortableTypeExpr::Var(idx), args) = lhs {
            return match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.rep_view_may_overlap(RepView::Ty(t), rhs, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.rep_view_may_overlap(RepView::Portable(pe, &[]), rhs, depth + 1, ctx)
                }
                None => true,
            };
        }
        if let RepView::Portable(PortableTypeExpr::Var(idx), args) = rhs {
            return match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.rep_view_may_overlap(lhs, RepView::Ty(t), depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.rep_view_may_overlap(lhs, RepView::Portable(pe, &[]), depth + 1, ctx)
                }
                None => true,
            };
        }

        // Step 2: `Never` overlaps nothing.
        let is_never = |v: RepView<'_>| {
            matches!(
                v,
                RepView::Ty(Ty::Never)
                    | RepView::Portable(PortableTypeExpr::Never, _)
            ) || matches!(v, RepView::Portable(PortableTypeExpr::Named(n, _), _) if n == "Never")
        };
        if is_never(lhs) || is_never(rhs) {
            return false;
        }

        // Step 3: Unions distribute via `.any(...)`.
        match lhs {
            RepView::Ty(Ty::Union(ms)) => {
                return ms
                    .iter()
                    .any(|m| self.rep_view_may_overlap(RepView::Ty(m), rhs, depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Union(ms), args) => {
                return ms.iter().any(|m| {
                    self.rep_view_may_overlap(RepView::Portable(m, args), rhs, depth + 1, ctx)
                });
            }
            _ => {}
        }
        match rhs {
            RepView::Ty(Ty::Union(ms)) => {
                return ms
                    .iter()
                    .any(|m| self.rep_view_may_overlap(lhs, RepView::Ty(m), depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Union(ms), args) => {
                return ms.iter().any(|m| {
                    self.rep_view_may_overlap(lhs, RepView::Portable(m, args), depth + 1, ctx)
                });
            }
            _ => {}
        }

        // Step 4: Intersections narrow conservatively via `.all(...)` (empty -> true).
        match lhs {
            RepView::Ty(Ty::Intersection(ms)) => {
                return ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.rep_view_may_overlap(RepView::Ty(m), rhs, depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Intersection(ms), args) => {
                return ms.is_empty()
                    || ms.iter().all(|m| {
                        self.rep_view_may_overlap(RepView::Portable(m, args), rhs, depth + 1, ctx)
                    });
            }
            _ => {}
        }
        match rhs {
            RepView::Ty(Ty::Intersection(ms)) => {
                return ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.rep_view_may_overlap(lhs, RepView::Ty(m), depth + 1, ctx));
            }
            RepView::Portable(PortableTypeExpr::Intersection(ms), args) => {
                return ms.is_empty()
                    || ms.iter().all(|m| {
                        self.rep_view_may_overlap(lhs, RepView::Portable(m, args), depth + 1, ctx)
                    });
            }
            _ => {}
        }

        // Step 5: Handle `Neg` BEFORE expanding transparent aliases/contracts so we
        // never pierce encapsulation by proving a sealed opaque type is a subset of `not T`.
        match lhs {
            RepView::Ty(Ty::Neg(inner)) => {
                if let Ty::Neg(double) = inner.as_ref() {
                    return self.rep_view_may_overlap(RepView::Ty(double), rhs, depth + 1, ctx);
                }
                return !self.rep_view_definitely_subset_of(
                    rhs,
                    RepView::Ty(inner),
                    depth + 1,
                    ctx,
                );
            }
            RepView::Portable(PortableTypeExpr::Neg(inner), args) => {
                if let PortableTypeExpr::Neg(double) = inner.as_ref() {
                    return self.rep_view_may_overlap(
                        RepView::Portable(double, args),
                        rhs,
                        depth + 1,
                        ctx,
                    );
                }
                return !self.rep_view_definitely_subset_of(
                    rhs,
                    RepView::Portable(inner, args),
                    depth + 1,
                    ctx,
                );
            }
            _ => {}
        }
        match rhs {
            RepView::Ty(Ty::Neg(inner)) => {
                if let Ty::Neg(double) = inner.as_ref() {
                    return self.rep_view_may_overlap(lhs, RepView::Ty(double), depth + 1, ctx);
                }
                return !self.rep_view_definitely_subset_of(
                    lhs,
                    RepView::Ty(inner),
                    depth + 1,
                    ctx,
                );
            }
            RepView::Portable(PortableTypeExpr::Neg(inner), args) => {
                if let PortableTypeExpr::Neg(double) = inner.as_ref() {
                    return self.rep_view_may_overlap(
                        lhs,
                        RepView::Portable(double, args),
                        depth + 1,
                        ctx,
                    );
                }
                return !self.rep_view_definitely_subset_of(
                    lhs,
                    RepView::Portable(inner, args),
                    depth + 1,
                    ctx,
                );
            }
            _ => {}
        }

        // Step 6: Expand transparent `TypeDef::Alias` and `TypeDef::Contract`
        // inside portable field representations with cycle & step-budget guards.
        if let RepView::Portable(PortableTypeExpr::Named(name, nargs), outer_args) = lhs {
            if let Some(
                TypeDef::Alias {
                    qualified_name,
                    target,
                    ..
                }
                | TypeDef::Contract {
                    qualified_name,
                    base: target,
                    ..
                },
            ) = self.lookup_canonical_type_def(name)
            {
                if ctx.visited.contains(qualified_name) {
                    return true;
                }
                let resolved =
                    self.resolve_portable_rep_args(nargs, outer_args, depth + 1, ctx);
                ctx.visited.insert(qualified_name.clone());
                let res = self.rep_view_may_overlap(
                    RepView::Portable(target, &resolved),
                    rhs,
                    depth + 1,
                    ctx,
                );
                ctx.visited.remove(qualified_name);
                return res;
            }
        }
        if let RepView::Portable(PortableTypeExpr::Named(name, nargs), outer_args) = rhs {
            if let Some(
                TypeDef::Alias {
                    qualified_name,
                    target,
                    ..
                }
                | TypeDef::Contract {
                    qualified_name,
                    base: target,
                    ..
                },
            ) = self.lookup_canonical_type_def(name)
            {
                if ctx.visited.contains(qualified_name) {
                    return true;
                }
                let resolved =
                    self.resolve_portable_rep_args(nargs, outer_args, depth + 1, ctx);
                ctx.visited.insert(qualified_name.clone());
                let res = self.rep_view_may_overlap(
                    lhs,
                    RepView::Portable(target, &resolved),
                    depth + 1,
                    ctx,
                );
                ctx.visited.remove(qualified_name);
                return res;
            }
        }

        // Step 7: Classify both concrete runtime representations.
        enum Concrete<'a> {
            Any,
            NumericVar,
            FractionalVar,
            SeqVar,
            Unit,
            Bool,
            LitBool(bool),
            Int,
            LitInt(i64),
            Float,
            Rat,
            String,
            LitString(&'a str),
            Keyword,
            LitKeyword(&'a str),
            Bytes,
            FloatArray,
            Regex,
            List,
            Set,
            Map,
            Function,
            EffectHandle,
            UserData,
            TupleTy(&'a [Ty]),
            TuplePortable(&'a [PortableTypeExpr], &'a [PortableRepArg]),
            RecordAny,
            RecordClosedTy(BTreeMap<String, Ty>, bool),
            RecordPortable(&'a [(String, PortableTypeExpr)], &'a [PortableRepArg], bool),
            RecordDef(&'a crate::compiler::unify::RecordDef, Vec<PortableRepArg>),
            AdtDef(&'a crate::compiler::unify::AdtDef),
            BuiltinAdt(&'a str),
            Variant,
        }

        fn classify<'a>(
            u: &'a Unifier,
            v: RepView<'a>,
            depth: usize,
            ctx: &mut RepWalkCtx,
        ) -> Concrete<'a> {
            match v {
                RepView::Ty(t) => match t {
                    Ty::Unit => Concrete::Unit,
                    Ty::Bool => Concrete::Bool,
                    Ty::Singleton(SingletonTy::Bool(b)) => Concrete::LitBool(*b),
                    Ty::Int => Concrete::Int,
                    Ty::Singleton(SingletonTy::Int(n)) => Concrete::LitInt(*n),
                    Ty::Float => Concrete::Float,
                    Ty::Rat => Concrete::Rat,
                    Ty::String => Concrete::String,
                    Ty::Singleton(SingletonTy::String(s)) => Concrete::LitString(s.as_ref()),
                    Ty::Keyword => Concrete::Keyword,
                    Ty::Singleton(SingletonTy::Keyword(k)) => Concrete::LitKeyword(k.as_ref()),
                    Ty::Bytes => Concrete::Bytes,
                    Ty::FloatArray => Concrete::FloatArray,
                    Ty::Regex => Concrete::Regex,
                    Ty::List(_) => Concrete::List,
                    Ty::Set(_) => Concrete::Set,
                    Ty::Map(_, _) => Concrete::Map,
                    Ty::Function { .. } => Concrete::Function,
                    Ty::EffectHandle { .. } => Concrete::EffectHandle,
                    Ty::Tuple(xs) => Concrete::TupleTy(xs),
                    Ty::Record(row) => {
                        let (fields, tail) = u.flatten_field_row(row);
                        Concrete::RecordClosedTy(fields, tail.is_some())
                    }
                    Ty::Variant(_) => Concrete::Variant,
                    Ty::Named(n, args) => match u.lookup_canonical_type_def(n) {
                        Some(TypeDef::Record(rdef)) => {
                            if rdef.is_opaque && rdef.sealed {
                                Concrete::RecordAny
                            } else {
                                match Unifier::rep_args_from_tys(args, ctx) {
                                    Some(rep_args) => Concrete::RecordDef(rdef, rep_args),
                                    None => Concrete::RecordAny,
                                }
                            }
                        }
                        Some(TypeDef::Adt(adt)) => Concrete::AdtDef(adt),
                        Some(TypeDef::Alias { .. } | TypeDef::Contract { .. }) => Concrete::Any,
                        None => match crate::common::nominal_display_name(n) {
                            "UserData" => Concrete::UserData,
                            b @ ("Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read") => {
                                Concrete::BuiltinAdt(b)
                            }
                            _ => Concrete::Any,
                        },
                    },
                    Ty::Var(id) => {
                        if u.record_constraint_of(*id).is_some() {
                            Concrete::RecordAny
                        } else {
                            match u.arena.ty_vars.get(id.0) {
                                Some(crate::compiler::unify::TyVarState::Unbound {
                                    kind, ..
                                }) => match kind {
                                    VarKind::Numeric => Concrete::NumericVar,
                                    VarKind::Fractional => Concrete::FractionalVar,
                                    VarKind::Seq => Concrete::SeqVar,
                                    VarKind::Any | VarKind::DeepMergeClosed => Concrete::Any,
                                },
                                _ => Concrete::Any,
                            }
                        }
                    }
                    _ => Concrete::Any,
                },
                RepView::Portable(pe, args) => match pe {
                    PortableTypeExpr::Unit => Concrete::Unit,
                    PortableTypeExpr::Bool => Concrete::Bool,
                    PortableTypeExpr::LitBool(b) => Concrete::LitBool(*b),
                    PortableTypeExpr::Int => Concrete::Int,
                    PortableTypeExpr::LitInt(n) => Concrete::LitInt(*n),
                    PortableTypeExpr::Float => Concrete::Float,
                    PortableTypeExpr::String => Concrete::String,
                    PortableTypeExpr::LitString(s) => Concrete::LitString(s.as_str()),
                    PortableTypeExpr::LitKeyword(k) => Concrete::LitKeyword(k.as_str()),
                    PortableTypeExpr::List(_) => Concrete::List,
                    PortableTypeExpr::Function { .. } => Concrete::Function,
                    PortableTypeExpr::Tuple(xs) => Concrete::TuplePortable(xs, args),
                    PortableTypeExpr::Record { fields, open } => {
                        Concrete::RecordPortable(fields, args, *open)
                    }
                    PortableTypeExpr::Named(name, nargs) => match name.as_str() {
                        "Unit" => Concrete::Unit,
                        "Bool" => Concrete::Bool,
                        "Int" => Concrete::Int,
                        "Float" => Concrete::Float,
                        "Rat" => Concrete::Rat,
                        "String" => Concrete::String,
                        "Keyword" => Concrete::Keyword,
                        "Bytes" => Concrete::Bytes,
                        "F64Array" => Concrete::FloatArray,
                        "Regex" => Concrete::Regex,
                        "Set" => Concrete::Set,
                        "Map" => Concrete::Map,
                        "UserData" => Concrete::UserData,
                        b @ ("Option" | "Result" | "Ordering" | "Json" | "II" | "Tcp-Read") => {
                            Concrete::BuiltinAdt(b)
                        }
                        _ => match u.lookup_canonical_type_def(name) {
                            Some(TypeDef::Record(rdef)) => {
                                if rdef.is_opaque && rdef.sealed {
                                    Concrete::RecordAny
                                } else {
                                    let rep_args = u.resolve_portable_rep_args(
                                        nargs,
                                        args,
                                        depth + 1,
                                        ctx,
                                    );
                                    Concrete::RecordDef(rdef, rep_args)
                                }
                            }
                            Some(TypeDef::Adt(adt)) => Concrete::AdtDef(adt),
                            _ => Concrete::Any,
                        },
                    },
                    _ => Concrete::Any,
                },
            }
        }

        let cl = classify(self, lhs, depth, ctx);
        let cr = classify(self, rhs, depth, ctx);

        let is_record = |c: &Concrete<'_>| {
            matches!(
                c,
                Concrete::RecordAny
                    | Concrete::RecordClosedTy(_, _)
                    | Concrete::RecordPortable(_, _, _)
                    | Concrete::RecordDef(_, _)
            )
        };
        let is_adt = |c: &Concrete<'_>| {
            matches!(c, Concrete::AdtDef(_) | Concrete::BuiltinAdt(_) | Concrete::Variant)
        };

        match (&cl, &cr) {
            (Concrete::Any, _) | (_, Concrete::Any) => true,
            (Concrete::NumericVar, other) | (other, Concrete::NumericVar) => matches!(
                other,
                Concrete::NumericVar
                    | Concrete::FractionalVar
                    | Concrete::Int
                    | Concrete::LitInt(_)
                    | Concrete::Float
                    | Concrete::Rat
            ),
            (Concrete::FractionalVar, other) | (other, Concrete::FractionalVar) => matches!(
                other,
                Concrete::FractionalVar | Concrete::Float | Concrete::Rat
            ),
            (Concrete::SeqVar, other) | (other, Concrete::SeqVar) => {
                matches!(other, Concrete::SeqVar | Concrete::List | Concrete::Bytes)
            }
            (Concrete::Unit, Concrete::Unit) => true,
            (Concrete::Bool, Concrete::Bool | Concrete::LitBool(_))
            | (Concrete::LitBool(_), Concrete::Bool) => true,
            (Concrete::LitBool(a), Concrete::LitBool(b)) => a == b,
            (Concrete::Int, Concrete::Int | Concrete::LitInt(_))
            | (Concrete::LitInt(_), Concrete::Int) => true,
            (Concrete::LitInt(a), Concrete::LitInt(b)) => a == b,
            (Concrete::Float, Concrete::Float) => true,
            (Concrete::Rat, Concrete::Rat) => true,
            (Concrete::String, Concrete::String | Concrete::LitString(_))
            | (Concrete::LitString(_), Concrete::String) => true,
            (Concrete::LitString(a), Concrete::LitString(b)) => ctx.str_eq(a, b),
            (Concrete::Keyword, Concrete::Keyword | Concrete::LitKeyword(_))
            | (Concrete::LitKeyword(_), Concrete::Keyword) => true,
            (Concrete::LitKeyword(a), Concrete::LitKeyword(b)) => ctx.str_eq(a, b),
            (Concrete::Bytes, Concrete::Bytes) => true,
            (Concrete::FloatArray, Concrete::FloatArray) => true,
            (Concrete::Regex, Concrete::Regex) => true,
            // Empty list/set/map inhabits every element/key-value instantiation.
            (Concrete::List, Concrete::List) => true,
            (Concrete::Set, Concrete::Set) => true,
            (Concrete::Map, Concrete::Map) => true,
            // Callable subtypes (`Set`, `Keyword`, `:kw`, `Regex`, `EffectHandle`,
            // bare-label `Variant`, and unapplied payload-taking ADT / struct-variant
            // constructors represented as `Data::Label(tag, Data::Unit)`) inhabit
            // `Ty::Function` at runtime.
            (Concrete::Function, other) | (other, Concrete::Function) => matches!(
                other,
                Concrete::Function
                    | Concrete::Set
                    | Concrete::Keyword
                    | Concrete::LitKeyword(_)
                    | Concrete::Regex
                    | Concrete::EffectHandle
                    | Concrete::Variant
                    | Concrete::AdtDef(_)
                    | Concrete::BuiltinAdt(_)
            ),
            (Concrete::EffectHandle, Concrete::EffectHandle) => true,
            (Concrete::UserData, Concrete::UserData) => true,
            (Concrete::TupleTy(xs), Concrete::TupleTy(ys)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                        self.rep_view_may_overlap(RepView::Ty(x), RepView::Ty(y), depth + 1, ctx)
                    })
            }
            (Concrete::TupleTy(xs), Concrete::TuplePortable(ys, yargs)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                        self.rep_view_may_overlap(
                            RepView::Ty(x),
                            RepView::Portable(y, yargs),
                            depth + 1,
                            ctx,
                        )
                    })
            }
            (Concrete::TuplePortable(xs, xargs), Concrete::TupleTy(ys)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                        self.rep_view_may_overlap(
                            RepView::Portable(x, xargs),
                            RepView::Ty(y),
                            depth + 1,
                            ctx,
                        )
                    })
            }
            (Concrete::TuplePortable(xs, xargs), Concrete::TuplePortable(ys, yargs)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                        self.rep_view_may_overlap(
                            RepView::Portable(x, xargs),
                            RepView::Portable(y, yargs),
                            depth + 1,
                            ctx,
                        )
                    })
            }
            (l, r) if is_record(l) && is_record(r) => {
                if matches!(l, Concrete::RecordAny) || matches!(r, Concrete::RecordAny) {
                    return true;
                }
                fn extract<'x>(c: &'x Concrete<'x>) -> (Vec<(&'x str, RepView<'x>)>, bool) {
                    match c {
                        Concrete::RecordClosedTy(map, open) => (
                            map.iter()
                                .map(|(k, v)| (k.as_str(), RepView::Ty(v)))
                                .collect(),
                            *open,
                        ),
                        Concrete::RecordPortable(fields, args, open) => (
                            fields
                                .iter()
                                .map(|(k, v)| (k.as_str(), RepView::Portable(v, args)))
                                .collect(),
                            *open,
                        ),
                        Concrete::RecordDef(rdef, rep_args) => (
                            rdef.fields
                                .iter()
                                .map(|(k, v)| (k.as_str(), RepView::Portable(v, rep_args)))
                                .collect(),
                            false,
                        ),
                        _ => (Vec::new(), true),
                    }
                }
                let (fl, open_l) = extract(l);
                let (fr, open_r) = extract(r);
                if !open_l && fr.iter().any(|(k, _)| !fl.iter().any(|(lk, _)| lk == k)) {
                    return false;
                }
                if !open_r && fl.iter().any(|(k, _)| !fr.iter().any(|(rk, _)| rk == k)) {
                    return false;
                }
                for (k, lv) in &fl {
                    if let Some((_, rv)) = fr.iter().find(|(rk, _)| rk == k) {
                        if !self.rep_view_may_overlap(*lv, *rv, depth + 1, ctx) {
                            return false;
                        }
                    }
                }
                true
            }
            (l, r) if is_adt(l) && is_adt(r) => match (l, r) {
                (Concrete::AdtDef(a1), Concrete::AdtDef(a2)) => {
                    if (a1.is_opaque && a1.sealed) || (a2.is_opaque && a2.sealed) {
                        true
                    } else {
                        a1.constructors
                            .keys()
                            .any(|k| a2.constructors.contains_key(k))
                    }
                }
                (Concrete::BuiltinAdt(b1), Concrete::BuiltinAdt(b2)) => b1 == b2,
                (Concrete::BuiltinAdt(b), Concrete::AdtDef(a))
                | (Concrete::AdtDef(a), Concrete::BuiltinAdt(b)) => {
                    if a.is_opaque && a.sealed {
                        true
                    } else {
                        match *b {
                            "Option" => {
                                a.constructors.contains_key("Some")
                                    || a.constructors.contains_key("None")
                            }
                            "Result" => {
                                a.constructors.contains_key("Ok")
                                    || a.constructors.contains_key("Err")
                            }
                            "Ordering" => {
                                a.constructors.contains_key("LT")
                                    || a.constructors.contains_key("EQ")
                                    || a.constructors.contains_key("GT")
                            }
                            _ => true,
                        }
                    }
                }
                _ => true,
            },
            _ => false,
        }
    }

    /// Formats a pinpointed set-theoretic type mismatch diagnostic. When
    /// checking inside a Castagna function intersection arm, names the exact
    /// failing arm index/signature, active narrowed input domain, and returned
    /// vs. expected type so the mistake is immediately actionable.
    pub(in crate::compiler::unify) fn format_set_mismatch(&self, actual: &Ty, expected: &Ty, span: &Span) -> Syntax {
        if self.limits.silent_mismatch_depth > 0 {
            return Syntax::error("Type mismatch", span);
        }
        let act_res = self.resolve_ty(actual);
        let exp_res = self.resolve_ty(expected);
        let precision_hint = match (&act_res, &exp_res) {
            (Ty::Bool, Ty::Singleton(SingletonTy::Bool(b))) => format!(
                " (cannot prove value is always `{}`)",
                if *b { "true" } else { "false" }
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
        if let Some(ref ctx) = self.trackers.intersection_arm_ctx {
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

    pub(super) fn partition_union_by_pred(&self, members: &[Ty], pred: TypePred) -> (Vec<Ty>, Vec<Ty>) {
        let mut matched = Vec::new();
        let mut rest = Vec::new();
        for m in members {
            let (may_match, may_fail) = self.ty_pred_outcome(m, pred);
            if may_match {
                matched.push(m.clone());
            }
            if may_fail {
                rest.push(m.clone());
            }
        }
        (matched, rest)
    }

    /// Checks `actual <: expected` in Hybrid B mode with bounded WAM-trail
    /// backtracking, unification step metering, and recursion depth caps.
    pub(in crate::compiler::unify) fn check_subtype(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking union subtype",
                span,
            ));
        }
        if self.limits.hybrid_subtype_depth >= MAX_HYBRID_SUBTYPE_DEPTH {
            return Err(Syntax::error(
                "Union subtyping exceeded maximum recursion depth",
                span,
            ));
        }
        self.limits.hybrid_subtype_depth += 1;
        let res = self.check_subtype_inner(actual, expected, span);
        self.limits.hybrid_subtype_depth -= 1;
        res
    }

    fn eval_leaf_subtype_neg_or_inter_ref(
        &self,
        leaf: &Ty,
        expected: &Ty,
        cap: usize,
    ) -> (bool, usize) {
        let leaf = self.prune_ty_ref(leaf);
        let root_exp = self.prune_ty_ref(expected);
        if let Ty::Neg(inner) = root_exp {
            let (may_overlap, ticks) = self.types_may_overlap_metered(leaf, inner);
            return (!may_overlap, 1usize.saturating_add(ticks));
        }
        let Ty::Intersection(root_ms) = root_exp else {
            return (false, 0);
        };
        if root_ms.len() >= cap {
            return (false, cap);
        }
        let mut worklist: Vec<(&Ty, usize)> = Vec::with_capacity(root_ms.len());
        for m in root_ms.iter().rev() {
            worklist.push((m, 1));
        }
        let mut steps = 0usize;
        while let Some((cur, depth)) = worklist.pop() {
            if depth > MAX_HYBRID_SUBTYPE_DEPTH {
                return (false, steps);
            }
            let pruned = self.prune_ty_ref(cur);
            match pruned {
                Ty::Neg(inner) => {
                    let (may_overlap, ticks) = self.types_may_overlap_metered(leaf, inner);
                    steps = steps.saturating_add(1usize.saturating_add(ticks));
                    if steps >= cap {
                        return (false, cap);
                    }
                    if may_overlap {
                        return (false, steps);
                    }
                }
                Ty::Intersection(ms) => {
                    steps = steps.saturating_add(1);
                    if steps >= cap
                        || steps
                            .saturating_add(worklist.len())
                            .saturating_add(ms.len())
                            >= cap
                    {
                        return (false, cap);
                    }
                    for m in ms.iter().rev() {
                        worklist.push((m, depth + 1));
                    }
                }
                other => {
                    steps = steps.saturating_add(1);
                    if let (
                        Ty::Singleton(SingletonTy::String(s1)),
                        Ty::Singleton(SingletonTy::String(s2)),
                    )
                    | (
                        Ty::Singleton(SingletonTy::Keyword(s1)),
                        Ty::Singleton(SingletonTy::Keyword(s2)),
                    ) = (leaf, other)
                    {
                        steps = steps.saturating_add(
                            crate::compiler::unify::cost::str_cost(s1)
                                .min(crate::compiler::unify::cost::str_cost(s2)),
                        );
                    }
                    if steps >= cap {
                        return (false, cap);
                    }
                    if !is_leaf_scalar_subtype(leaf, other) {
                        return (false, steps);
                    }
                }
            }
        }
        (true, steps)
    }

    /// Borrow-only fast path for checking `leaf <: expected` when `leaf` is a
    /// concrete scalar or singleton and `expected` is a negation or
    /// intersection. Returns `Ok(Some(()))` if provably satisfied by reference
    /// with zero cloning, `Ok(None)` to fall through to the general path
    /// (after metering `prune_ty(expected)`), or `Err` on complexity limit.
    fn check_leaf_subtype_neg_or_inter_ref(
        &mut self,
        leaf: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<Option<()>, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while checking subtype";
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let cap = rem.saturating_add(1);
        let (satisfied, steps) = self.eval_leaf_subtype_neg_or_inter_ref(leaf, expected, cap);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            steps,
            LIMIT_MSG,
            span,
        )?;
        if satisfied {
            return Ok(Some(()));
        }
        let rem_after = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let clone_cost = self.ty_dag_cost_capped(expected, rem_after.saturating_add(1));
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            clone_cost,
            LIMIT_MSG,
            span,
        )?;
        Ok(None)
    }

    #[inline]
    fn is_o1_subtype_fast_path(
        &self,
        actual: &Ty,
        expected: &Ty,
        silent_mismatch: bool,
    ) -> bool {
        if let (Some(id1), Some(id2)) = (
            self.follow_ty_var_link_chain(actual),
            self.follow_ty_var_link_chain(expected),
        ) {
            if id1 == id2 {
                return true;
            }
        }
        let act_ref = self.prune_ty_ref(actual);
        let exp_ref = self.prune_ty_ref(expected);
        if core::ptr::eq(act_ref, exp_ref) || is_o1_equal_leaf(act_ref, exp_ref) {
            return true;
        }
        if silent_mismatch
            && crate::compiler::unify::solve::concrete_heads_provably_disjoint(act_ref, exp_ref)
        {
            return true;
        }
        is_concrete_leaf_scalar(act_ref) && matches!(exp_ref, Ty::Neg(_) | Ty::Intersection(_))
    }

    fn check_subtype_inner(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let (Some(id1), Some(id2)) = (
            self.follow_ty_var_link_chain(actual),
            self.follow_ty_var_link_chain(expected),
        ) {
            if id1 == id2 {
                return Ok(());
            }
        }
        let act_ref = self.prune_ty_ref(actual);
        let exp_ref = self.prune_ty_ref(expected);
        if core::ptr::eq(act_ref, exp_ref) || is_o1_equal_leaf(act_ref, exp_ref) {
            return Ok(());
        }
        if self.limits.silent_mismatch_depth > 0
            && crate::compiler::unify::solve::concrete_heads_provably_disjoint(act_ref, exp_ref)
        {
            return Err(Syntax::error("Type mismatch", span));
        }

        if is_concrete_leaf_scalar(act_ref) && matches!(exp_ref, Ty::Neg(_) | Ty::Intersection(_)) {
            if let Some(()) = self.check_leaf_subtype_neg_or_inter_ref(actual, expected, span)? {
                return Ok(());
            }
        }

        if !self.effects.strict_effect_match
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
                if let Ty::Intersection(lhs_members) = lhs {
                    return self.check_subtype_inter_inter(&lhs_members, &rhs_members, span);
                }
                const LIMIT_MSG: &str =
                    "Type inference exceeded unification complexity limit while checking intersection subtype";
                for m in &rhs_members {
                    if !self.is_o1_subtype_fast_path(&lhs, m, self.limits.silent_mismatch_depth > 0)
                    {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cap = rem.saturating_add(1);
                        let lhs_cost = self.ty_dag_cost_capped(&lhs, cap);
                        let m_cost = self.ty_dag_cost_capped(m, cap.saturating_sub(lhs_cost));
                        crate::compiler::unify::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            lhs_cost.saturating_add(m_cost),
                            LIMIT_MSG,
                            span,
                        )?;
                    }
                    self.check_subtype(&lhs, m, span)?;
                }
                Ok(())
            }

            // Passing a union/singleton/negation/intersection into a polymorphic type variable:
            // bind directly (`bind_ty_var` validates `Seq`/`Numeric`/`Fractional` vars).
            (lhs @ (Ty::Union(_) | Ty::Intersection(_) | Ty::Neg(_) | Ty::Singleton(_)), Ty::Var(v)) => {
                self.unify(&lhs, &Ty::Var(v), span)
            }

            // Left union: EVERY member of `lhs_members` must satisfy `rhs`.
            (Ty::Union(lhs_members), rhs) => self.check_subtype_left_union(&lhs_members, &rhs, span),

            // Literal singletons: `"a" <: "a"`, `"a" <: String`, `0 <: Int`, `True <: Bool`.
            (Ty::Singleton(s1), Ty::Singleton(s2)) => {
                if self.singleton_eq_metered(&s1, &s2, span)? {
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
            ) => self.check_subtype_callable_keyword(&arg, &ret, &effect, span),
            // Callable set subtyping: `Set a <: a -> Bool / eff`.
            (Ty::Set(elem_ty), Ty::Function { arg, ret, effect }) => {
                self.check_subtype(&arg, &elem_ty, span)?;
                self.check_subtype(&Ty::Bool, &ret, span)?;
                self.check_effect_subtype(&EffectRow::Empty, &effect, span)
            }

            // Contravariant negation: `not A <: not B` iff `B <: A`.
            (Ty::Neg(a), Ty::Neg(b)) => self.check_subtype(&b, &a, span),
            // Right negation: `lhs <: not inner` iff `lhs` and `inner` have
            // provably disjoint runtime representations (inspecting sealed
            // `opaque` aliases, contracts, and records conservatively).
            (lhs, Ty::Neg(inner)) => self.check_subtype_right_neg(&lhs, &inner, span),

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
                self.check_subtype(&out_ty, &r2, span)?;
                if lhs_members.len() > 1 {
                    // Subsuming a multi-arm intersection into a single arrow can drop
                    // non-selected conjuncts and their local effects.
                    for m in &lhs_members {
                        self.note_effect_escape_payload(m);
                        self.note_ty_escape_sink_vars(m, span)?;
                    }
                }
                Ok(())
            }

            // Left intersection: holds if `lhs \ rhs == Never` (on concrete
            // non-Named/non-Var types) or any conjunct `<: rhs`.
            (Ty::Intersection(lhs_members), rhs) => {
                self.check_subtype_left_intersection(&lhs_members, &rhs, span)
            }

            // Right union: `lhs` must satisfy at least one member of `rhs_members`,
            // OR have empty set-theoretic residual `lhs \ Union(rhs_members) == Never`
            // (covering `Bool <: True | False`, `String <: "a" | (String & not "a")`,
            // and `Int <: 0 | (Int & not 0)`).
            (lhs, Ty::Union(rhs_members)) => self.check_subtype_right_union(lhs, rhs_members, span),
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
            (Ty::Record(r1), Ty::Record(r2)) => self.check_subtype_record_record(&r1, &r2, span),
            (Ty::Variant(r1), Ty::Variant(r2)) => self.check_subtype_variant_variant(&r1, &r2, span),
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                self.check_subtype_named_named(&n1, &a1, &a2, span)
            }
            (Ty::Named(n, args), Ty::Record(r2)) => {
                self.check_subtype_named_record(n, args, r2, span)
            }
            (lhs @ (Ty::Named(_, _) | Ty::Record(_)), Ty::Var(v))
                if self.record_constraint_of(v).is_some() =>
            {
                self.check_subtype_record_constraint_var(lhs, v, span)
            }
            (lhs, rhs) => self.unify(&lhs, &rhs, span),
        }
    }

    #[inline(never)]
    fn check_subtype_left_union(
        &mut self,
        lhs_members: &[Ty],
        rhs: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while checking union subtype";
        for m in lhs_members {
            if !self.is_o1_subtype_fast_path(m, rhs, self.limits.silent_mismatch_depth > 0) {
                let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap = rem.saturating_add(1);
                let rhs_cost = self.ty_dag_cost_capped(rhs, cap);
                let m_cost = self.ty_dag_cost_capped(m, cap.saturating_sub(rhs_cost));
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    rhs_cost.saturating_add(m_cost),
                    LIMIT_MSG,
                    span,
                )?;
            }
            if let Err(err) = self.check_subtype(m, rhs, span) {
                if err.reason().contains("exceeded")
                    || self.arena.trail_depth > 0
                    || self.limits.silent_mismatch_depth > 0
                {
                    return Err(err);
                }
                let lhs_res = self.resolve_ty(&Ty::Union(lhs_members.to_vec()));
                let rhs_res = self.resolve_ty(rhs);
                let m_res = self.resolve_ty(m);
                let guard_hint = match rhs_res {
                    Ty::Int => "narrow with `if is-int ...` or `match` first",
                    Ty::String => "narrow with `if is-string ...` or `match` first",
                    Ty::Bool => "narrow with `if is-bool ...` or `match` first",
                    Ty::Float => "narrow with `if is-float ...` or `match` first",
                    Ty::Rat => "narrow with `if is-rat ...` or `match` first",
                    Ty::Keyword => "narrow with `if is-keyword ...` or `match` first",
                    Ty::List(_) => "narrow with `if is-list ...` or `match` first",
                    Ty::Record(_) => "narrow with `if is-record ...` or `match` first",
                    _ => "narrow the union with `if is-...` or `match` before passing it here",
                };
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: union `{}` is not a subtype of `{}` (member `{}` does not match)",
                        lhs_res, rhs_res, m_res
                    ),
                    span,
                )
                .with_hint(guard_hint));
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_subtype_callable_keyword(
        &mut self,
        arg: &Ty,
        ret: &Ty,
        effect: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let val_ty = self.fresh_ty_var(VarKind::Any);
        self.check_subtype(
            arg,
            &Ty::Map(Box::new(Ty::Keyword), Box::new(val_ty.clone())),
            span,
        )?;
        let opt_ty = self.option_ty(val_ty);
        self.check_subtype(&opt_ty, ret, span)?;
        self.check_effect_subtype(&EffectRow::Empty, effect, span)
    }

    pub(in crate::compiler::unify) fn resolve_ty_metered_subtype(
        &mut self,
        ty: &Ty,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let start = crate::compiler::unify::MAX_RESOLVE_NODES.min(rem.saturating_add(1));
        let mut budget = start;
        let resolved = self.resolve_ty_bounded(ty, &mut budget);
        let consumed = start.saturating_sub(budget);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            consumed,
            "Type inference exceeded unification complexity limit while checking subtype",
            span,
        )?;
        if budget == 0 {
            // A truncated structural node (e.g. partial `Ty::Tuple` or `Ty::Union`)
            // can alter arity or drop members and is unsound for disjointness or
            // set-subtraction; collapse to opaque unknown so callers stay sound.
            return Ok(Ty::Named("...".to_string(), Vec::new()));
        }
        Ok(resolved)
    }

    #[inline(never)]
    fn check_subtype_right_neg(
        &mut self,
        lhs: &Ty,
        inner: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (may_overlap, ticks) = self.types_may_overlap_metered(lhs, inner);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            ticks,
            "Type inference exceeded unification complexity limit while checking subtype",
            span,
        )?;
        if !may_overlap {
            // Subsuming `lhs` into `not inner` erases `lhs`'s structure
            // (including any embedded local `EffectTag`s or effect rows);
            // record `lhs` as a dynamic escape payload and mark its vars so
            // local effects cannot smuggle past `:: not T`.
            self.note_effect_escape_payload(lhs);
            self.note_ty_escape_sink_vars(lhs, span)?;
            return Ok(());
        }
        let res_lhs = self.resolve_ty_metered_subtype(lhs, span)?;
        let res_inner = self.resolve_ty_metered_subtype(inner, span)?;
        let (res_may_overlap, res_ticks) = self.types_may_overlap_metered(&res_lhs, &res_inner);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            res_ticks,
            "Type inference exceeded unification complexity limit while checking subtype",
            span,
        )?;
        if !res_may_overlap {
            self.note_effect_escape_payload(lhs);
            self.note_ty_escape_sink_vars(lhs, span)?;
            Ok(())
        } else {
            if self.limits.silent_mismatch_depth > 0 {
                return Err(Syntax::error("Type mismatch", span));
            }
            let overlap = Ty::intersection(vec![res_lhs.clone(), res_inner.clone()]);
            let detail = if matches!(overlap, Ty::Never) {
                format!(
                    " (runtime representation of `{}` may overlap `{}`)",
                    res_lhs, res_inner
                )
            } else {
                format!(" (overlapping slice: `{}`)", overlap)
            };
            Err(Syntax::error(
                &format!(
                    "Type mismatch: `{}` violates `{}`{}",
                    res_lhs,
                    Ty::neg(res_inner),
                    detail
                ),
                span,
            ))
        }
    }

    #[inline(never)]
    fn check_subtype_inter_inter(
        &mut self,
        lhs_members: &[Ty],
        rhs_members: &[Ty],
        span: &Span,
    ) -> Result<(), Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while checking intersection subtype";
        let mut used = vec![false; lhs_members.len()];
        for rm in rhs_members {
            let mut matched_single = false;
            let mut budget_err: Option<Syntax> = None;
            self.with_silent_mismatch(|u| {
                for (idx, lm) in lhs_members.iter().enumerate() {
                    if !u.is_o1_subtype_fast_path(lm, rm, true) {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(u.limits.unify_steps);
                        let cap = rem.saturating_add(1);
                        let lm_cost = u.ty_dag_cost_capped(lm, cap);
                        let rm_cost = u.ty_dag_cost_capped(rm, cap.saturating_sub(lm_cost));
                        if let Err(err) = crate::compiler::unify::cost::charge_unify_steps(
                            &mut u.limits.unify_steps,
                            lm_cost.saturating_add(rm_cost),
                            LIMIT_MSG,
                            span,
                        ) {
                            budget_err = Some(err);
                            break;
                        }
                    }
                    let mark = u.begin_trail();
                    match u.check_subtype(lm, rm, span) {
                        Ok(()) => {
                            u.commit_trail(mark);
                            used[idx] = true;
                            matched_single = true;
                            break;
                        }
                        Err(err) => {
                            u.rollback_trail(mark);
                            if err.reason().contains("exceeded") {
                                budget_err = Some(err);
                                break;
                            }
                        }
                    }
                }
            });
            if let Some(err) = budget_err {
                return Err(err);
            }
            if !matched_single {
                let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap = rem.saturating_add(1);
                let mut fallback_cost = self.ty_dag_cost_capped(rm, cap);
                for lm in lhs_members {
                    if fallback_cost >= cap {
                        break;
                    }
                    fallback_cost = fallback_cost.saturating_add(
                        self.ty_dag_cost_capped(lm, cap.saturating_sub(fallback_cost)),
                    );
                }
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    fallback_cost,
                    LIMIT_MSG,
                    span,
                )?;
                self.check_subtype(&Ty::Intersection(lhs_members.to_vec()), rm, span)?;
            }
        }
        // Any conjunct of `lhs_members` not preserved by a 1-to-1 match in
        // `rhs_members` was dropped by intersection subsumption.
        for (idx, lm) in lhs_members.iter().enumerate() {
            if !used[idx] {
                self.note_effect_escape_payload(lm);
                self.note_ty_escape_sink_vars(lm, span)?;
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_subtype_left_intersection(
        &mut self,
        lhs_members: &[Ty],
        rhs: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while checking intersection subtype";
        let mut resolved_lhs_members = Vec::with_capacity(lhs_members.len());
        for m in lhs_members {
            resolved_lhs_members.push(self.resolve_ty_metered_subtype(m, span)?);
        }
        let res_lhs = Ty::intersection(resolved_lhs_members);
        let res_rhs = self.resolve_ty_metered_subtype(rhs, span)?;
        if !self.ty_contains_named_or_var(&res_lhs)
            && !self.ty_contains_named_or_var(&res_rhs)
            && matches!(Ty::subtract(&res_lhs, &res_rhs), Ty::Never)
        {
            if lhs_members.len() > 1
                || ty_contains_neg(&res_rhs)
                || ty_contains_intersection(&res_lhs)
            {
                for m in lhs_members {
                    self.note_effect_escape_payload(m);
                    self.note_ty_escape_sink_vars(m, span)?;
                }
            }
            return Ok(());
        }
        let mut matched_idx: Option<usize> = None;
        let mut budget_err: Option<Syntax> = None;
        self.with_silent_mismatch(|u| {
            for (idx, m) in lhs_members.iter().enumerate() {
                if !u.is_o1_subtype_fast_path(m, rhs, true) {
                    let rem = MAX_UNIFY_STEPS.saturating_sub(u.limits.unify_steps);
                    let cap = rem.saturating_add(1);
                    let m_cost = u.ty_dag_cost_capped(m, cap);
                    let rhs_cost = u.ty_dag_cost_capped(rhs, cap.saturating_sub(m_cost));
                    if let Err(err) = crate::compiler::unify::cost::charge_unify_steps(
                        &mut u.limits.unify_steps,
                        m_cost.saturating_add(rhs_cost),
                        LIMIT_MSG,
                        span,
                    ) {
                        budget_err = Some(err);
                        break;
                    }
                }
                let mark = u.begin_trail();
                match u.check_subtype(m, rhs, span) {
                    Ok(()) => {
                        u.commit_trail(mark);
                        matched_idx = Some(idx);
                        break;
                    }
                    Err(err) => {
                        u.rollback_trail(mark);
                        if err.reason().contains("exceeded") {
                            budget_err = Some(err);
                            break;
                        }
                    }
                }
            }
        });
        if let Some(err) = budget_err {
            return Err(err);
        }
        if let Some(idx) = matched_idx {
            if lhs_members.len() > 1 || ty_contains_neg(&res_rhs) {
                for (other_idx, other) in lhs_members.iter().enumerate() {
                    if other_idx != idx || ty_contains_neg(&res_rhs) {
                        self.note_effect_escape_payload(other);
                        self.note_ty_escape_sink_vars(other, span)?;
                    }
                }
            }
            return Ok(());
        }
        Err(self.format_set_mismatch(&res_lhs, &res_rhs, span))
    }

    #[inline(never)]
    fn check_subtype_right_union(
        &mut self,
        lhs: Ty,
        rhs_members: Vec<Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Ty::Var(v) = lhs {
            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let mut scanned = 0usize;
            let mut found = false;
            for m in &rhs_members {
                scanned = scanned.saturating_add(1);
                if scanned > rem {
                    break;
                }
                if matches!(self.prune_ty_ref(m), Ty::Var(mv) if *mv == v) {
                    found = true;
                    break;
                }
            }
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                scanned,
                "Type inference exceeded unification complexity limit while checking union subtype",
                span,
            )?;
            if found {
                return Ok(());
            }
            return self.unify(&lhs, &Ty::Union(rhs_members), span);
        }
        if self.limits.hybrid_backtrack_depth >= MAX_HYBRID_BACKTRACK_DEPTH {
            return Err(Syntax::error(
                "Union subtyping exceeded maximum backtracking depth",
                span,
            ));
        }
        self.limits.hybrid_backtrack_depth += 1;
        let prev_strict = self.effects.strict_effect_match;
        let mut matched = false;
        let mut budget_err: Option<Syntax> = None;

        let passes: &[bool] = if prev_strict { &[true] } else { &[true, false] };
        self.with_silent_mismatch(|u| {
            'passes: for &strict_pass in passes {
                u.effects.strict_effect_match = strict_pass;
                for candidate in &rhs_members {
                    if !u.is_o1_subtype_fast_path(&lhs, candidate, true) {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(u.limits.unify_steps);
                        let cap = rem.saturating_add(1);
                        let lhs_cost = u.ty_dag_cost_capped(&lhs, cap);
                        let cand_cost =
                            u.ty_dag_cost_capped(candidate, cap.saturating_sub(lhs_cost));
                        if let Err(err) = crate::compiler::unify::cost::charge_unify_steps(
                            &mut u.limits.unify_steps,
                            lhs_cost.saturating_add(cand_cost),
                            "Type inference exceeded unification complexity limit while checking union subtype",
                            span,
                        ) {
                            budget_err = Some(err);
                            break 'passes;
                        }
                    }
                    let mark = u.begin_trail();
                    match u.check_subtype(&lhs, candidate, span) {
                        Ok(()) => {
                            u.commit_trail(mark);
                            matched = true;
                            break 'passes;
                        }
                        Err(err) => {
                            u.rollback_trail(mark);
                            if err.reason().contains("exceeded") {
                                budget_err = Some(err);
                                break 'passes;
                            }
                        }
                    }
                }
            }
        });
        self.effects.strict_effect_match = prev_strict;
        self.limits.hybrid_backtrack_depth -= 1;
        if let Some(err) = budget_err {
            return Err(err);
        }
        if matched {
            Ok(())
        } else {
            // Exact Castagna subtraction fallback for finite/partitioned domains.
            // Never trust raw `Ty::subtract` when `Ty::Named` or `Ty::Var` is present,
            // because `Ty::subtract` cannot inspect unifier-level alias or contract
            // representations.
            let res_lhs = self.resolve_ty_metered_subtype(&lhs, span)?;
            let mut resolved_rhs_members = Vec::with_capacity(rhs_members.len());
            for m in &rhs_members {
                resolved_rhs_members.push(self.resolve_ty_metered_subtype(m, span)?);
            }
            let lhs_concrete = !self.ty_contains_named_or_var(&res_lhs);
            let rhs_all_concrete = resolved_rhs_members
                .iter()
                .all(|m| !self.ty_contains_named_or_var(m));
            let safe_raw_sub = lhs_concrete && rhs_all_concrete;
            let universal = is_universal_union(&resolved_rhs_members);
            let mut cached_res_rhs: Option<Ty> = None;
            let residual = if safe_raw_sub {
                let res_rhs = Ty::union(resolved_rhs_members.clone());
                let sub = Ty::subtract(&res_lhs, &res_rhs);
                cached_res_rhs = Some(res_rhs);
                sub
            } else if universal {
                Ty::Never
            } else if lhs_concrete {
                let concrete_rhs: Vec<Ty> = resolved_rhs_members
                    .iter()
                    .filter(|m| !self.ty_contains_named_or_var(m))
                    .cloned()
                    .collect();
                if concrete_rhs.is_empty() {
                    res_lhs.clone()
                } else {
                    Ty::subtract(&res_lhs, &Ty::union(concrete_rhs))
                }
            } else {
                res_lhs.clone()
            };
            if matches!(residual, Ty::Never) {
                if universal
                    || resolved_rhs_members.iter().any(ty_contains_neg)
                    || ty_contains_intersection(&res_lhs)
                {
                    self.note_effect_escape_payload(&lhs);
                    self.note_ty_escape_sink_vars(&lhs, span)?;
                }
                return Ok(());
            }
            if self.limits.silent_mismatch_depth > 0 {
                return Err(Syntax::error("Type mismatch", span));
            }
            let res_rhs = cached_res_rhs.unwrap_or_else(|| Ty::union(resolved_rhs_members));
            if self.trackers.intersection_arm_ctx.is_some() {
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

    #[inline(never)]
    fn check_subtype_record_record(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (f1, t1) = self.flatten_field_row(r1);
        let (f2, t2) = self.flatten_field_row(r2);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            f1.len().saturating_add(f2.len()),
            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
            span,
        )?;
        for k in f1.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }
        for k in f2.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }
        for (k, exp_ty) in &f2 {
            match f1.get(k) {
                Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                None => {
                    if t1.is_some() {
                        self.unify(&Ty::Record(r1.clone()), &Ty::Record(r2.clone()), span)?;
                        return Ok(());
                    }
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Record `{}` is missing required field `{}`",
                            self.resolve_ty(&Ty::Record(r1.clone())),
                            k
                        ),
                        span,
                    ));
                }
            }
        }
        // Refresh tails in case checking shared fields linked `t1` or `t2`.
        let (extra1, t1) = match t1 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        let (extra2, t2) = match t2 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            extra1.len().saturating_add(extra2.len()),
            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
            span,
        )?;
        for k in extra1.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }
        for k in extra2.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }
        let mut all_f1 = f1;
        for (k, v) in extra1 {
            all_f1.entry(k).or_insert(v);
        }
        let mut all_f2_keys: BTreeSet<String> = f2.keys().cloned().collect();
        for (k, exp_ty) in &extra2 {
            if !all_f2_keys.insert(k.clone()) {
                continue;
            }
            match all_f1.get(k) {
                Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                None => {
                    if t1.is_some() {
                        self.unify(&Ty::Record(r1.clone()), &Ty::Record(r2.clone()), span)?;
                        return Ok(());
                    }
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Record `{}` is missing required field `{}`",
                            self.resolve_ty(&Ty::Record(r1.clone())),
                            k
                        ),
                        span,
                    ));
                }
            }
        }
        if let Some(tv2) = t2 {
            // Link open tail `tv2` to the residual fields of `r1` not in `r2`
            // so open-record subtyping never leaves `tv2`
            // unconstrained and `lacks`/`homogeneous`/level/occurs/escape-sink
            // checks all fire uniformly.
            let residual_fields: BTreeMap<String, Ty> = all_f1
                .into_iter()
                .filter(|(k, _)| !all_f2_keys.contains(k))
                .collect();
            let residual = FieldRow::from_fields(residual_fields, t1);
            self.unify_field_row(&residual, &FieldRow::Var(tv2), false, span)?;
        } else {
            for k in all_f1.keys() {
                if !all_f2_keys.contains(k) {
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                            self.resolve_ty(&Ty::Record(r1.clone())),
                            k,
                            self.resolve_ty(&Ty::Record(r2.clone()))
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

    #[inline(never)]
    fn check_subtype_variant_variant(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (f1, t1) = self.flatten_field_row(r1);
        let (f2, t2) = self.flatten_field_row(r2);
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            f1.len().saturating_add(f2.len()),
            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
            span,
        )?;
        for tag in f1.keys() {
            self.charge_ty_str_unify_steps(tag, span)?;
        }
        for tag in f2.keys() {
            self.charge_ty_str_unify_steps(tag, span)?;
        }
        let mut extra_f1: BTreeMap<String, Ty> = BTreeMap::new();
        for (tag, act_ty) in &f1 {
            match f2.get(tag) {
                Some(exp_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                None => {
                    if t2.is_none() {
                        if self.limits.silent_mismatch_depth > 0 {
                            return Err(Syntax::error("Type mismatch", span));
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Variant `{}` has tag `{}` not present in `{}`",
                                self.resolve_ty(&Ty::Variant(r1.clone())),
                                tag,
                                self.resolve_ty(&Ty::Variant(r2.clone()))
                            ),
                            span,
                        ));
                    }
                    extra_f1.insert(tag.clone(), act_ty.clone());
                }
            }
        }
        // Refresh tails in case checking shared tags linked `t1` or `t2`.
        let (more1, t1) = match t1 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        let (more2, t2) = match t2 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            more1.len().saturating_add(more2.len()),
            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
            span,
        )?;
        for tag in more1.keys() {
            self.charge_ty_str_unify_steps(tag, span)?;
        }
        for tag in more2.keys() {
            self.charge_ty_str_unify_steps(tag, span)?;
        }
        let mut all_f2 = f2;
        for (k, v) in more2 {
            all_f2.entry(k).or_insert(v);
        }
        let mut all_f1_keys: BTreeSet<String> = f1.keys().cloned().collect();
        for (tag, act_ty) in more1 {
            if !all_f1_keys.insert(tag.clone()) {
                continue;
            }
            match all_f2.get(&tag) {
                Some(exp_ty) => self.check_subtype(&act_ty, exp_ty, span)?,
                None => {
                    if t2.is_none() {
                        if self.limits.silent_mismatch_depth > 0 {
                            return Err(Syntax::error("Type mismatch", span));
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Variant `{}` has tag `{}` not present in `{}`",
                                self.resolve_ty(&Ty::Variant(r1.clone())),
                                tag,
                                self.resolve_ty(&Ty::Variant(r2.clone()))
                            ),
                            span,
                        ));
                    }
                    extra_f1.insert(tag, act_ty);
                }
            }
        }
        if let Some(tv2) = t2 {
            if t1.is_some() {
                let extra_f2: BTreeMap<String, Ty> = all_f2
                    .into_iter()
                    .filter(|(k, _)| !all_f1_keys.contains(k))
                    .collect();
                let lhs_rem = FieldRow::from_fields(extra_f1, t1);
                let rhs_rem = FieldRow::from_fields(extra_f2, Some(tv2));
                self.unify_field_row(&lhs_rem, &rhs_rem, true, span)?;
            } else {
                let residual = FieldRow::from_fields(extra_f1, None);
                self.unify_field_row(&residual, &FieldRow::Var(tv2), true, span)?;
            }
        } else if let Some(t1_rv) = t1 {
            self.unify_field_row(&FieldRow::Var(t1_rv), &FieldRow::Empty, true, span)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn check_subtype_named_named(
        &mut self,
        n1: &str,
        a1: &[Ty],
        a2: &[Ty],
        span: &Span,
    ) -> Result<(), Syntax> {
        let variances = self.adt_param_variances(n1).map_err(|()| {
            Syntax::error(
                "Type inference exceeded unification complexity limit while computing type variance",
                span,
            )
        })?;
        if variances.len() != a1.len() {
            // Fail closed to invariance when `n1` is unknown or out of
            // scope (e.g., an escaped local ADT whose canonical entry
            // was rolled back on scope exit).
            for (x, y) in a1.iter().zip(a2.iter()) {
                self.unify(x, y, span)?;
            }
            return Ok(());
        }
        for ((x, y), var) in a1.iter().zip(a2.iter()).zip(variances) {
            match var {
                Variance::Covariant => self.check_subtype(x, y, span)?,
                Variance::Contravariant => self.check_subtype(y, x, span)?,
                Variance::Bivariant | Variance::Invariant => self.unify(x, y, span)?,
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_subtype_named_record(
        &mut self,
        n: String,
        args: Vec<Ty>,
        r2: FieldRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (f2, t2) = self.flatten_field_row(&r2);
        if let Some(tv2) = t2 {
            if let Some((f1, is_sealed)) = self.resolve_named_record_fields(&n, &args, span)? {
                if is_sealed {
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Cannot access fields of sealed opaque record `{}` outside its defining module",
                            self.resolve_ty(&Ty::Named(n, args))
                        ),
                        span,
                    ));
                }
                for (k, exp_ty) in &f2 {
                    match f1.get(k) {
                        Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if self.limits.silent_mismatch_depth > 0 {
                                return Err(Syntax::error("Type mismatch", span));
                            }
                            let resolved_fields: BTreeMap<String, Ty> = f1
                                .iter()
                                .map(|(fk, fv)| (fk.clone(), self.resolve_ty(fv)))
                                .collect();
                            let shape = Ty::Record(FieldRow::from_fields(resolved_fields, None));
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` ({}) is missing required field `{}`",
                                    self.resolve_ty(&Ty::Named(n, args)),
                                    shape,
                                    k
                                ),
                                span,
                            ));
                        }
                    }
                }
                // Refresh `tv2` in case checking shared fields linked it, then
                // link the residual fields of `Named` into `tv2`.
                let (extra2, t2_after) = self.flatten_field_row(&FieldRow::Var(tv2));
                let mut all_f2_keys: BTreeSet<String> = f2.keys().cloned().collect();
                for (k, exp_ty) in &extra2 {
                    if !all_f2_keys.insert(k.clone()) {
                        continue;
                    }
                    match f1.get(k) {
                        Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if self.limits.silent_mismatch_depth > 0 {
                                return Err(Syntax::error("Type mismatch", span));
                            }
                            let resolved_fields: BTreeMap<String, Ty> = f1
                                .iter()
                                .map(|(fk, fv)| (fk.clone(), self.resolve_ty(fv)))
                                .collect();
                            let shape = Ty::Record(FieldRow::from_fields(resolved_fields, None));
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` ({}) is missing required field `{}`",
                                    self.resolve_ty(&Ty::Named(n, args)),
                                    shape,
                                    k
                                ),
                                span,
                            ));
                        }
                    }
                }
                let residual_fields: BTreeMap<String, Ty> = f1
                    .into_iter()
                    .filter(|(k, _)| !all_f2_keys.contains(k))
                    .collect();
                if let Some(rem_tv2) = t2_after {
                    let residual = FieldRow::from_fields(residual_fields, None);
                    self.unify_field_row(&residual, &FieldRow::Var(rem_tv2), false, span)?;
                } else if let Some(extra_k) = residual_fields.keys().next() {
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                            self.resolve_ty(&Ty::Named(n, args)),
                            extra_k,
                            self.resolve_ty(&Ty::Record(r2))
                        ),
                        span,
                    ));
                }
                return Ok(());
            }
        }
        self.unify(&Ty::Named(n, args), &Ty::Record(r2), span)
    }

    #[inline(never)]
    fn check_subtype_record_constraint_var(
        &mut self,
        lhs: Ty,
        v: crate::common::TyVarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let rc_cost = self.ty_dag_cost_capped(&Ty::Var(v), rem.saturating_add(1));
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            rc_cost,
            "Type inference exceeded unification complexity limit (record constraint too large)",
            span,
        )?;
        if self.record_constraint_of(v).is_none() {
            return self.unify(&lhs, &Ty::Var(v), span);
        }
        if !(self.ty_needs_bidirectional(&lhs) || self.ty_needs_bidirectional(&Ty::Var(v))) {
            return self.unify(&lhs, &Ty::Var(v), span);
        }
        let Some(rc) = self.record_constraint_of(v).cloned() else {
            return self.unify(&lhs, &Ty::Var(v), span);
        };
        let var_level = match self.arena.ty_vars[v.0] {
            crate::compiler::unify::TyVarState::Unbound { level, .. } => level,
            _ => 0,
        };
        self.occurs_and_adjust_ty(v, var_level, &lhs, span)?;
        match &lhs {
            Ty::Named(n, args) => {
                if let Some((f1, is_sealed)) =
                    self.resolve_named_record_fields(n, args, span)?
                {
                    if is_sealed {
                        if self.limits.silent_mismatch_depth > 0 {
                            return Err(Syntax::error("Type mismatch", span));
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Cannot access fields of sealed opaque record `{}` outside its defining module",
                                self.resolve_ty(&lhs)
                            ),
                            span,
                        ));
                    }
                    self.set_ty_var_checked(
                        v,
                        crate::compiler::unify::TyVarState::Link(lhs.clone()),
                        span,
                    )?;
                    for (k, exp_ty) in &rc.fields {
                        match f1.get(k) {
                            Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                            None => {
                                if self.limits.silent_mismatch_depth > 0 {
                                    return Err(Syntax::error("Type mismatch", span));
                                }
                                return Err(Syntax::error(
                                    &format!(
                                        "Record `{}` is missing required field `{}`",
                                        self.resolve_ty(&lhs),
                                        k
                                    ),
                                    span,
                                ));
                            }
                        }
                    }
                    if let Some(ref hom) = rc.homogeneous {
                        for act_ty in f1.values() {
                            self.check_subtype(act_ty, hom, span)?;
                        }
                    }
                    return Ok(());
                }
                self.unify(&lhs, &Ty::Var(v), span)
            }
            Ty::Record(r1) => {
                let (f1, t1) = self.flatten_field_row(r1);
                self.set_ty_var_checked(
                    v,
                    crate::compiler::unify::TyVarState::Link(lhs.clone()),
                    span,
                )?;
                for (k, exp_ty) in &rc.fields {
                    match f1.get(k) {
                        Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if let Some(t1_rv) = t1 {
                                let tail_req = FieldRow::Extend {
                                    label: k.clone(),
                                    ty: Box::new(exp_ty.clone()),
                                    tail: Box::new(self.fresh_field_row()),
                                };
                                self.unify_field_row(
                                    &FieldRow::Var(t1_rv),
                                    &tail_req,
                                    false,
                                    span,
                                )?;
                            } else {
                                if self.limits.silent_mismatch_depth > 0 {
                                    return Err(Syntax::error("Type mismatch", span));
                                }
                                return Err(Syntax::error(
                                    &format!(
                                        "Record `{}` is missing required field `{}`",
                                        self.resolve_ty(&lhs),
                                        k
                                    ),
                                    span,
                                ));
                            }
                        }
                    }
                }
                if let Some(ref hom) = rc.homogeneous {
                    for act_ty in f1.values() {
                        self.check_subtype(act_ty, hom, span)?;
                    }
                    if let Some(t1_rv) = t1 {
                        self.attach_homogeneous(t1_rv, hom.clone(), span)?;
                    }
                }
                Ok(())
            }
            _ => self.unify(&lhs, &Ty::Var(v), span),
        }
    }

    /// Ensures the cached epoch-keyed parameter variance table is up to date
    /// for all declared ADTs, nominal records, transparent aliases, and
    /// contracts using a worklist fixed-point metered against
    /// `MAX_UNIFY_STEPS`.
    pub(in crate::compiler::unify) fn ensure_variance_table(
        &mut self,
    ) -> Result<Arc<HashMap<String, Vec<Variance>>>, ()> {
        if let Some((epoch, ref cached)) = self.scopes.variance_cache {
            if epoch == self.scopes.variance_epoch {
                return Ok(Arc::clone(cached));
            }
        }
        let mut steps = self.limits.unify_steps;
        if steps > MAX_UNIFY_STEPS {
            return Err(());
        }
        let mut table: HashMap<String, Vec<Variance>> = HashMap::new();
        let mut dependents: HashMap<String, HashSet<String>> = HashMap::new();
        let mut worklist: Vec<String> = Vec::new();
        let mut in_queue: HashSet<String> = HashSet::new();

        for (qname, def) in &self.scopes.canonical_type_defs {
            let param_count = match def {
                TypeDef::Adt(adt) => adt.param_count,
                TypeDef::Record(rec) => rec.param_count,
                TypeDef::Alias { param_count, .. } | TypeDef::Contract { param_count, .. } => {
                    *param_count
                }
            };
            steps = steps.saturating_add(1usize.saturating_add(param_count));
            if steps > MAX_UNIFY_STEPS {
                self.limits.unify_steps = steps;
                return Err(());
            }
            table.insert(qname.clone(), vec![Variance::Bivariant; param_count]);
            if in_queue.insert(qname.clone()) {
                worklist.push(qname.clone());
            }
        }

        for (qname, def) in &self.scopes.canonical_type_defs {
            steps = steps.saturating_add(1);
            if steps > MAX_UNIFY_STEPS {
                self.limits.unify_steps = steps;
                return Err(());
            }
            let dep_res = match def {
                TypeDef::Adt(adt) => {
                    let mut res = Ok(());
                    for payload in adt.constructors.values().flatten() {
                        if self
                            .collect_portable_type_deps(payload, qname, &mut dependents, 0, &mut steps)
                            .is_err()
                        {
                            res = Err(());
                            break;
                        }
                    }
                    res
                }
                TypeDef::Alias { target, .. } => {
                    self.collect_portable_type_deps(target, qname, &mut dependents, 0, &mut steps)
                }
                TypeDef::Contract { base, .. } => {
                    self.collect_portable_type_deps(base, qname, &mut dependents, 0, &mut steps)
                }
                TypeDef::Record(rec) => {
                    let mut res = Ok(());
                    for (_, fte) in &rec.fields {
                        if self
                            .collect_portable_type_deps(fte, qname, &mut dependents, 0, &mut steps)
                            .is_err()
                        {
                            res = Err(());
                            break;
                        }
                    }
                    res
                }
            };
            if dep_res.is_err() {
                self.limits.unify_steps = steps;
                return Err(());
            }
        }

        let run_worklist = |this: &Self,
                            table: &mut HashMap<String, Vec<Variance>>,
                            dependents: &HashMap<String, HashSet<String>>,
                            worklist: &mut Vec<String>,
                            in_queue: &mut HashSet<String>,
                            steps: &mut usize,
                            preserve_existing: bool|
         -> Result<(), ()> {
            while let Some(qname) = worklist.pop() {
                in_queue.remove(&qname);
                let Some(def) = this.scopes.canonical_type_defs.get(&qname) else {
                    *steps = steps.saturating_add(1);
                    if *steps > MAX_UNIFY_STEPS {
                        return Err(());
                    }
                    continue;
                };
                let param_count = match def {
                    TypeDef::Adt(adt) => adt.param_count,
                    TypeDef::Record(rec) => rec.param_count,
                    TypeDef::Alias { param_count, .. } | TypeDef::Contract { param_count, .. } => {
                        *param_count
                    }
                };
                *steps = steps.saturating_add(1usize.saturating_add(param_count));
                if *steps > MAX_UNIFY_STEPS {
                    return Err(());
                }
                let mut v = if preserve_existing {
                    table
                        .get(&qname)
                        .cloned()
                        .unwrap_or_else(|| vec![Variance::Bivariant; param_count])
                } else {
                    vec![Variance::Bivariant; param_count]
                };
                match def {
                    TypeDef::Adt(adt) => {
                        for payload in adt.constructors.values().flatten() {
                            this.collect_portable_type_expr_variance(
                                payload,
                                Variance::Covariant,
                                table,
                                &mut v,
                                0,
                                steps,
                            )?;
                        }
                    }
                    TypeDef::Alias { target, .. } => {
                        this.collect_portable_type_expr_variance(
                            target,
                            Variance::Covariant,
                            table,
                            &mut v,
                            0,
                            steps,
                        )?;
                    }
                    TypeDef::Contract { base, .. } => {
                        this.collect_portable_type_expr_variance(
                            base,
                            Variance::Covariant,
                            table,
                            &mut v,
                            0,
                            steps,
                        )?;
                    }
                    TypeDef::Record(rec) => {
                        for (_, fte) in &rec.fields {
                            this.collect_portable_type_expr_variance(
                                fte,
                                Variance::Covariant,
                                table,
                                &mut v,
                                0,
                                steps,
                            )?;
                        }
                    }
                }
                if table.get(&qname) != Some(&v) {
                    table.insert(qname.clone(), v);
                    if let Some(callers) = dependents.get(&qname) {
                        for caller in callers {
                            if in_queue.insert(caller.clone()) {
                                worklist.push(caller.clone());
                            }
                        }
                    }
                }
            }
            Ok(())
        };

        if run_worklist(
            self,
            &mut table,
            &dependents,
            &mut worklist,
            &mut in_queue,
            &mut steps,
            false,
        )
        .is_err()
        {
            self.limits.unify_steps = steps;
            return Err(());
        }
        // Normalize any remaining `Variance::Bivariant` parameters (phantom or
        // unused type arguments) to `Variance::Invariant` after fixed-point
        // convergence so phantom tokens and capabilities cannot coerce across
        // unrelated type arguments, then re-propagate those changes to all
        // dependent wrapper types under the same step budget.
        let mut changed_qnames: Vec<String> = Vec::new();
        for (qname, vars) in table.iter_mut() {
            steps = steps.saturating_add(1usize.saturating_add(vars.len()));
            if steps > MAX_UNIFY_STEPS {
                self.limits.unify_steps = steps;
                return Err(());
            }
            let mut changed = false;
            for v in vars.iter_mut() {
                if *v == Variance::Bivariant {
                    *v = Variance::Invariant;
                    changed = true;
                }
            }
            if changed {
                changed_qnames.push(qname.clone());
            }
        }
        for qname in changed_qnames {
            if let Some(callers) = dependents.get(&qname) {
                for caller in callers {
                    if in_queue.insert(caller.clone()) {
                        worklist.push(caller.clone());
                    }
                }
            }
        }
        if !worklist.is_empty()
            && run_worklist(
                self,
                &mut table,
                &dependents,
                &mut worklist,
                &mut in_queue,
                &mut steps,
                true,
            )
            .is_err()
        {
            self.limits.unify_steps = steps;
            return Err(());
        }
        self.limits.unify_steps = steps;
        let arc = Arc::new(table);
        self.scopes.variance_cache = Some((self.scopes.variance_epoch, Arc::clone(&arc)));
        Ok(arc)
    }

    /// Borrows parameter variances directly from an already-populated cache
    /// without cloning `Vec<Variance>` (used by read-only overlap and polarity
    /// walkers after `ensure_variance_table`).
    pub(in crate::compiler::unify) fn adt_param_variances_cached_ref(
        &self,
        adt_name: &str,
    ) -> Option<&[Variance]> {
        let (epoch, ref cached) = self.scopes.variance_cache.as_ref()?;
        if *epoch != self.scopes.variance_epoch {
            return None;
        }
        if let Some(v) = cached.get(adt_name) {
            return Some(v.as_slice());
        }
        if let Some(def) = self.lookup_canonical_type_def(adt_name) {
            if let Some(v) = cached.get(def.qualified_name()) {
                return Some(v.as_slice());
            }
        }
        None
    }

    /// Reads parameter variances from an already-populated cache without
    /// mutating `self` (used by read-only polarity walkers after
    /// `ensure_variance_table`).
    pub(in crate::compiler::unify) fn adt_param_variances_cached(
        &self,
        adt_name: &str,
    ) -> Vec<Variance> {
        self.adt_param_variances_cached_ref(adt_name)
            .map(<[Variance]>::to_vec)
            .unwrap_or_default()
    }

    /// Computes exact parameter variance (`Covariant`, `Contravariant`, or
    /// `Invariant`) for declared type `adt_name` via the cached bounded least
    /// fixed-point over all types in scope, normalizing any remaining
    /// `Bivariant` (phantom/unused) parameters to `Invariant` and
    /// re-propagating through dependent wrappers.
    ///
    /// Prevents the textbook soundness hole where `type Sink a = | Sink (a -> Int)`
    /// would falsely treat `Sink Int` as a subtype of `Sink (Int | String)`.
    pub(in crate::compiler::unify) fn adt_param_variances(
        &mut self,
        adt_name: &str,
    ) -> Result<Vec<Variance>, ()> {
        let table = self.ensure_variance_table()?;
        if let Some(v) = table.get(adt_name) {
            return Ok(v.clone());
        }
        if let Some(def) = self.lookup_canonical_type_def(adt_name) {
            if let Some(v) = table.get(def.qualified_name()) {
                return Ok(v.clone());
            }
        }
        Ok(Vec::new())
    }

    fn collect_portable_type_deps(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        caller_qname: &str,
        dependents: &mut HashMap<String, HashSet<String>>,
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), ()> {
        use crate::compiler::interface::PortableTypeExpr;
        *steps = steps.saturating_add(1);
        if *steps > MAX_UNIFY_STEPS {
            return Err(());
        }
        if depth > 64 {
            return Ok(());
        }
        match te {
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_)
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Var(_) => Ok(()),
            PortableTypeExpr::Constrained {
                constraints: _,
                has_fields,
                ty,
            } => {
                for hf in has_fields {
                    for (_, fty) in &hf.fields {
                        self.collect_portable_type_deps(
                            fty,
                            caller_qname,
                            dependents,
                            depth + 1,
                            steps,
                        )?;
                    }
                }
                self.collect_portable_type_deps(ty, caller_qname, dependents, depth + 1, steps)
            }
            PortableTypeExpr::Neg(ty) | PortableTypeExpr::List(ty) => {
                self.collect_portable_type_deps(ty, caller_qname, dependents, depth + 1, steps)
            }
            PortableTypeExpr::Tuple(elems)
            | PortableTypeExpr::Union(elems)
            | PortableTypeExpr::Intersection(elems) => {
                for e in elems {
                    self.collect_portable_type_deps(e, caller_qname, dependents, depth + 1, steps)?;
                }
                Ok(())
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.collect_portable_type_deps(
                        fty,
                        caller_qname,
                        dependents,
                        depth + 1,
                        steps,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.collect_portable_type_deps(arg, caller_qname, dependents, depth + 1, steps)?;
                self.collect_portable_type_deps(ret, caller_qname, dependents, depth + 1, steps)
            }
            PortableTypeExpr::Named(name, args) => {
                if let Some(def) = self.scopes.canonical_type_defs.get(name) {
                    // Include self-dependency edges so self-recursive types with
                    // non-trivial parameter occurrences (e.g., `Bad (a -> Int)` or
                    // `Swap b a`) re-enqueue until fixed-point convergence.
                    let callee = def.qualified_name();
                    dependents
                        .entry(callee.to_string())
                        .or_default()
                        .insert(caller_qname.to_string());
                }
                for arg in args {
                    self.collect_portable_type_deps(
                        arg,
                        caller_qname,
                        dependents,
                        depth + 1,
                        steps,
                    )?;
                }
                Ok(())
            }
        }
    }

    fn collect_portable_type_expr_variance(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        polarity: Variance,
        table: &HashMap<String, Vec<Variance>>,
        out: &mut [Variance],
        depth: usize,
        steps: &mut usize,
    ) -> Result<(), ()> {
        use crate::compiler::interface::PortableTypeExpr;
        *steps = steps.saturating_add(1);
        if *steps > MAX_UNIFY_STEPS {
            return Err(());
        }
        if depth > 32 {
            for slot in out.iter_mut() {
                *slot = Variance::Invariant;
            }
            return Ok(());
        }
        match te {
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_)
            | PortableTypeExpr::Wildcard => Ok(()),
            PortableTypeExpr::Var(idx) => {
                if let Some(slot) = out.get_mut(*idx as usize) {
                    *slot = slot.join(polarity);
                }
                Ok(())
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    for &vidx in &c.type_vars {
                        if let Some(slot) = out.get_mut(vidx as usize) {
                            *slot = Variance::Invariant;
                        }
                    }
                }
                for hf in has_fields {
                    if let Some(slot) = out.get_mut(hf.var as usize) {
                        *slot = Variance::Invariant;
                    }
                    for (_, fty) in &hf.fields {
                        self.collect_portable_type_expr_variance(
                            fty,
                            Variance::Invariant,
                            table,
                            out,
                            depth + 1,
                            steps,
                        )?;
                    }
                }
                self.collect_portable_type_expr_variance(ty, polarity, table, out, depth + 1, steps)
            }
            PortableTypeExpr::Neg(inner) => self.collect_portable_type_expr_variance(
                inner,
                polarity.flip(),
                table,
                out,
                depth + 1,
                steps,
            ),
            PortableTypeExpr::Tuple(elems)
            | PortableTypeExpr::Union(elems)
            | PortableTypeExpr::Intersection(elems) => {
                for e in elems {
                    self.collect_portable_type_expr_variance(
                        e,
                        polarity,
                        table,
                        out,
                        depth + 1,
                        steps,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::List(inner) => self.collect_portable_type_expr_variance(
                inner,
                polarity,
                table,
                out,
                depth + 1,
                steps,
            ),
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.collect_portable_type_expr_variance(
                        fty,
                        polarity,
                        table,
                        out,
                        depth + 1,
                        steps,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.collect_portable_type_expr_variance(
                    arg,
                    polarity.flip(),
                    table,
                    out,
                    depth + 1,
                    steps,
                )?;
                self.collect_portable_type_expr_variance(
                    ret,
                    polarity,
                    table,
                    out,
                    depth + 1,
                    steps,
                )
            }
            PortableTypeExpr::Named(name, args) => match self
                .scopes
                .canonical_type_defs
                .get(name)
            {
                Some(def) => {
                    if let Some(vars) = table
                        .get(def.qualified_name())
                        .filter(|vars| vars.len() == args.len())
                    {
                        for (arg, &v) in args.iter().zip(vars.iter()) {
                            let composed = Variance::compose(polarity, v);
                            if composed != Variance::Bivariant {
                                self.collect_portable_type_expr_variance(
                                    arg,
                                    composed,
                                    table,
                                    out,
                                    depth + 1,
                                    steps,
                                )?;
                            }
                        }
                    } else {
                        for arg in args {
                            self.collect_portable_type_expr_variance(
                                arg,
                                Variance::Invariant,
                                table,
                                out,
                                depth + 1,
                                steps,
                            )?;
                        }
                    }
                    Ok(())
                }
                None => {
                    // Only built-in immutable `Set a` and `Map k v` (not stored in
                    // `canonical_type_defs`) are covariant in their parameters,
                    // matching `check_subtype`. Every unknown or out-of-scope
                    // nominal type fails closed to `Variance::Invariant`.
                    let arg_var = match (name.as_str(), args.len()) {
                        ("Set", 1) | ("Map", 2) => polarity,
                        _ => Variance::Invariant,
                    };
                    for arg in args {
                        self.collect_portable_type_expr_variance(
                            arg,
                            arg_var,
                            table,
                            out,
                            depth + 1,
                            steps,
                        )?;
                    }
                    Ok(())
                }
            },
        }
    }
}

#[cfg(test)]
mod r22_r23_subtype_metering_tests {
    use super::*;
    use crate::common::Source;

    #[test]
    fn shared_long_labels_meter_unify_steps_in_record_and_variant_subtyping() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let long_label = "f".repeat(64 * 100);
        let mut fields = BTreeMap::new();
        fields.insert(long_label, Ty::Int);
        let row = FieldRow::from_fields(fields, None);

        let meta = crate::compiler::hoist::HoistMeta::default();

        // 1. Shared record field labels are strictly metered.
        let mut u_rec = Unifier::new(&meta);
        let before = u_rec.limits.unify_steps;
        u_rec
            .check_subtype_record_record(&row, &row, &span)
            .expect("single check fits within MAX_UNIFY_STEPS");
        let rec_delta = u_rec.limits.unify_steps - before;
        assert!(
            rec_delta >= 190,
            "expected shared long record label to charge string-weighted steps, got delta {}",
            rec_delta
        );

        let mut u_rec_exhaust = Unifier::new(&meta);
        let mut hit_rec_limit = false;
        for _ in 0..(MAX_UNIFY_STEPS / rec_delta + 5) {
            if u_rec_exhaust
                .check_subtype_record_record(&row, &row, &span)
                .is_err()
            {
                hit_rec_limit = true;
                break;
            }
        }
        assert!(
            hit_rec_limit,
            "repeated shared-label record subtyping must trip MAX_UNIFY_STEPS"
        );

        // 2. Shared variant tag labels are strictly metered.
        let mut u_var = Unifier::new(&meta);
        let before_v = u_var.limits.unify_steps;
        u_var
            .check_subtype_variant_variant(&row, &row, &span)
            .expect("single variant check fits within MAX_UNIFY_STEPS");
        let var_delta = u_var.limits.unify_steps - before_v;
        assert!(
            var_delta >= 190,
            "expected shared long variant tag to charge string-weighted steps, got delta {}",
            var_delta
        );

        let mut u_var_exhaust = Unifier::new(&meta);
        let mut hit_var_limit = false;
        for _ in 0..(MAX_UNIFY_STEPS / var_delta + 5) {
            if u_var_exhaust
                .check_subtype_variant_variant(&row, &row, &span)
                .is_err()
            {
                hit_var_limit = true;
                break;
            }
        }
        assert!(
            hit_var_limit,
            "repeated shared-label variant subtyping must trip MAX_UNIFY_STEPS"
        );
    }

    #[test]
    fn r1_a_l1_short_labels_meter_field_counts_in_record_and_variant_subtyping() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let mut fields = BTreeMap::new();
        for i in 0..100usize {
            fields.insert(format!("f{}", i), Ty::Int);
        }
        let row = FieldRow::from_fields(fields, None);
        let meta = crate::compiler::hoist::HoistMeta::default();

        let mut u_rec = Unifier::new(&meta);
        let before_rec = u_rec.limits.unify_steps;
        u_rec
            .check_subtype_record_record(&row, &row, &span)
            .expect("100-field record subtype fits within MAX_UNIFY_STEPS");
        assert!(
            u_rec.limits.unify_steps - before_rec >= 200,
            "expected record subtyping to charge f1.len() + f2.len() steps"
        );

        let mut u_var = Unifier::new(&meta);
        let before_var = u_var.limits.unify_steps;
        u_var
            .check_subtype_variant_variant(&row, &row, &span)
            .expect("100-tag variant subtype fits within MAX_UNIFY_STEPS");
        assert!(
            u_var.limits.unify_steps - before_var >= 200,
            "expected variant subtyping to charge f1.len() + f2.len() steps"
        );
    }

    #[test]
    fn w12a_singleton_eq_charges_str_cost_in_subtype_and_unify() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = crate::compiler::hoist::HoistMeta::default();

        // Two distinct allocations with identical long content force byte comparison.
        let s1 = Ty::singleton_str("s".repeat(64 * 120));
        let s2 = Ty::singleton_str("s".repeat(64 * 120));
        let k1 = Ty::singleton_keyword("k".repeat(64 * 120));
        let k2 = Ty::singleton_keyword("k".repeat(64 * 120));

        // 1. `check_subtype` charges `str_cost` on direct singleton equality.
        let mut u_sub = Unifier::new(&meta);
        let before_sub = u_sub.limits.unify_steps;
        u_sub
            .check_subtype(&s1, &s2, &span)
            .expect("equal long string singletons fit within MAX_UNIFY_STEPS");
        assert!(
            u_sub.limits.unify_steps - before_sub >= 110,
            "check_subtype must charge str_cost on direct string singleton equality, got {}",
            u_sub.limits.unify_steps - before_sub
        );
        let before_kw = u_sub.limits.unify_steps;
        u_sub
            .check_subtype(&k1, &k2, &span)
            .expect("equal long keyword singletons fit within MAX_UNIFY_STEPS");
        assert!(
            u_sub.limits.unify_steps - before_kw >= 110,
            "check_subtype must charge str_cost on direct keyword singleton equality"
        );

        let mut u_sub_near = Unifier::new(&meta);
        u_sub_near.limits.unify_steps = MAX_UNIFY_STEPS - 20;
        let sub_err = u_sub_near
            .check_subtype(&s1, &s2, &span)
            .expect_err("check_subtype on long string singletons near limit must fail closed");
        assert!(sub_err.reason().contains("complexity limit"));

        // 2. `unify` (`unify_inner`) also charges `str_cost` on direct singleton equality.
        let mut u_uni = Unifier::new(&meta);
        let before_uni = u_uni.limits.unify_steps;
        u_uni
            .unify(&s1, &s2, &span)
            .expect("unifying equal long string singletons fits within MAX_UNIFY_STEPS");
        assert!(
            u_uni.limits.unify_steps - before_uni >= 110,
            "unify_inner must charge str_cost on direct string singleton equality, got {}",
            u_uni.limits.unify_steps - before_uni
        );

        let mut u_uni_near = Unifier::new(&meta);
        u_uni_near.limits.unify_steps = MAX_UNIFY_STEPS - 20;
        let uni_err = u_uni_near
            .unify(&k1, &k2, &span)
            .expect_err("unify on long keyword singletons near limit must fail closed");
        assert!(uni_err.reason().contains("complexity limit"));

        // 3. Different-length singletons reject in O(1) without scanning bytes.
        let short_s = Ty::singleton_str("short");
        let mut u_diff = Unifier::new(&meta);
        let before_diff = u_diff.limits.unify_steps;
        assert!(u_diff.unify(&s1, &short_s, &span).is_err());
        assert!(
            u_diff.limits.unify_steps - before_diff < 10,
            "mismatched-length singleton comparison must stay O(1)"
        );
    }

    #[test]
    fn w12a_right_intersection_and_inter_inter_meter_per_pair_dag_cost() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = crate::compiler::hoist::HoistMeta::default();

        // Build a nontrivial tuple type with ~80 nodes.
        let inner = Ty::Tuple(vec![Ty::Int; 16]);
        let big = Ty::Tuple(vec![inner.clone(), inner.clone(), inner.clone(), inner]);

        // 1. Right-intersection `(lhs, Ty::Intersection([r1, r2]))` meters per-pair DAG cost.
        let rhs_inter = Ty::Intersection(vec![big.clone(), big.clone()]);
        let mut u_rhs = Unifier::new(&meta);
        let before_rhs = u_rhs.limits.unify_steps;
        u_rhs
            .check_subtype(&big, &rhs_inter, &span)
            .expect("right-intersection check within budget must succeed");
        assert!(
            u_rhs.limits.unify_steps - before_rhs >= 200,
            "right-intersection must charge per-pair DAG cost, got {}",
            u_rhs.limits.unify_steps - before_rhs
        );

        let mut u_rhs_near = Unifier::new(&meta);
        u_rhs_near.limits.unify_steps = MAX_UNIFY_STEPS - 15;
        let rhs_err = u_rhs_near
            .check_subtype(&big, &rhs_inter, &span)
            .expect_err("right-intersection near MAX_UNIFY_STEPS must fail closed");
        assert!(rhs_err.reason().contains("complexity limit"));

        // 2. Intersection-intersection `(Ty::Intersection, Ty::Intersection)` meters per-pair DAG cost.
        let lhs_inter = Ty::Intersection(vec![
            Ty::Named("OpaqueLeft".to_string(), vec![big.clone()]),
            big.clone(),
        ]);
        let mut u_ii = Unifier::new(&meta);
        let before_ii = u_ii.limits.unify_steps;
        u_ii
            .check_subtype(&lhs_inter, &rhs_inter, &span)
            .expect("inter-inter check within budget must succeed");
        assert!(
            u_ii.limits.unify_steps - before_ii >= 200,
            "check_subtype_inter_inter must charge per-pair DAG cost, got {}",
            u_ii.limits.unify_steps - before_ii
        );

        let mut u_ii_near = Unifier::new(&meta);
        u_ii_near.limits.unify_steps = MAX_UNIFY_STEPS - 15;
        let ii_err = u_ii_near
            .check_subtype(&lhs_inter, &rhs_inter, &span)
            .expect_err("check_subtype_inter_inter near MAX_UNIFY_STEPS must fail closed");
        assert!(ii_err.reason().contains("complexity limit"));
    }

    #[test]
    fn w12a_box_mono_ty_caps_skolem_name_length_and_charges_str_cost() {
        let meta = crate::compiler::hoist::HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Short skolem (<= 256 bytes) stays unboxed.
        let short_sk = Ty::Skolem(1, "alpha".to_string());
        let boxed_short = u.box_mono_ty(short_sk.clone());
        assert_eq!(boxed_short, short_sk);

        // Long skolem (> 256 bytes) is boxed behind a `Ty::Var` link and charges `str_cost`.
        let long_name = "s".repeat(64 * 20);
        let before = u.limits.unify_steps;
        let boxed_long = u.box_mono_ty(Ty::Skolem(2, long_name.clone()));
        assert!(
            matches!(boxed_long, Ty::Var(_)),
            "long Ty::Skolem (>256 bytes) must be boxed behind Ty::Var, got {:?}",
            boxed_long
        );
        assert!(
            u.limits.unify_steps - before >= 18,
            "box_mono_ty must charge str_cost for long Ty::Skolem, got {}",
            u.limits.unify_steps - before
        );
        assert_eq!(u.prune_ty_ref(&boxed_long), &Ty::Skolem(2, long_name));
    }

    #[test]
    fn w13a2_r4_b_l1_ty_pred_outcome_bounds_neg_container_steps_by_ctx_budget() {
        let meta = crate::compiler::hoist::HoistMeta::default();
        let u = Unifier::new(&meta);

        // Build a nested negated container union whose classification consumes many steps.
        let mut big_inner = Ty::Union(vec![Ty::Int; 16]);
        for _ in 0..4 {
            big_inner = Ty::Union(vec![big_inner.clone(), big_inner]);
        }

        // 1. Direct `Ty::Neg` caps `classify_negated_member_for_container` by `ctx.budget`
        //    and debits the spent steps from `ctx.budget` immediately.
        let neg_ty = Ty::Neg(Box::new(big_inner.clone()));
        let mut ctx_neg = RepWalkCtx::with_budget(12);
        let outcome_neg = u.ty_pred_outcome_inner(&neg_ty, TypePred::List, 0, &mut ctx_neg);
        assert_eq!(outcome_neg, (true, true));
        assert_eq!(
            ctx_neg.budget, 0,
            "Ty::Neg container check must debit ctx.budget down to 0 without step amplification"
        );

        // 2. `Ty::Intersection` with multiple `Ty::Neg` members and a union of such
        //    intersections must never refresh a separate `NEG_CONTAINER_STEP_LIMIT`
        //    per node once `ctx.budget` is exhausted.
        let inter_ty = Ty::Intersection(vec![
            Ty::Neg(Box::new(big_inner.clone())),
            Ty::Neg(Box::new(big_inner.clone())),
            Ty::Neg(Box::new(big_inner.clone())),
        ]);
        let union_of_inters = Ty::Union(vec![inter_ty; 8]);
        let mut ctx_inter = RepWalkCtx::with_budget(20);
        let outcome_inter =
            u.ty_pred_outcome_inner(&union_of_inters, TypePred::List, 0, &mut ctx_inter);
        assert_eq!(outcome_inter, (true, true));
        assert_eq!(
            ctx_inter.budget, 0,
            "Ty::Intersection container checks must share and debit ctx.budget"
        );

        // 3. Positive control: with sufficient budget, `not List[not Never]` still
        //    disproves `is-list` cleanly and debits the small step count from `ctx.budget`.
        let neg_full_list = Ty::Neg(Box::new(Ty::List(Box::new(Ty::Neg(Box::new(Ty::Never))))));
        let mut ctx_ok = RepWalkCtx::with_budget(64);
        let outcome_ok = u.ty_pred_outcome_inner(&neg_full_list, TypePred::List, 0, &mut ctx_ok);
        assert_eq!(outcome_ok, (false, true));
        assert!(
            ctx_ok.budget < 63,
            "successful container negation check must debit ctx.budget, remaining {}",
            ctx_ok.budget
        );
    }
}
