//! Shared `#![no_std]`-compatible DAG and structural traversal primitives for
//! [`Ty`] and [`PortableTypeExpr`] across `compiler/unify/`.
//!
//! All walkers use explicit worklists so deep types never overflow the Rust
//! call stack, memoize visited unification type and row variables to avoid
//! exponential blowup on shared DAGs, and support caller-controlled depth,
//! step-budget, and fail-closed/fail-open limit policies.

use core::ops::ControlFlow;

use crate::{
    common::{EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Ty, TyVarId},
    compat::*,
    compiler::interface::PortableTypeExpr,
};

use super::{InferArena, MAX_TY_WALK_DEPTH, RowVarState, TyVarState, Unifier};

/// Events yielded by [`visit_ty_structural`] (without dereferencing the
/// unification arena).
pub(super) enum StructuralEvent<'a> {
    Ty(&'a Ty),
    FieldRowVar(RowVarId),
    EffectRowVar(RowVarId),
}

/// Visits every structural [`Ty`] node, [`FieldRow::Var`], and
/// [`EffectRow::Var`] reachable from `root` without dereferencing unification
/// variables, returning `Some(r)` on the first [`ControlFlow::Break`] or `None`
/// when traversal finishes.
///
/// When `budget` is `Some(max_steps)`, each popped `Ty` node and each
/// `FieldRow::Extend` step consumes one unit, and slice lengths exceeding the
/// remaining budget immediately invoke `on_exhausted`.
pub(super) fn visit_ty_structural<'a, R>(
    root: &'a Ty,
    mut budget: Option<usize>,
    mut on_exhausted: impl FnMut() -> ControlFlow<R>,
    mut visit: impl FnMut(StructuralEvent<'a>) -> ControlFlow<R>,
) -> Option<R> {
    let mut stack: Vec<&'a Ty> = vec![root];
    while let Some(cur) = stack.pop() {
        if let Some(ref mut b) = budget {
            if *b == 0 {
                if let ControlFlow::Break(r) = on_exhausted() {
                    return Some(r);
                }
                continue;
            }
            *b -= 1;
        }
        if let ControlFlow::Break(r) = visit(StructuralEvent::Ty(cur)) {
            return Some(r);
        }
        match cur {
            Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(e),
            Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => {
                stack.push(k);
                stack.push(v);
            }
            Ty::Tuple(xs) | Ty::Named(_, xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                if budget.is_some_and(|b| xs.len() > b) {
                    if let ControlFlow::Break(r) = on_exhausted() {
                        return Some(r);
                    }
                    continue;
                }
                stack.extend(xs.iter());
            }
            Ty::Function { arg, ret, effect } => {
                stack.push(arg);
                stack.push(ret);
                let mut er = effect;
                loop {
                    match er {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tail, .. } => {
                            if let Some(ref mut b) = budget {
                                if *b == 0 {
                                    if let ControlFlow::Break(r) = on_exhausted() {
                                        return Some(r);
                                    }
                                    break;
                                }
                                *b -= 1;
                            }
                            er = tail;
                        }
                        EffectRow::Var(rv) => {
                            if let ControlFlow::Break(r) = visit(StructuralEvent::EffectRowVar(*rv))
                            {
                                return Some(r);
                            }
                            break;
                        }
                    }
                }
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut fr = row;
                loop {
                    match fr {
                        FieldRow::Empty => break,
                        FieldRow::Var(rv) => {
                            if let ControlFlow::Break(r) = visit(StructuralEvent::FieldRowVar(*rv))
                            {
                                return Some(r);
                            }
                            break;
                        }
                        FieldRow::Extend { ty, tail, .. } => {
                            if let Some(ref mut b) = budget {
                                if *b == 0 {
                                    if let ControlFlow::Break(r) = on_exhausted() {
                                        return Some(r);
                                    }
                                    break;
                                }
                                *b -= 1;
                            }
                            stack.push(ty);
                            fr = tail;
                        }
                    }
                }
            }
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex
            | Ty::Never
            | Ty::Singleton(_)
            | Ty::Var(_)
            | Ty::Skolem(_, _) => {}
            _ => unreachable!("unhandled Ty variant in visit_ty_structural"),
        }
    }
    None
}

/// Work item queued onto the explicit [`Ty`] DAG visitor stack.
#[derive(Clone, Copy)]
pub(super) enum TyDagWork<'a> {
    Ty(&'a Ty),
    EffectRow(&'a EffectRow),
    FieldRow(&'a FieldRow),
}

/// Events yielded while traversing a [`Ty`] DAG through an [`InferArena`].
pub(super) enum TyDagEvent<'a> {
    /// Emitted for every popped [`Ty`] node before descending into its children.
    Ty(&'a Ty),
    /// Emitted when following a [`Ty::Var`] link chain terminates at an unbound
    /// or absent arena variable (carrying its optional [`RecordConstraint`]).
    UnboundTyVar(TyVarId, Option<&'a RecordConstraint>),
    /// Emitted when traversing an [`EffectRow`] reaches [`EffectRow::Empty`].
    ClosedEffectRow,
    /// Emitted for each [`EffectRow::Extend`] tag encountered.
    EffectTag(&'a EffectTag),
    /// Emitted when an [`EffectRow::Var`] is not linked via `LinkEffect`.
    EffectRowTail(RowVarId, Option<&'a RowVarState>),
    /// Emitted when a [`FieldRow::Var`] is not linked via `LinkField`.
    FieldRowTail(RowVarId, Option<&'a RowVarState>),
}

/// Reusable memoization tables for multi-root [`Ty`] DAG walks.
#[derive(Default)]
pub(super) struct TyDagVisited {
    pub(super) ty_vars: HashSet<TyVarId>,
    pub(super) row_vars: HashSet<RowVarId>,
}

/// Traversal policy knobs for [`visit_ty_dag_raw`].
#[derive(Clone, Copy)]
pub(super) struct TyDagWalkOpts {
    pub(super) max_depth: Option<usize>,
    pub(super) step_limit: Option<usize>,
    pub(super) bound_stack_by_steps: bool,
    pub(super) follow_record_constraints: bool,
    pub(super) walk_effect_rows: bool,
    pub(super) follow_homogeneous_rows: bool,
}

impl TyDagWalkOpts {
    /// Default depth-bounded DAG walk (`MAX_TY_WALK_DEPTH`), following record
    /// constraints and homogeneous row types without walking effect rows.
    #[inline]
    pub(super) const fn default_depth() -> Self {
        Self {
            max_depth: Some(MAX_TY_WALK_DEPTH),
            step_limit: None,
            bound_stack_by_steps: false,
            follow_record_constraints: true,
            walk_effect_rows: false,
            follow_homogeneous_rows: true,
        }
    }

    /// Step-bounded DAG walk covering `Ty`, `EffectRow`, `FieldRow`, record
    /// constraints, and homogeneous row tails.
    #[inline]
    pub(super) const fn step_bounded(limit: usize) -> Self {
        Self {
            max_depth: None,
            step_limit: Some(limit),
            bound_stack_by_steps: false,
            follow_record_constraints: true,
            walk_effect_rows: true,
            follow_homogeneous_rows: true,
        }
    }

    #[inline]
    pub(super) const fn with_max_depth(mut self, max_depth: Option<usize>) -> Self {
        self.max_depth = max_depth;
        self
    }

    #[inline]
    pub(super) const fn with_bound_stack_by_steps(mut self, bound: bool) -> Self {
        self.bound_stack_by_steps = bound;
        self
    }

    #[inline]
    pub(super) const fn with_record_constraints(mut self, follow: bool) -> Self {
        self.follow_record_constraints = follow;
        self
    }

    #[inline]
    pub(super) const fn with_effect_rows(mut self, walk: bool) -> Self {
        self.walk_effect_rows = walk;
        self
    }

    #[inline]
    pub(super) const fn with_homogeneous_rows(mut self, follow: bool) -> Self {
        self.follow_homogeneous_rows = follow;
        self
    }
}

/// Explicit-stack, DAG-memoized traversal of `Ty`, `EffectRow`, and `FieldRow`
/// work items through `arena`, exposing caller-owned visited sets and step
/// counter.
#[allow(clippy::too_many_arguments)]
pub(super) fn visit_ty_dag_raw<'a, R>(
    arena: &'a InferArena,
    initial: Vec<TyDagWork<'a>>,
    opts: TyDagWalkOpts,
    visited_ty: &mut HashSet<TyVarId>,
    visited_row: &mut HashSet<RowVarId>,
    steps: &mut usize,
    on_limit: impl FnMut() -> ControlFlow<R>,
    visit: impl FnMut(TyDagEvent<'a>) -> ControlFlow<R>,
) -> Option<R> {
    match visit_ty_dag_raw_cf(
        arena,
        initial,
        opts,
        visited_ty,
        visited_row,
        steps,
        on_limit,
        visit,
    ) {
        ControlFlow::Break(r) => Some(r),
        ControlFlow::Continue(()) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_ty_dag_raw_cf<'a, R>(
    arena: &'a InferArena,
    initial: Vec<TyDagWork<'a>>,
    opts: TyDagWalkOpts,
    visited_ty: &mut HashSet<TyVarId>,
    visited_row: &mut HashSet<RowVarId>,
    steps: &mut usize,
    mut on_limit: impl FnMut() -> ControlFlow<R>,
    mut visit: impl FnMut(TyDagEvent<'a>) -> ControlFlow<R>,
) -> ControlFlow<R> {
    let mut stack: Vec<(TyDagWork<'a>, usize)> = initial.into_iter().map(|w| (w, 0)).collect();
    while let Some((item, depth)) = stack.pop() {
        match item {
            TyDagWork::Ty(cur) => {
                if opts.max_depth.is_some_and(|max_d| depth > max_d) {
                    on_limit()?;
                    continue;
                }
                *steps = steps.saturating_add(1);
                if opts.step_limit.is_some_and(|limit| *steps > limit) {
                    on_limit()?;
                    continue;
                }
                visit(TyDagEvent::Ty(cur))?;
                match cur {
                    Ty::Var(start_id) => {
                        let mut cur_id = *start_id;
                        let mut first = true;
                        loop {
                            if !visited_ty.insert(cur_id) {
                                break;
                            }
                            if !first {
                                *steps = steps.saturating_add(1);
                                if opts.step_limit.is_some_and(|limit| *steps > limit) {
                                    on_limit()?;
                                    break;
                                }
                            }
                            first = false;
                            match arena.ty_vars.get(cur_id.0) {
                                Some(TyVarState::Link(Ty::Var(next_id))) => {
                                    cur_id = *next_id;
                                }
                                Some(TyVarState::Link(target)) => {
                                    stack.push((TyDagWork::Ty(target), depth + 1));
                                    break;
                                }
                                Some(TyVarState::Unbound { record, .. }) => {
                                    visit(TyDagEvent::UnboundTyVar(cur_id, record.as_deref()))?;
                                    if opts.follow_record_constraints {
                                        if let Some(rc) = record {
                                            let add_len = rc
                                                .fields
                                                .len()
                                                .saturating_add(usize::from(rc.homogeneous.is_some()));
                                            if opts.bound_stack_by_steps
                                                && opts.step_limit.is_some_and(|limit| {
                                                    steps
                                                        .saturating_add(stack.len())
                                                        .saturating_add(add_len)
                                                        > limit
                                                })
                                            {
                                                if let Some(limit) = opts.step_limit {
                                                    *steps = limit;
                                                }
                                                on_limit()?;
                                                break;
                                            }
                                            for fty in rc.fields.values() {
                                                stack.push((TyDagWork::Ty(fty), depth + 1));
                                            }
                                            if let Some(ref hom) = rc.homogeneous {
                                                stack.push((TyDagWork::Ty(hom), depth + 1));
                                            }
                                        }
                                    }
                                    break;
                                }
                                None => {
                                    visit(TyDagEvent::UnboundTyVar(cur_id, None))?;
                                    break;
                                }
                            }
                        }
                    }
                    Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => {
                        stack.push((TyDagWork::Ty(e), depth + 1));
                    }
                    Ty::Map(k, v) | Ty::EffectHandle { arg: k, ret: v, .. } => {
                        stack.push((TyDagWork::Ty(k), depth + 1));
                        stack.push((TyDagWork::Ty(v), depth + 1));
                    }
                    Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                        if opts.bound_stack_by_steps
                            && opts.step_limit.is_some_and(|limit| {
                                steps.saturating_add(stack.len()).saturating_add(xs.len()) > limit
                            })
                        {
                            if let Some(limit) = opts.step_limit {
                                *steps = limit;
                            }
                            on_limit()?;
                            continue;
                        }
                        for x in xs {
                            stack.push((TyDagWork::Ty(x), depth + 1));
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        stack.push((TyDagWork::Ty(arg), depth + 1));
                        stack.push((TyDagWork::Ty(ret), depth + 1));
                        if opts.walk_effect_rows {
                            stack.push((TyDagWork::EffectRow(effect), depth));
                        }
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        stack.push((TyDagWork::FieldRow(row), depth));
                    }
                    Ty::Unit
                    | Ty::Int
                    | Ty::Float
                    | Ty::Rat
                    | Ty::Bool
                    | Ty::String
                    | Ty::Keyword
                    | Ty::Bytes
                    | Ty::FloatArray
                    | Ty::Regex
                    | Ty::Never
                    | Ty::Singleton(_)
                    | Ty::Skolem(_, _) => {}
                    _ => unreachable!("unhandled Ty variant in visit_ty_dag_raw_cf"),
                }
            }
            TyDagWork::EffectRow(start_er) => {
                let mut er = start_er;
                loop {
                    *steps = steps.saturating_add(1);
                    if opts.step_limit.is_some_and(|limit| *steps > limit) {
                        on_limit()?;
                        break;
                    }
                    match er {
                        EffectRow::Empty => {
                            visit(TyDagEvent::ClosedEffectRow)?;
                            break;
                        }
                        EffectRow::Extend { tag, tail } => {
                            visit(TyDagEvent::EffectTag(tag))?;
                            er = tail;
                        }
                        EffectRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkEffect(next)) => er = next,
                                state => {
                                    visit(TyDagEvent::EffectRowTail(*rv, state))?;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            TyDagWork::FieldRow(start_fr) => {
                let mut fr = start_fr;
                loop {
                    *steps = steps.saturating_add(1);
                    if opts.step_limit.is_some_and(|limit| *steps > limit) {
                        on_limit()?;
                        break;
                    }
                    match fr {
                        FieldRow::Empty => break,
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            if opts.bound_stack_by_steps
                                && opts.step_limit.is_some_and(|limit| {
                                    steps.saturating_add(stack.len()) >= limit
                                })
                            {
                                if let Some(limit) = opts.step_limit {
                                    *steps = limit;
                                }
                                on_limit()?;
                                break;
                            }
                            stack.push((TyDagWork::Ty(fty), depth + 1));
                            fr = tail;
                        }
                        FieldRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkField(next)) => fr = next,
                                state => {
                                    visit(TyDagEvent::FieldRowTail(*rv, state))?;
                                    if opts.follow_homogeneous_rows {
                                        if let Some(RowVarState::UnboundField {
                                            homogeneous: Some(hom),
                                            ..
                                        }) = state
                                        {
                                            stack.push((TyDagWork::Ty(hom), depth + 1));
                                        }
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    ControlFlow::Continue(())
}

/// Control action returned by [`visit_portable_ty`] callbacks.
pub(super) enum PortableVisit<R> {
    Descend,
    SkipChildren,
    Break(R),
}

/// Explicit-stack pre-order traversal of [`PortableTypeExpr`], invoking
/// `visit(node, depth)` before pushing structural children onto the worklist.
pub(super) fn visit_portable_ty<'a, R>(
    root: &'a PortableTypeExpr,
    start_depth: usize,
    include_has_fields: bool,
    mut visit: impl FnMut(&'a PortableTypeExpr, usize) -> PortableVisit<R>,
) -> Option<R> {
    let mut stack: Vec<(&'a PortableTypeExpr, usize)> = vec![(root, start_depth)];
    while let Some((cur, depth)) = stack.pop() {
        match visit(cur, depth) {
            PortableVisit::Break(res) => return Some(res),
            PortableVisit::SkipChildren => continue,
            PortableVisit::Descend => {}
        }
        let next_depth = depth + 1;
        match cur {
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                stack.push((inner, next_depth));
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs)
            | PortableTypeExpr::Named(_, xs) => {
                for x in xs.iter().rev() {
                    stack.push((x, next_depth));
                }
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields.iter().rev() {
                    stack.push((fty, next_depth));
                }
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                stack.push((ret, next_depth));
                stack.push((arg, next_depth));
            }
            PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                stack.push((ty, next_depth));
                if include_has_fields {
                    for hf in has_fields.iter().rev() {
                        for (_, fty) in hf.fields.iter().rev() {
                            stack.push((fty, next_depth));
                        }
                    }
                }
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Var(_)
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => {}
        }
    }
    None
}

impl Unifier {
    /// Traverses the unification DAG rooted at `ty`, returning `Some(r)` on the
    /// first [`ControlFlow::Break`] or `None` when traversal completes.
    pub(super) fn visit_ty_dag<'a, R>(
        &'a self,
        ty: &'a Ty,
        opts: TyDagWalkOpts,
        on_limit: impl FnMut() -> ControlFlow<R>,
        visit: impl FnMut(TyDagEvent<'a>) -> ControlFlow<R>,
    ) -> Option<R> {
        let mut visited = TyDagVisited::default();
        let mut steps = 0usize;
        visit_ty_dag_raw(
            &self.arena,
            vec![TyDagWork::Ty(ty)],
            opts,
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            on_limit,
            visit,
        )
    }

    /// Evaluates a short-circuiting boolean predicate across the unification
    /// DAG rooted at `ty` with explicit fail-closed or fail-open limit
    /// semantics.
    pub(super) fn ty_dag_any(
        &self,
        ty: &Ty,
        opts: TyDagWalkOpts,
        fail_closed_on_limit: bool,
        mut pred: impl FnMut(TyDagEvent<'_>) -> bool,
    ) -> bool {
        self.visit_ty_dag(
            ty,
            opts,
            || {
                if fail_closed_on_limit {
                    ControlFlow::Break(true)
                } else {
                    ControlFlow::Continue(())
                }
            },
            |ev| {
                if pred(ev) {
                    ControlFlow::Break(true)
                } else {
                    ControlFlow::Continue(())
                }
            },
        )
        .unwrap_or(false)
    }
}
