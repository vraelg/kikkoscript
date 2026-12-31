//! Shared string-weighted complexity/cost calculators and budget-debit helpers
//! for the type unifier, declaration resolver, trait engine, and module
//! interface exporter.

use crate::{
    common::{
        EffectRow, EffectTag, FieldRow, RowVarId, Scheme, SingletonTy, Span, Ty, TyVarId,
        ty_node_count_capped,
    },
    compat::*,
    compiler::{
        interface::{PortableEffectRow, PortableTypeExpr},
        syntax::Syntax,
    },
};

use super::{
    ConstraintEffect, DeferredSmartMatch, DeferredTupleIndex, ImplDef, MAX_UNIFY_STEPS,
    RowVarState, TraitDef, TyVarState, TypeDef, Unifier,
};

/// String-weighted complexity cost (`1 + s.len() / 64`) shared across all
/// type, declaration, trait, and module-export budget accounting.
#[inline]
pub(super) fn str_cost(s: &str) -> usize {
    1usize.saturating_add(s.len() / 64)
}

/// Counts string-weighted AST nodes inside `ty` iteratively up to `cap`,
/// delegating directly to [`ty_node_count_capped`].
#[inline]
pub(super) fn ty_cost_capped(ty: &Ty, cap: usize) -> usize {
    ty_node_count_capped(ty, cap)
}

/// Debits `cost` from `budget`, zeroing `budget` and failing closed with
/// `Err(())` if `cost > *budget`.
#[inline]
pub(super) fn debit_budget(budget: &mut usize, cost: usize) -> Result<(), ()> {
    if cost > *budget {
        *budget = 0;
        Err(())
    } else {
        *budget -= cost;
        Ok(())
    }
}

/// Debits `cost` from `budget`, zeroing `budget` and returning a [`Syntax`]
/// diagnostic with `msg` if `cost > *budget`.
#[inline]
pub(super) fn debit_budget_err(
    budget: &mut usize,
    cost: usize,
    msg: &str,
    span: &Span,
) -> Result<(), Syntax> {
    if cost > *budget {
        *budget = 0;
        Err(Syntax::error(msg, span))
    } else {
        *budget -= cost;
        Ok(())
    }
}

/// Adds `cost` to `steps` and fails closed once `*steps > MAX_UNIFY_STEPS`.
#[inline]
pub(super) fn charge_unify_steps(
    steps: &mut usize,
    cost: usize,
    msg: &str,
    span: &Span,
) -> Result<(), Syntax> {
    *steps = steps.saturating_add(cost);
    if *steps > MAX_UNIFY_STEPS {
        Err(Syntax::error(msg, span))
    } else {
        Ok(())
    }
}

/// Computes string-weighted cost of a slice of [`EffectTag`]s capped at `cap`.
pub(super) fn effect_tags_cost_capped(tags: &[EffectTag], cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    for tag in tags {
        cost = cost.saturating_add(str_cost(&tag.name));
        if cost >= cap {
            return cap;
        }
    }
    cost.min(cap)
}

/// Computes string-weighted cost of a [`PortableEffectRow`] (both surface
/// `tags` and any `resolved_tags`) capped at `cap`.
pub(super) fn portable_effect_row_cost_capped(eff: &PortableEffectRow, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 0usize;
    for tag in &eff.tags {
        cost = cost.saturating_add(str_cost(tag));
        if cost >= cap {
            return cap;
        }
    }
    if let Some(ref resolved) = eff.resolved_tags {
        for tag in resolved {
            cost = cost.saturating_add(str_cost(&tag.name));
            if cost >= cap {
                return cap;
            }
        }
    }
    cost.min(cap)
}

/// Computes string-weighted AST cost of a [`PortableTypeExpr`] iteratively up
/// to `cap`, charging every node plus embedded strings and bounding the
/// explicit worklist size by `cap`.
pub(super) fn portable_type_expr_cost_capped(root: &PortableTypeExpr, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 0usize;
    let mut stack: Vec<&PortableTypeExpr> = vec![root];
    while let Some(cur) = stack.pop() {
        cost = cost.saturating_add(1);
        if cost >= cap {
            return cap;
        }
        match cur {
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                stack.push(inner);
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                if cost.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                    return cap;
                }
                stack.extend(xs.iter());
            }
            PortableTypeExpr::Named(name, xs) => {
                cost = cost.saturating_add(name.len() / 64);
                if cost.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                    return cap;
                }
                stack.extend(xs.iter());
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (k, fte) in fields {
                    cost = cost.saturating_add(str_cost(k));
                    if cost.saturating_add(stack.len()) >= cap {
                        return cap;
                    }
                    stack.push(fte);
                }
            }
            PortableTypeExpr::Function { arg, ret, effects } => {
                if let Some(ref eff) = effects {
                    cost = cost.saturating_add(portable_effect_row_cost_capped(
                        eff,
                        cap.saturating_sub(cost),
                    ));
                    if cost >= cap {
                        return cap;
                    }
                }
                stack.push(arg);
                stack.push(ret);
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    cost = cost
                        .saturating_add(1)
                        .saturating_add(str_cost(&c.trait_name))
                        .saturating_add(c.type_vars.len());
                    if cost >= cap {
                        return cap;
                    }
                    if let Some(ref eff) = c.effect {
                        cost = cost.saturating_add(portable_effect_row_cost_capped(
                            eff,
                            cap.saturating_sub(cost),
                        ));
                        if cost >= cap {
                            return cap;
                        }
                    }
                }
                for hf in has_fields {
                    cost = cost.saturating_add(1);
                    if cost >= cap {
                        return cap;
                    }
                    for (k, fte) in &hf.fields {
                        cost = cost.saturating_add(str_cost(k));
                        if cost.saturating_add(stack.len()) >= cap {
                            return cap;
                        }
                        stack.push(fte);
                    }
                }
                stack.push(ty);
            }
            PortableTypeExpr::LitString(s) | PortableTypeExpr::LitKeyword(s) => {
                cost = cost.saturating_add(s.len() / 64);
                if cost >= cap {
                    return cap;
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
            | PortableTypeExpr::LitInt(_) => {}
        }
    }
    cost.min(cap)
}

/// Computes string-weighted AST cost of a record's `(field_name, PortableTypeExpr)` list
/// capped at `cap`, so record-default helpers can pre-charge before cloning `rdef.fields`.
pub(super) fn record_fields_cost_capped(
    fields: &[(String, PortableTypeExpr)],
    cap: usize,
) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    for (fname, fte) in fields {
        cost = cost.saturating_add(str_cost(fname));
        if cost >= cap {
            return cap;
        }
        cost = cost.saturating_add(portable_type_expr_cost_capped(
            fte,
            cap.saturating_sub(cost),
        ));
        if cost >= cap {
            return cap;
        }
    }
    cost.min(cap)
}

/// Computes string-weighted AST cost of an ADT's `(ctor_name, Option<PortableTypeExpr>)` map
/// capped at `cap`, so structural-equality and pattern checks can pre-charge before cloning
/// `adt.constructors`.
pub(super) fn adt_constructors_cost_capped(
    constructors: &BTreeMap<String, Option<PortableTypeExpr>>,
    cap: usize,
) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    for (cname, payload) in constructors {
        cost = cost.saturating_add(str_cost(cname));
        if cost >= cap {
            return cap;
        }
        if let Some(p) = payload {
            cost = cost.saturating_add(portable_type_expr_cost_capped(
                p,
                cap.saturating_sub(cost),
            ));
            if cost >= cap {
                return cap;
            }
        }
    }
    cost.min(cap)
}

/// Computes string-weighted cost of a [`TypeDef`] (plus optional exported
/// constructor index entries `extra_ctors`) capped at `cap`.
pub(super) fn type_def_cost_capped(
    tdef: &TypeDef,
    extra_ctors: &[(String, String)],
    cap: usize,
) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    for (c_name, adt_name) in extra_ctors {
        cost = cost
            .saturating_add(str_cost(c_name))
            .saturating_add(str_cost(adt_name));
        if cost >= cap {
            return cap;
        }
    }
    match tdef {
        TypeDef::Adt(adt) => {
            cost = cost
                .saturating_add(str_cost(&adt.name))
                .saturating_add(str_cost(&adt.qualified_name));
            if cost >= cap {
                return cap;
            }
            for cname in &adt.ctor_order {
                cost = cost.saturating_add(str_cost(cname));
                if cost >= cap {
                    return cap;
                }
            }
            for (cname, payload) in &adt.constructors {
                cost = cost.saturating_add(str_cost(cname));
                if cost >= cap {
                    return cap;
                }
                if let Some(p) = payload {
                    cost = cost.saturating_add(portable_type_expr_cost_capped(
                        p,
                        cap.saturating_sub(cost),
                    ));
                    if cost >= cap {
                        return cap;
                    }
                }
            }
        }
        TypeDef::Record(rec) => {
            cost = cost
                .saturating_add(str_cost(&rec.name))
                .saturating_add(str_cost(&rec.qualified_name));
            if let Some((_, ref cf)) = rec.contract {
                cost = cost.saturating_add(str_cost(cf));
            }
            if cost >= cap {
                return cap;
            }
            for (fname, fte) in &rec.fields {
                cost = cost.saturating_add(str_cost(fname));
                if cost >= cap {
                    return cap;
                }
                cost = cost.saturating_add(portable_type_expr_cost_capped(
                    fte,
                    cap.saturating_sub(cost),
                ));
                if cost >= cap {
                    return cap;
                }
            }
            for (dname, dval) in rec.defaults.iter() {
                cost = cost.saturating_add(str_cost(dname));
                if cost >= cap {
                    return cap;
                }
                cost = cost.saturating_add(dval.cost_capped(cap.saturating_sub(cost)));
                if cost >= cap {
                    return cap;
                }
            }
        }
        TypeDef::Alias {
            name,
            qualified_name,
            target,
            ..
        } => {
            cost = cost
                .saturating_add(str_cost(name))
                .saturating_add(str_cost(qualified_name));
            if cost >= cap {
                return cap;
            }
            cost = cost.saturating_add(portable_type_expr_cost_capped(
                target,
                cap.saturating_sub(cost),
            ));
        }
        TypeDef::Contract {
            name,
            qualified_name,
            base,
            check_field_name,
            ..
        } => {
            cost = cost
                .saturating_add(str_cost(name))
                .saturating_add(str_cost(qualified_name))
                .saturating_add(str_cost(check_field_name));
            if cost >= cap {
                return cap;
            }
            cost = cost.saturating_add(portable_type_expr_cost_capped(
                base,
                cap.saturating_sub(cost),
            ));
        }
    }
    cost.min(cap)
}

/// Computes string-weighted cost of a [`TraitDef`] capped at `cap`.
pub(super) fn trait_def_cost_capped(tdef: &TraitDef, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize.saturating_add(str_cost(&tdef.name));
    if cost >= cap {
        return cap;
    }
    for (mname, sig) in &tdef.methods {
        cost = cost.saturating_add(str_cost(mname));
        if cost >= cap {
            return cap;
        }
        cost = cost.saturating_add(portable_type_expr_cost_capped(
            sig,
            cap.saturating_sub(cost),
        ));
        if cost >= cap {
            return cap;
        }
    }
    cost.min(cap)
}

/// Computes string-weighted cost of an [`ImplDef`] capped at `cap`.
pub(super) fn impl_def_cost_capped(imp: &ImplDef, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize
        .saturating_add(str_cost(&imp.trait_name))
        .saturating_add(str_cost(&imp.dict_field_name))
        .saturating_add(str_cost(&imp.origin.1));
    if cost >= cap {
        return cap;
    }
    for tag in &imp.effect_tags {
        cost = cost.saturating_add(str_cost(&tag.name));
        if cost >= cap {
            return cap;
        }
    }
    for (c_trait, c_vars, c_eff, _) in &imp.constraints {
        cost = cost
            .saturating_add(1)
            .saturating_add(str_cost(c_trait))
            .saturating_add(c_vars.len());
        if cost >= cap {
            return cap;
        }
        if let ConstraintEffect::Concrete(tags) = c_eff {
            for tag in tags {
                cost = cost.saturating_add(str_cost(&tag.name));
                if cost >= cap {
                    return cap;
                }
            }
        }
    }
    cost = cost.saturating_add(ty_cost_capped(
        &imp.target_template,
        cap.saturating_sub(cost),
    ));
    cost.min(cap)
}

/// Computes string-weighted cost of a [`Scheme`] capped at `cap`.
pub(super) fn scheme_cost_capped(sch: &Scheme, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize
        .saturating_add(sch.ty_vars.len())
        .saturating_add(sch.row_vars.len())
        .saturating_add(sch.escape_sink_ty_vars.len())
        .saturating_add(sch.escape_sink_row_vars.len())
        .saturating_add(sch.dynamic_record_rows.len());
    if cost >= cap {
        return cap;
    }
    for bound in &sch.trait_bounds {
        cost = cost
            .saturating_add(1)
            .saturating_add(str_cost(&bound.trait_name))
            .saturating_add(bound.ty_vars.len());
        if cost >= cap {
            return cap;
        }
    }
    for (_, lacks) in &sch.lacks_rows {
        cost = cost.saturating_add(1);
        for field in lacks {
            cost = cost.saturating_add(str_cost(field));
            if cost >= cap {
                return cap;
            }
        }
    }
    cost = cost.saturating_add(ty_cost_capped(&sch.ty, cap.saturating_sub(cost)));
    if cost >= cap {
        return cap;
    }
    for (_, rc) in &sch.record_constraints {
        cost = cost.saturating_add(1);
        if cost >= cap {
            return cap;
        }
        for (k, fty) in &rc.fields {
            cost = cost.saturating_add(str_cost(k));
            if cost >= cap {
                return cap;
            }
            cost = cost.saturating_add(ty_cost_capped(fty, cap.saturating_sub(cost)));
            if cost >= cap {
                return cap;
            }
        }
        if let Some(ref hom) = rc.homogeneous {
            cost = cost.saturating_add(ty_cost_capped(hom, cap.saturating_sub(cost)));
            if cost >= cap {
                return cap;
            }
        }
    }
    for (_, hty) in &sch.homogeneous_rows {
        cost = cost.saturating_add(ty_cost_capped(hty, cap.saturating_sub(cost)));
        if cost >= cap {
            return cap;
        }
    }
    cost.min(cap)
}

/// Computes string-weighted clone/scan cost of a [`DeferredSmartMatch`] capped
/// at `cap`, charging `lhs_ty`, `rhs_ty`, and `eff` tag names.
pub(super) fn smartmatch_cost_capped(sm: &DeferredSmartMatch, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    if cost >= cap {
        return cap;
    }
    cost = cost.saturating_add(ty_cost_capped(&sm.lhs_ty, cap.saturating_sub(cost)));
    if cost >= cap {
        return cap;
    }
    cost = cost.saturating_add(ty_cost_capped(&sm.rhs_ty, cap.saturating_sub(cost)));
    if cost >= cap {
        return cap;
    }
    let mut er = &sm.eff;
    while let EffectRow::Extend { tag, tail } = er {
        cost = cost.saturating_add(str_cost(&tag.name));
        if cost >= cap {
            return cap;
        }
        er = tail;
    }
    cost.min(cap)
}

/// Computes string-weighted clone/scan cost of a [`DeferredTupleIndex`] capped
/// at `cap`, charging `target_ty` and `elem_ty`.
pub(super) fn tuple_index_cost_capped(ti: &DeferredTupleIndex, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 1usize;
    if cost >= cap {
        return cap;
    }
    cost = cost.saturating_add(ty_cost_capped(&ti.target_ty, cap.saturating_sub(cost)));
    if cost >= cap {
        return cap;
    }
    cost = cost.saturating_add(ty_cost_capped(&ti.elem_ty, cap.saturating_sub(cost)));
    cost.min(cap)
}

impl Unifier {
    #[inline]
    pub(super) fn ty_str_cost(s: &str) -> usize {
        str_cost(s)
    }

    #[inline]
    pub(super) fn debit_budget(budget: &mut usize, cost: usize) -> Result<(), ()> {
        debit_budget(budget, cost)
    }

    #[inline]
    pub(super) fn ty_instantiate_cost_capped(ty: &Ty, cap: usize) -> usize {
        ty_cost_capped(ty, cap)
    }

    /// Computes string-weighted expanded tree cost of `ty` iteratively up to
    /// `cap`, following `TyVarState::Link`, `RowVarState::LinkField`,
    /// `RowVarState::LinkEffect`, unbound `RecordConstraint` payloads, and
    /// unbound `RowVarState::UnboundField` homogeneity and lacks constraints.
    /// `Link` chains are traversed without memoization so shared arena DAGs are
    /// billed by their expanded tree size, while unbound record and row
    /// constraint variables are memoized so F-bounded recursive constraints
    /// stay finite without under-billing relative to `visit_ty_dag_raw`.
    pub(in crate::compiler::unify) fn ty_tree_cost_capped(&self, ty: &Ty, cap: usize) -> usize {
        self.ty_cost_walk_capped(ty, cap, false)
    }

    /// Computes string-weighted DAG cost of `ty` iteratively up to `cap`,
    /// memoizing visited `TyVarId` and `RowVarId` nodes (matching
    /// `visit_ty_dag_raw`) while following `Link`, `LinkField`, `LinkEffect`,
    /// unbound `RecordConstraint`, and `UnboundField` homogeneity/lacks
    /// payloads. Use this to meter DAG-memoized walkers (`ty_needs_bidirectional`,
    /// `join_effect_types`) and shallow `prune_ty` clones without penalizing
    /// legitimate `box_mono_ty` DAG sharing.
    pub(in crate::compiler::unify) fn ty_dag_cost_capped(&self, ty: &Ty, cap: usize) -> usize {
        self.ty_cost_walk_capped(ty, cap, true)
    }

    fn ty_cost_walk_capped(&self, ty: &Ty, cap: usize, memoize_links: bool) -> usize {
        if cap == 0 {
            return 0;
        }
        let mut stack: Vec<&Ty> = vec![ty];
        let mut visited_ty: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        let mut cost = 0usize;
        while let Some(cur) = stack.pop() {
            cost = cost.saturating_add(1);
            if cost >= cap {
                return cap;
            }
            match cur {
                Ty::Var(id) => match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Link(target)) => {
                        if !memoize_links || visited_ty.insert(*id) {
                            if cost.saturating_add(stack.len()) >= cap {
                                return cap;
                            }
                            stack.push(target);
                        }
                    }
                    Some(TyVarState::Unbound {
                        record: Some(rc), ..
                    }) => {
                        if visited_ty.insert(*id) {
                            for (k, fty) in &rc.fields {
                                cost = cost.saturating_add(str_cost(k));
                                if cost.saturating_add(stack.len()) >= cap {
                                    return cap;
                                }
                                stack.push(fty);
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                if cost.saturating_add(stack.len()) >= cap {
                                    return cap;
                                }
                                stack.push(hom);
                            }
                        }
                    }
                    Some(TyVarState::Unbound { record: None, .. }) | None => {}
                },
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                    if cost.saturating_add(stack.len()) >= cap {
                        return cap;
                    }
                    stack.push(inner);
                }
                Ty::Map(k, v) => {
                    if cost.saturating_add(stack.len()).saturating_add(2) > cap {
                        return cap;
                    }
                    stack.push(k);
                    stack.push(v);
                }
                Ty::EffectHandle { tag, arg, ret } => {
                    cost = cost.saturating_add(tag.name.len() / 64);
                    if cost.saturating_add(stack.len()).saturating_add(2) > cap {
                        return cap;
                    }
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Function { arg, ret, effect } => {
                    if cost.saturating_add(stack.len()).saturating_add(2) > cap {
                        return cap;
                    }
                    stack.push(arg);
                    stack.push(ret);
                    let mut er = effect;
                    loop {
                        match er {
                            EffectRow::Empty => break,
                            EffectRow::Extend { tag, tail } => {
                                cost = cost.saturating_add(str_cost(&tag.name));
                                if cost.saturating_add(stack.len()) >= cap {
                                    return cap;
                                }
                                er = tail;
                            }
                            EffectRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkEffect(next)) => {
                                    if memoize_links && !visited_row.insert(*rv) {
                                        break;
                                    }
                                    cost = cost.saturating_add(1);
                                    if cost.saturating_add(stack.len()) >= cap {
                                        return cap;
                                    }
                                    er = next;
                                }
                                Some(
                                    RowVarState::UnboundEffect { .. }
                                    | RowVarState::UnboundField { .. }
                                    | RowVarState::SkolemField { .. }
                                    | RowVarState::LinkField(_),
                                )
                                | None => break,
                            },
                        }
                    }
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    if cost.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                        return cap;
                    }
                    stack.extend(xs.iter());
                }
                Ty::Named(name, xs) => {
                    cost = cost.saturating_add(name.len() / 64);
                    if cost.saturating_add(stack.len()).saturating_add(xs.len()) >= cap {
                        return cap;
                    }
                    stack.extend(xs.iter());
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    loop {
                        match r {
                            FieldRow::Empty => break,
                            FieldRow::Extend {
                                label,
                                ty: fty,
                                tail,
                            } => {
                                cost = cost.saturating_add(str_cost(label));
                                if cost.saturating_add(stack.len()) >= cap {
                                    return cap;
                                }
                                stack.push(fty);
                                r = tail;
                            }
                            FieldRow::Var(rv) => match self.arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkField(next)) => {
                                    if memoize_links && !visited_row.insert(*rv) {
                                        break;
                                    }
                                    cost = cost.saturating_add(1);
                                    if cost.saturating_add(stack.len()) >= cap {
                                        return cap;
                                    }
                                    r = next;
                                }
                                Some(RowVarState::UnboundField {
                                    homogeneous,
                                    lacks,
                                    ..
                                }) => {
                                    if visited_row.insert(*rv) {
                                        if homogeneous.is_some() || !lacks.is_empty() {
                                            cost = cost.saturating_add(1);
                                            if cost.saturating_add(stack.len()) >= cap {
                                                return cap;
                                            }
                                        }
                                        for field in lacks {
                                            cost = cost.saturating_add(str_cost(field));
                                            if cost.saturating_add(stack.len()) >= cap {
                                                return cap;
                                            }
                                        }
                                        if let Some(ref hom) = homogeneous {
                                            if cost.saturating_add(stack.len()) >= cap {
                                                return cap;
                                            }
                                            stack.push(hom);
                                        }
                                    }
                                    break;
                                }
                                Some(RowVarState::SkolemField { name, .. }) => {
                                    cost = cost.saturating_add(name.len() / 64);
                                    if cost.saturating_add(stack.len()) >= cap {
                                        return cap;
                                    }
                                    break;
                                }
                                Some(
                                    RowVarState::UnboundEffect { .. }
                                    | RowVarState::LinkEffect(_),
                                )
                                | None => break,
                            },
                        }
                    }
                }
                Ty::Singleton(SingletonTy::String(s) | SingletonTy::Keyword(s)) => {
                    cost = cost.saturating_add(s.len() / 64);
                    if cost >= cap {
                        return cap;
                    }
                }
                Ty::Skolem(_, name) => {
                    cost = cost.saturating_add(name.len() / 64);
                    if cost >= cap {
                        return cap;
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
                | Ty::Singleton(SingletonTy::Bool(_) | SingletonTy::Int(_))
                | _ => {}
            }
        }
        cost.min(cap)
    }

    #[inline]
    pub(super) fn debit_resolve_type_budget(
        budget: &mut usize,
        cost: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        debit_budget_err(
            budget,
            cost,
            "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
            span,
        )
    }

    #[inline]
    pub(super) fn debit_export_budget(
        budget: &mut usize,
        cost: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        debit_budget_err(
            budget,
            cost,
            "Module interface export exceeded complexity limit (possible exponential nested module re-export DAG)",
            span,
        )
    }

    #[inline]
    pub(in crate::compiler::unify) fn charge_ty_str_unify_steps(
        &mut self,
        s: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        let extra = str_cost(s).saturating_sub(1);
        if extra > 0 {
            charge_unify_steps(
                &mut self.limits.unify_steps,
                extra,
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            )?;
        }
        Ok(())
    }

    /// Compares two [`SingletonTy`] values for equality, charging string-weighted
    /// unification steps strictly before scanning non-pointer-equal string or
    /// keyword payloads.
    #[inline]
    pub(in crate::compiler::unify) fn singleton_eq_metered(
        &mut self,
        s1: &SingletonTy,
        s2: &SingletonTy,
        span: &Span,
    ) -> Result<bool, Syntax> {
        match (s1, s2) {
            (SingletonTy::Bool(a), SingletonTy::Bool(b)) => Ok(a == b),
            (SingletonTy::Int(a), SingletonTy::Int(b)) => Ok(a == b),
            (SingletonTy::String(a), SingletonTy::String(b))
            | (SingletonTy::Keyword(a), SingletonTy::Keyword(b)) => {
                if a.len() != b.len() {
                    return Ok(false);
                }
                if Arc::ptr_eq(a, b) {
                    return Ok(true);
                }
                self.charge_ty_str_unify_steps(a.as_ref(), span)?;
                Ok(a.as_ref() == b.as_ref())
            }
            _ => Ok(false),
        }
    }

    #[inline]
    pub(super) fn effect_tags_clone_cost_capped(tags: &[EffectTag], cap: usize) -> usize {
        effect_tags_cost_capped(tags, cap)
    }

    #[inline]
    pub(super) fn type_def_clone_cost_capped(tdef: &TypeDef, cap: usize) -> usize {
        type_def_cost_capped(tdef, &[], cap)
    }

    #[inline]
    pub(super) fn trait_def_clone_cost_capped(tdef: &TraitDef, cap: usize) -> usize {
        trait_def_cost_capped(tdef, cap)
    }

    #[inline]
    pub(super) fn impl_def_clone_cost_capped(imp: &ImplDef, cap: usize) -> usize {
        impl_def_cost_capped(imp, cap)
    }
}
