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
/// read-only runtime-representation walkers so cyclic or exponentially
/// expanding aliases always fail closed in bounded time and memory.
pub(super) struct RepWalkCtx {
    pub(super) budget: usize,
    pub(super) visited: HashSet<String>,
}

impl RepWalkCtx {
    pub(super) fn new() -> Self {
        Self {
            budget: REP_WALK_BUDGET,
            visited: HashSet::new(),
        }
    }

    #[inline]
    pub(super) fn tick(&mut self) -> bool {
        if self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        true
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
    lit_ty: &Ty,
) -> bool {
    use crate::compiler::interface::PortableTypeExpr;
    match (te, lit_ty) {
        (PortableTypeExpr::Unit, Ty::Unit) => true,
        (PortableTypeExpr::Bool, Ty::Singleton(SingletonTy::Bool(_))) => true,
        (PortableTypeExpr::Int, Ty::Singleton(SingletonTy::Int(_))) => true,
        (PortableTypeExpr::String, Ty::Singleton(SingletonTy::String(_))) => true,
        (PortableTypeExpr::LitBool(b1), Ty::Singleton(SingletonTy::Bool(b2))) => b1 == b2,
        (PortableTypeExpr::LitInt(n1), Ty::Singleton(SingletonTy::Int(n2))) => n1 == n2,
        (PortableTypeExpr::LitString(s1), Ty::Singleton(SingletonTy::String(s2))) => s1 == s2,
        (PortableTypeExpr::LitKeyword(k1), Ty::Singleton(SingletonTy::Keyword(k2))) => k1 == k2,
        (PortableTypeExpr::Named(name, _), Ty::Unit) => name == "Unit",
        (PortableTypeExpr::Named(name, _), Ty::Singleton(SingletonTy::Bool(_))) => name == "Bool",
        (PortableTypeExpr::Named(name, _), Ty::Singleton(SingletonTy::Int(_))) => name == "Int",
        (PortableTypeExpr::Named(name, _), Ty::Singleton(SingletonTy::String(_))) => {
            name == "String"
        }
        (PortableTypeExpr::Named(name, _), Ty::Singleton(SingletonTy::Keyword(_))) => {
            name == "Keyword"
        }
        _ => false,
    }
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
                    self.set_row_var(
                        v1,
                        RowVarState::LinkEffect(EffectRow::Empty),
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
                    if let Some((min_id, ref mut cands)) = self.effects.closed_eff_candidates {
                        if v2.0 >= min_id {
                            cands.push(v2);
                        }
                    }
                    Ok(())
                } else {
                    let v2_lvl = self.row_level(v2);
                    let fresh_id = crate::common::RowVarId(self.arena.row_vars.len());
                    self.arena.row_vars
                        .push(RowVarState::UnboundEffect { level: v2_lvl });
                    self.set_row_var(
                        v2,
                        RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                    );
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
                self.set_row_var(
                    v1,
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, None)),
                );
                Ok(())
            }
            (Some(v1), Some(v2)) if v1 == v2 && only1.is_empty() => {
                // `tags1 ∪ v ⊆ tags2 ∪ v` holds for every instantiation of `v`
                // whenever `tags1 ⊆ tags2` (`only1` is empty). Avoid collapsing
                // subtyping into row equality, which would trigger a spurious
                // `Infinite effect row cycle` when a monomorphic callback or
                // scope handle is invoked both outside and inside an effect
                // handler (`handle`, `run-state`, `with-mock-term`, etc.).
                Ok(())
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
            if let Ok(joined) = self.join_effect_types_inner(a, b, span, 0) {
                self.commit_trail(join_mark);
                return Ok(joined);
            }
            self.rollback_trail(join_mark);
        }
        self.unify(a, b, span)?;
        Ok(a.clone())
    }

    fn join_effect_types_inner(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: &Span,
        depth: usize,
    ) -> Result<Ty, Syntax> {
        if depth > 64 {
            self.unify(a, b, span)?;
            return Ok(a.clone());
        }
        let pa = self.prune_ty(a);
        let pb = self.prune_ty(b);
        match (pa, pb) {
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
                let ret = self.join_effect_types_inner(&r1, &r2, span, depth + 1)?;
                let effect = self.join_effect_rows(&e1, &e2, span)?;
                Ok(Ty::Function {
                    arg: a1,
                    ret: Box::new(ret),
                    effect,
                })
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
                    let joined_ret = self.join_effect_types_inner(&ret, &ret_var, span, depth + 1)?;
                    Ok(Ty::Function {
                        arg,
                        ret: Box::new(joined_ret),
                        effect: EffectRow::from_tags(tags, Some(fresh_v)),
                    })
                } else {
                    let fn_ty = Ty::Function { arg, ret, effect };
                    self.unify(&Ty::Var(tv), &fn_ty, span)?;
                    Ok(fn_ty)
                }
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                let mut out = Vec::with_capacity(xs.len());
                for (x, y) in xs.iter().zip(ys.iter()) {
                    out.push(self.join_effect_types_inner(x, y, span, depth + 1)?);
                }
                Ok(Ty::Tuple(out))
            }
            (Ty::List(x), Ty::List(y)) => Ok(Ty::List(Box::new(
                self.join_effect_types_inner(&x, &y, span, depth + 1)?,
            ))),
            (Ty::Set(x), Ty::Set(y)) => Ok(Ty::Set(Box::new(
                self.join_effect_types_inner(&x, &y, span, depth + 1)?,
            ))),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify(&k1, &k2, span)?;
                let v = self.join_effect_types_inner(&v1, &v2, span, depth + 1)?;
                Ok(Ty::Map(k1, Box::new(v)))
            }
            (Ty::Record(r1), Ty::Record(r2)) => {
                let (f1, t1) = self.flatten_field_row(&r1);
                let (f2, t2) = self.flatten_field_row(&r2);
                if t1.is_none() && t2.is_none() && f1.len() == f2.len()
                    && f1.keys().all(|k| f2.contains_key(k))
                {
                    let mut out = BTreeMap::new();
                    for (k, v1) in &f1 {
                        let v2 = &f2[k];
                        out.insert(k.clone(), self.join_effect_types_inner(v1, v2, span, depth + 1)?);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(out, None)))
                } else {
                    self.unify(&Ty::Record(r1), &Ty::Record(r2), span)?;
                    Ok(a.clone())
                }
            }
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                let variances = self.adt_param_variances(&n1);
                if variances.len() == a1.len() {
                    let mut out = Vec::with_capacity(a1.len());
                    for ((x, y), var) in a1.iter().zip(a2.iter()).zip(variances) {
                        match var {
                            Variance::Covariant => {
                                out.push(self.join_effect_types_inner(x, y, span, depth + 1)?);
                            }
                            Variance::Bivariant
                            | Variance::Contravariant
                            | Variance::Invariant => {
                                self.unify(x, y, span)?;
                                out.push(x.clone());
                            }
                        }
                    }
                    Ok(Ty::Named(n1, out))
                } else {
                    self.unify(&Ty::Named(n1.clone(), a1.clone()), &Ty::Named(n2, a2), span)?;
                    Ok(Ty::Named(n1, a1))
                }
            }
            (pa, pb) => {
                self.unify(&pa, &pb, span)?;
                Ok(pa)
            }
        }
    }

    /// Replaces closed effect rows in strictly covariant positions of an
    /// unannotated `mut` binding's initial type with fresh open effect row
    /// variables (preserving all explicit tags) so subsequent `:=` reassignments
    /// to wider-effect functions typecheck while keeping closed-pure calls sound.
    pub(in crate::compiler::unify) fn open_covariant_closed_effects(&mut self, ty: &Ty) -> Ty {
        fn walk(u: &mut Unifier, ty: &Ty, depth: usize) -> Ty {
            if depth > 64 {
                return ty.clone();
            }
            match u.prune_ty(ty) {
                Ty::Function { arg, ret, effect } => {
                    let (tags, tail) = u.flatten_effect_row(&effect);
                    let opened_eff = if tail.is_none() {
                        let fresh = u.fresh_effect_row_var();
                        EffectRow::from_tags(tags, Some(fresh))
                    } else {
                        effect
                    };
                    let opened_ret = walk(u, &ret, depth + 1);
                    Ty::Function {
                        arg,
                        ret: Box::new(opened_ret),
                        effect: opened_eff,
                    }
                }
                Ty::Tuple(xs) => {
                    Ty::Tuple(xs.iter().map(|x| walk(u, x, depth + 1)).collect())
                }
                Ty::List(e) => Ty::List(Box::new(walk(u, &e, depth + 1))),
                Ty::Set(e) => Ty::Set(Box::new(walk(u, &e, depth + 1))),
                Ty::Map(k, v) => Ty::Map(k, Box::new(walk(u, &v, depth + 1))),
                Ty::Record(r) => {
                    let (fields, tail) = u.flatten_field_row(&r);
                    if tail.is_none() {
                        let mapped = fields
                            .into_iter()
                            .map(|(k, v)| (k, walk(u, &v, depth + 1)))
                            .collect();
                        Ty::Record(FieldRow::from_fields(mapped, None))
                    } else {
                        Ty::Record(r)
                    }
                }
                Ty::Named(name, args) => {
                    let variances = u.adt_param_variances(&name);
                    if variances.len() == args.len() {
                        let mapped = args
                            .into_iter()
                            .zip(variances)
                            .map(|(a, var)| match var {
                                Variance::Covariant => walk(u, &a, depth + 1),
                                _ => a,
                            })
                            .collect();
                        Ty::Named(name, mapped)
                    } else {
                        Ty::Named(name, args)
                    }
                }
                other => other,
            }
        }
        walk(self, ty, 0)
    }

    /// Returns `(may_match, may_fail)` describing whether a runtime value of
    /// type `ty` can return `true` and/or `false` for runtime type predicate
    /// `pred`. Resolves `TypeDef::Alias` and `TypeDef::Contract` (including
    /// sealed `opaque` ones) strictly for runtime-tag overlap checking without
    /// exposing underlying structure to user code.
    pub(super) fn ty_pred_outcome(&self, ty: &Ty, pred: TypePred) -> (bool, bool) {
        let mut ctx = RepWalkCtx::new();
        self.ty_pred_outcome_inner(ty, pred, 0, &mut ctx)
    }

    pub(super) fn ty_contains_named_or_var(&self, ty: &Ty) -> bool {
        fn walk(u: &Unifier, ty: &Ty, depth: usize) -> bool {
            if depth > 16 {
                return true;
            }
            match u.prune_ty(ty) {
                Ty::Named(_, _) | Ty::Var(_) | Ty::Skolem(_, _) => true,
                Ty::Union(ms) | Ty::Intersection(ms) | Ty::Tuple(ms) => {
                    ms.iter().any(|m| walk(u, m, depth + 1))
                }
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => walk(u, &inner, depth + 1),
                Ty::Map(k, v) => walk(u, &k, depth + 1) || walk(u, &v, depth + 1),
                Ty::Function { arg, ret, .. } => {
                    walk(u, &arg, depth + 1) || walk(u, &ret, depth + 1)
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, tail) = u.flatten_field_row(&row);
                    tail.is_some() || fields.values().any(|ft| walk(u, ft, depth + 1))
                }
                _ => false,
            }
        }
        walk(self, ty, 0)
    }

    /// Charges `ctx.budget` once per AST node in `ty` before cloning a
    /// substituted `Ty` during read-only representation walks, failing closed
    /// (`false`) immediately if `ctx.budget` is exhausted.
    pub(super) fn charge_ty_rep_nodes(ty: &Ty, ctx: &mut RepWalkCtx) -> bool {
        let mut stack: Vec<&Ty> = vec![ty];
        while let Some(cur) = stack.pop() {
            if !ctx.tick() {
                return false;
            }
            match cur {
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                    stack.push(inner);
                }
                Ty::Map(k, v) => {
                    stack.push(k);
                    stack.push(v);
                }
                Ty::Function { arg, ret, effect } => {
                    stack.push(arg);
                    stack.push(ret);
                    let mut er = effect;
                    while let EffectRow::Extend { tail, .. } = er {
                        if !ctx.tick() {
                            return false;
                        }
                        er = tail;
                    }
                }
                Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                    if xs.len() > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    while let FieldRow::Extend { ty: fty, tail, .. } = r {
                        if !ctx.tick() {
                            return false;
                        }
                        stack.push(fty);
                        r = tail;
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// Charges `ctx.budget` once per AST node in `pe` before cloning a
    /// substituted `PortableTypeExpr` during read-only representation walks,
    /// failing closed (`false`) immediately if `ctx.budget` is exhausted.
    pub(super) fn charge_portable_rep_nodes(
        pe: &crate::compiler::interface::PortableTypeExpr,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        let mut stack: Vec<&PortableTypeExpr> = vec![pe];
        while let Some(cur) = stack.pop() {
            if !ctx.tick() {
                return false;
            }
            match cur {
                PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                    stack.push(inner);
                }
                PortableTypeExpr::Tuple(xs)
                | PortableTypeExpr::Union(xs)
                | PortableTypeExpr::Intersection(xs)
                | PortableTypeExpr::Named(_, xs) => {
                    if xs.len() > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                PortableTypeExpr::Record { fields, .. } => {
                    if fields.len() > ctx.budget {
                        ctx.budget = 0;
                        return false;
                    }
                    for (_, fty) in fields {
                        stack.push(fty);
                    }
                }
                PortableTypeExpr::Function { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                    for hf in has_fields {
                        if hf.fields.len() > ctx.budget {
                            ctx.budget = 0;
                            return false;
                        }
                        for (_, fty) in &hf.fields {
                            stack.push(fty);
                        }
                    }
                    stack.push(ty);
                }
                _ => {}
            }
        }
        true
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
            PortableTypeExpr::Neg(inner) => Some(Ty::neg(
                self.portable_to_ty_with_rep_args(inner, args, depth + 1, ctx)?,
            )),
            PortableTypeExpr::Union(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.portable_to_ty_with_rep_args(m, args, depth + 1, ctx)?);
                }
                Some(Ty::union(out))
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut out = Vec::with_capacity(ms.len());
                for m in ms {
                    out.push(self.portable_to_ty_with_rep_args(m, args, depth + 1, ctx)?);
                }
                Some(Ty::intersection(out))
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
            Ty::Singleton(SingletonTy::String(s)) => PortableTypeExpr::LitString(s),
            Ty::Singleton(SingletonTy::Keyword(k)) => PortableTypeExpr::LitKeyword(k),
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
        match self.prune_ty(ty) {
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
            Ty::Named(n, args) => match self.lookup_canonical_type_def(&n) {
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
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_ty_pred_outcome(target, &args, pred, depth + 1, ctx);
                    ctx.visited.remove(qualified_name);
                    res
                }
                None => {
                    let base_name = crate::common::nominal_display_name(&n);
                    if matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Json" | "II" | "Tcp-Read"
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
                for m in &members {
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
                for m in &members {
                    match self.prune_ty(m) {
                        Ty::Neg(inner) => {
                            if let Some(prim) = pred.primitive_ty() {
                                if self.prune_ty(&inner) == prim {
                                    may_match = false;
                                }
                            }
                        }
                        pos => {
                            saw_positive = true;
                            let (mm, mf) = self.ty_pred_outcome_inner(&pos, pred, depth + 1, ctx);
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
                if let Some(prim) = pred.primitive_ty() {
                    if self.prune_ty(&inner) == prim {
                        return (false, true);
                    }
                }
                (true, true)
            }
            Ty::Var(id) => {
                if self.record_constraint_of(id).is_some() {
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

    pub(super) fn portable_ty_pred_outcome(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[Ty],
        pred: TypePred,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
            return (true, true);
        };
        self.portable_ty_pred_outcome_rep(te, &rep_args, pred, depth, ctx)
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
                "UserData" | "Option" | "Result" | "Json" | "II" | "Tcp-Read" => (false, true),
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
    /// type `ty` can equal the exact singleton/unit literal `lit_ty` and/or
    /// differ from it, resolving `TypeDef::Alias` and `TypeDef::Contract`
    /// (including sealed `opaque` ones) strictly for runtime-compatibility
    /// checking without piercing opacity.
    pub(in crate::compiler::unify) fn ty_exact_lit_outcome(&self, ty: &Ty, lit_ty: &Ty) -> (bool, bool) {
        let mut ctx = RepWalkCtx::new();
        self.ty_exact_lit_outcome_inner(ty, lit_ty, 0, &mut ctx)
    }

    pub(super) fn ty_exact_lit_outcome_inner(
        &self,
        ty: &Ty,
        lit_ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> (bool, bool) {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return (true, true);
        }
        match self.prune_ty(ty) {
            Ty::Never => (false, false),
            Ty::Unit => {
                if lit_ty == &Ty::Unit {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            Ty::Bool => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Bool(_))),
                true,
            ),
            Ty::Int => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Int(_))),
                true,
            ),
            Ty::String => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::String(_))),
                true,
            ),
            Ty::Keyword => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Keyword(_))),
                true,
            ),
            Ty::Singleton(s) => {
                if &Ty::Singleton(s) == lit_ty {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            Ty::Function { .. } => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Keyword(_))),
                true,
            ),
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
            Ty::Named(n, args) => match self.lookup_canonical_type_def(&n) {
                Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => (false, true),
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        is_opaque,
                        sealed,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        is_opaque,
                        sealed,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return (true, true);
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(&args, ctx) else {
                        return (true, true);
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let (mm, mf) = self.portable_ty_exact_lit_outcome(
                        target,
                        &rep_args,
                        lit_ty,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    if *is_opaque && *sealed {
                        (mm, true)
                    } else {
                        (mm, mf)
                    }
                }
                None => {
                    let base_name = crate::common::nominal_display_name(&n);
                    if matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Json" | "II" | "Tcp-Read"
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
                for m in &members {
                    let (mm, mf) = self.ty_exact_lit_outcome_inner(m, lit_ty, depth + 1, ctx);
                    may_match |= mm;
                    may_fail |= mf;
                }
                (may_match, may_fail)
            }
            Ty::Intersection(members) => {
                let mut may_match = true;
                let mut may_fail = true;
                let mut saw_positive = false;
                for m in &members {
                    match self.prune_ty(m) {
                        Ty::Neg(inner) => {
                            let pi = self.prune_ty(&inner);
                            if &pi == lit_ty
                                || matches!(
                                    (lit_ty, &pi),
                                    (Ty::Singleton(s), base) if &s.base_ty() == base
                                )
                            {
                                may_match = false;
                            }
                        }
                        pos => {
                            saw_positive = true;
                            let (mm, mf) =
                                self.ty_exact_lit_outcome_inner(&pos, lit_ty, depth + 1, ctx);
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
                let pi = self.prune_ty(&inner);
                if &pi == lit_ty
                    || matches!(
                        (lit_ty, &pi),
                        (Ty::Singleton(s), base) if &s.base_ty() == base
                    )
                {
                    (false, true)
                } else {
                    (true, true)
                }
            }
            Ty::Var(id) => {
                if self.record_constraint_of(id).is_some() {
                    return (false, true);
                }
                match self.arena.ty_vars.get(id.0) {
                    Some(crate::compiler::unify::TyVarState::Unbound { kind, .. }) => match kind {
                        crate::common::VarKind::Numeric => (
                            matches!(lit_ty, Ty::Singleton(SingletonTy::Int(_))),
                            true,
                        ),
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
        lit_ty: &Ty,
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
                if lit_ty == &Ty::Unit {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::Bool => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Bool(_))),
                true,
            ),
            PortableTypeExpr::Int => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Int(_))),
                true,
            ),
            PortableTypeExpr::String => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::String(_))),
                true,
            ),
            PortableTypeExpr::LitBool(b) => {
                if lit_ty == &Ty::singleton_bool(*b) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitInt(n) => {
                if lit_ty == &Ty::singleton_int(*n) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitString(s) => {
                if matches!(lit_ty, Ty::Singleton(SingletonTy::String(ls)) if ls == s) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::LitKeyword(k) => {
                if matches!(lit_ty, Ty::Singleton(SingletonTy::Keyword(lk)) if lk == k) {
                    (true, false)
                } else {
                    (false, true)
                }
            }
            PortableTypeExpr::Function { .. } => (
                matches!(lit_ty, Ty::Singleton(SingletonTy::Keyword(_))),
                true,
            ),
            PortableTypeExpr::Float
            | PortableTypeExpr::List(_)
            | PortableTypeExpr::Record { .. }
            | PortableTypeExpr::Tuple(_) => (false, true),
            PortableTypeExpr::Wildcard => (true, true),
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(arg_ty)) => {
                    self.ty_exact_lit_outcome_inner(arg_ty, lit_ty, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_exact_lit_outcome(pe, &[], lit_ty, depth + 1, ctx)
                }
                None => (true, true),
            },
            PortableTypeExpr::Named(name, nargs) => match name.as_str() {
                "Unit" => {
                    if lit_ty == &Ty::Unit {
                        (true, false)
                    } else {
                        (false, true)
                    }
                }
                "Int" => (
                    matches!(lit_ty, Ty::Singleton(SingletonTy::Int(_))),
                    true,
                ),
                "Bool" => (
                    matches!(lit_ty, Ty::Singleton(SingletonTy::Bool(_))),
                    true,
                ),
                "String" => (
                    matches!(lit_ty, Ty::Singleton(SingletonTy::String(_))),
                    true,
                ),
                "Keyword" => (
                    matches!(lit_ty, Ty::Singleton(SingletonTy::Keyword(_))),
                    true,
                ),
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
                | "Json"
                | "II"
                | "Tcp-Read" => (false, true),
                _ => match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => (false, true),
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            is_opaque,
                            sealed,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            is_opaque,
                            sealed,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return (true, true);
                        }
                        let resolved_args =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let (mm, mf) = self.portable_ty_exact_lit_outcome(
                            target,
                            &resolved_args,
                            lit_ty,
                            depth + 1,
                            ctx,
                        );
                        ctx.visited.remove(qualified_name);
                        if *is_opaque && *sealed {
                            (mm, true)
                        } else {
                            (mm, mf)
                        }
                    }
                    None => (true, true),
                },
            },
            PortableTypeExpr::Union(ms) => {
                let mut may_match = false;
                let mut may_fail = false;
                for m in ms {
                    let (mm, mf) =
                        self.portable_ty_exact_lit_outcome(m, args, lit_ty, depth + 1, ctx);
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
                        if portable_covers_exact_lit(inner, lit_ty) {
                            may_match = false;
                        }
                        continue;
                    }
                    saw_positive = true;
                    let (mm, mf) =
                        self.portable_ty_exact_lit_outcome(m, args, lit_ty, depth + 1, ctx);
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
                if portable_covers_exact_lit(inner, lit_ty) {
                    (false, true)
                } else {
                    (true, true)
                }
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_exact_lit_outcome(ty, args, lit_ty, depth + 1, ctx)
            }
        }
    }

    /// Returns `true` when runtime values of types `a` and `b` may overlap,
    /// inspecting underlying `TypeDef::Alias`, `TypeDef::Contract`, and
    /// `TypeDef::Record` representations (including sealed `opaque` defs) under
    /// a strict shared step budget and active-alias cycle guard, failing closed
    /// (`true`) on ambiguity, cycle, or budget exhaustion.
    pub(in crate::compiler::unify) fn types_may_overlap(&self, a: &Ty, b: &Ty) -> bool {
        let mut ctx = RepWalkCtx::new();
        self.rep_view_may_overlap(RepView::Ty(a), RepView::Ty(b), 0, &mut ctx)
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
            let pruned = self.prune_ty(t);
            if &pruned != t {
                return self.rep_view_definitely_subset_of(
                    RepView::Ty(&pruned),
                    sup,
                    depth + 1,
                    ctx,
                );
            }
        }
        if let RepView::Ty(t) = sup {
            let pruned = self.prune_ty(t);
            if &pruned != t {
                return self.rep_view_definitely_subset_of(
                    sub,
                    RepView::Ty(&pruned),
                    depth + 1,
                    ctx,
                );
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
                a == b
                    || matches!(a, Ty::Never)
                    || is_singleton_strict_subtype(a, b)
                    || matches!((a, b), (Ty::Named(n1, a1), Ty::Named(n2, a2)) if self.named_types_match(n1, n2) && a1 == a2)
            }
            (RepView::Ty(Ty::Never), _) | (RepView::Portable(PortableTypeExpr::Never, _), _) => {
                true
            }
            (RepView::Portable(pe, _), RepView::Ty(t)) => {
                if let Some(ex) = match pe {
                    PortableTypeExpr::Unit => Some(Ty::Unit),
                    PortableTypeExpr::LitBool(b) => Some(Ty::singleton_bool(*b)),
                    PortableTypeExpr::LitInt(n) => Some(Ty::singleton_int(*n)),
                    PortableTypeExpr::LitString(s) => Some(Ty::singleton_str(s.clone())),
                    PortableTypeExpr::LitKeyword(k) => Some(Ty::singleton_keyword(k.clone())),
                    PortableTypeExpr::Int => Some(Ty::Int),
                    PortableTypeExpr::Float => Some(Ty::Float),
                    PortableTypeExpr::Bool => Some(Ty::Bool),
                    PortableTypeExpr::String => Some(Ty::String),
                    _ => None,
                } {
                    &ex == t || is_singleton_strict_subtype(&ex, t)
                } else {
                    false
                }
            }
            (RepView::Ty(t), RepView::Portable(pe, _)) => match (t, pe) {
                (Ty::Unit, PortableTypeExpr::Unit)
                | (Ty::Int, PortableTypeExpr::Int)
                | (Ty::Float, PortableTypeExpr::Float)
                | (Ty::Bool, PortableTypeExpr::Bool)
                | (Ty::String, PortableTypeExpr::String) => true,
                (Ty::Singleton(SingletonTy::Bool(b1)), PortableTypeExpr::LitBool(b2)) => b1 == b2,
                (Ty::Singleton(SingletonTy::Int(n1)), PortableTypeExpr::LitInt(n2)) => n1 == n2,
                (Ty::Singleton(SingletonTy::String(s1)), PortableTypeExpr::LitString(s2)) => {
                    s1 == s2
                }
                (Ty::Singleton(SingletonTy::Keyword(k1)), PortableTypeExpr::LitKeyword(k2)) => {
                    k1 == k2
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
                (PortableTypeExpr::LitString(a), PortableTypeExpr::LitString(b)) => a == b,
                (PortableTypeExpr::LitKeyword(a), PortableTypeExpr::LitKeyword(b)) => a == b,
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
            let pruned = self.prune_ty(t);
            if &pruned != t {
                return self.rep_view_may_overlap(RepView::Ty(&pruned), rhs, depth + 1, ctx);
            }
        }
        if let RepView::Ty(t) = rhs {
            let pruned = self.prune_ty(t);
            if &pruned != t {
                return self.rep_view_may_overlap(lhs, RepView::Ty(&pruned), depth + 1, ctx);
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

        // Step 5: Handle `Neg` BEFORE expanding sealed opaque aliases so we never
        // pierce opacity by proving `Secret ⊆ Int` against `not Int`.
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

        // Step 6: Expand `TypeDef::Alias` and `TypeDef::Contract` (including
        // sealed `opaque` ones) symmetrically with cycle & step-budget guards.
        match lhs {
            RepView::Ty(Ty::Named(n, args)) => {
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
                ) = self.lookup_canonical_type_def(n)
                {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.rep_view_may_overlap(
                        RepView::Portable(target, &rep_args),
                        rhs,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    return res;
                }
            }
            RepView::Portable(PortableTypeExpr::Named(name, nargs), outer_args) => {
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
            _ => {}
        }
        match rhs {
            RepView::Ty(Ty::Named(n, args)) => {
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
                ) = self.lookup_canonical_type_def(n)
                {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.rep_view_may_overlap(
                        lhs,
                        RepView::Portable(target, &rep_args),
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    return res;
                }
            }
            RepView::Portable(PortableTypeExpr::Named(name, nargs), outer_args) => {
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
            _ => {}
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
                    Ty::Singleton(SingletonTy::String(s)) => Concrete::LitString(s.as_str()),
                    Ty::Keyword => Concrete::Keyword,
                    Ty::Singleton(SingletonTy::Keyword(k)) => Concrete::LitKeyword(k.as_str()),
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
                            b @ ("Option" | "Result" | "Json" | "II" | "Tcp-Read") => {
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
                        b @ ("Option" | "Result" | "Json" | "II" | "Tcp-Read") => {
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
            (Concrete::LitString(a), Concrete::LitString(b)) => a == b,
            (Concrete::Keyword, Concrete::Keyword | Concrete::LitKeyword(_))
            | (Concrete::LitKeyword(_), Concrete::Keyword) => true,
            (Concrete::LitKeyword(a), Concrete::LitKeyword(b)) => a == b,
            (Concrete::Bytes, Concrete::Bytes) => true,
            (Concrete::FloatArray, Concrete::FloatArray) => true,
            (Concrete::Regex, Concrete::Regex) => true,
            // Empty list/set/map inhabits every element/key-value instantiation.
            (Concrete::List, Concrete::List) => true,
            (Concrete::Set, Concrete::Set) => true,
            (Concrete::Map, Concrete::Map) => true,
            // Callable subtypes (`Set`, `Keyword`, `:kw`, `Regex`, `EffectHandle`,
            // bare-label `Variant`) inhabit `Ty::Function` at runtime.
            (Concrete::Function, other) | (other, Concrete::Function) => matches!(
                other,
                Concrete::Function
                    | Concrete::Set
                    | Concrete::Keyword
                    | Concrete::LitKeyword(_)
                    | Concrete::Regex
                    | Concrete::EffectHandle
                    | Concrete::Variant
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

    fn check_subtype_inner(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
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
                for m in &rhs_members {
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
            (Ty::Union(lhs_members), rhs) => {
                for m in &lhs_members {
                    if let Err(err) = self.check_subtype(m, &rhs, span) {
                        if self.arena.trail_depth > 0 {
                            return Err(err);
                        }
                        let lhs_res = self.resolve_ty(&Ty::Union(lhs_members.clone()));
                        let rhs_res = self.resolve_ty(&rhs);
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
            // Right negation: `lhs <: not inner` iff `lhs` and `inner` have
            // provably disjoint runtime representations (inspecting sealed
            // `opaque` aliases, contracts, and records conservatively).
            (lhs, Ty::Neg(inner)) => {
                let res_lhs = self.resolve_ty(&lhs);
                let res_inner = self.resolve_ty(&inner);
                if !self.types_may_overlap(&res_lhs, &res_inner) {
                    Ok(())
                } else {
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

            // Left intersection: holds if `lhs \ rhs == Never` (on concrete
            // non-Named/non-Var types) or any conjunct `<: rhs`.
            (Ty::Intersection(lhs_members), rhs) => {
                let res_lhs = self.resolve_ty(&Ty::Intersection(lhs_members.clone()));
                let res_rhs = self.resolve_ty(&rhs);
                if !self.ty_contains_named_or_var(&res_lhs)
                    && !self.ty_contains_named_or_var(&res_rhs)
                    && matches!(Ty::subtract(&res_lhs, &res_rhs), Ty::Never)
                {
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
                'passes: for &strict_pass in passes {
                    self.effects.strict_effect_match = strict_pass;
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
                                if err.reason().contains("exceeded") {
                                    budget_err = Some(err);
                                    break 'passes;
                                }
                            }
                        }
                    }
                }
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
                    let res_lhs = self.resolve_ty(&lhs);
                    let res_rhs = self.resolve_ty(&Ty::Union(rhs_members.clone()));
                    let resolved_rhs_members: Vec<Ty> =
                        rhs_members.iter().map(|m| self.resolve_ty(m)).collect();
                    let safe_raw_sub = !self.ty_contains_named_or_var(&res_lhs)
                        && !self.ty_contains_named_or_var(&res_rhs);
                    let residual = if safe_raw_sub {
                        Ty::subtract(&res_lhs, &res_rhs)
                    } else if is_universal_union(&resolved_rhs_members) {
                        Ty::Never
                    } else if !self.ty_contains_named_or_var(&res_lhs) {
                        let concrete_rhs: Vec<Ty> = resolved_rhs_members
                            .into_iter()
                            .filter(|m| !self.ty_contains_named_or_var(m))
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
                        return Ok(());
                    }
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
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                let variances = self.adt_param_variances(&n1);
                for ((x, y), var) in a1.iter().zip(a2.iter()).zip(variances) {
                    match var {
                        Variance::Bivariant => {}
                        Variance::Covariant => self.check_subtype(x, y, span)?,
                        Variance::Contravariant => self.check_subtype(y, x, span)?,
                        Variance::Invariant => self.unify(x, y, span)?,
                    }
                }
                Ok(())
            }
            (Ty::Named(n, args), Ty::Record(r2)) => {
                let (f2, t2) = self.flatten_field_row(&r2);
                if t2.is_some() {
                    if let Some((f1, is_sealed)) =
                        self.resolve_named_record_fields(&n, &args, span)?
                    {
                        if is_sealed {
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
                                    let resolved_fields: BTreeMap<String, Ty> = f1
                                        .iter()
                                        .map(|(fk, fv)| (fk.clone(), self.resolve_ty(fv)))
                                        .collect();
                                    let shape =
                                        Ty::Record(FieldRow::from_fields(resolved_fields, None));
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
                        return Ok(());
                    }
                }
                if let Some(unsealed) = self.unseal_opaque_alias_ty(&n, &args) {
                    return self.check_subtype(&unsealed, &Ty::Record(r2), span);
                }
                self.unify(&Ty::Named(n, args), &Ty::Record(r2), span)
            }
            (lhs @ (Ty::Named(_, _) | Ty::Record(_)), Ty::Var(v))
                if self.record_constraint_of(v).is_some() =>
            {
                let rc = self.record_constraint_of(v).cloned().unwrap();
                let rc_bidir = rc
                    .fields
                    .values()
                    .any(|t| self.ty_needs_bidirectional(t))
                    || rc
                        .homogeneous
                        .as_ref()
                        .is_some_and(|h| self.ty_needs_bidirectional(h));
                if !rc_bidir && !self.ty_needs_bidirectional(&lhs) {
                    return self.unify(&lhs, &Ty::Var(v), span);
                }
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
                                return Err(Syntax::error(
                                    &format!(
                                        "Cannot access fields of sealed opaque record `{}` outside its defining module",
                                        self.resolve_ty(&lhs)
                                    ),
                                    span,
                                ));
                            }
                            self.set_ty_var(
                                v,
                                crate::compiler::unify::TyVarState::Link(lhs.clone()),
                            );
                            for (k, exp_ty) in &rc.fields {
                                match f1.get(k) {
                                    Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                                    None => {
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
                        self.set_ty_var(
                            v,
                            crate::compiler::unify::TyVarState::Link(lhs.clone()),
                        );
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
                    _ => unreachable!(),
                }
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
    pub(in crate::compiler::unify) fn adt_param_variances(&self, adt_name: &str) -> Vec<Variance> {
        let target_key = self
            .lookup_canonical_type_def(adt_name)
            .map(|d| d.qualified_name().to_string())
            .unwrap_or_else(|| adt_name.to_string());
        let mut table: HashMap<String, Vec<Variance>> = HashMap::new();
        for (qname, def) in &self.scopes.canonical_type_defs {
            match def {
                TypeDef::Adt(adt) => {
                    table.insert(qname.clone(), vec![Variance::Bivariant; adt.param_count]);
                }
                TypeDef::Alias {
                    param_count,
                    is_opaque: true,
                    ..
                }
                | TypeDef::Contract {
                    param_count,
                    is_opaque: true,
                    ..
                } => {
                    table.insert(qname.clone(), vec![Variance::Bivariant; *param_count]);
                }
                TypeDef::Record(rec) => {
                    table.insert(qname.clone(), vec![Variance::Bivariant; rec.param_count]);
                }
                _ => {}
            }
        }
        let max_iters = table.len().saturating_mul(4).saturating_add(4);
        for _ in 0..max_iters {
            let mut changed = false;
            for (qname, def) in &self.scopes.canonical_type_defs {
                let next = match def {
                    TypeDef::Adt(adt) => {
                        let mut v = vec![Variance::Bivariant; adt.param_count];
                        for payload in adt.constructors.values().flatten() {
                            self.collect_portable_type_expr_variance(
                                payload,
                                Variance::Covariant,
                                &table,
                                &mut v,
                                0,
                            );
                        }
                        v
                    }
                    TypeDef::Alias {
                        param_count,
                        target,
                        is_opaque: true,
                        ..
                    } => {
                        let mut v = vec![Variance::Bivariant; *param_count];
                        self.collect_portable_type_expr_variance(
                            target,
                            Variance::Covariant,
                            &table,
                            &mut v,
                            0,
                        );
                        v
                    }
                    TypeDef::Contract {
                        param_count,
                        base,
                        is_opaque: true,
                        ..
                    } => {
                        let mut v = vec![Variance::Bivariant; *param_count];
                        self.collect_portable_type_expr_variance(
                            base,
                            Variance::Covariant,
                            &table,
                            &mut v,
                            0,
                        );
                        v
                    }
                    TypeDef::Record(rec) => {
                        let mut v = vec![Variance::Bivariant; rec.param_count];
                        for (_, fte) in &rec.fields {
                            self.collect_portable_type_expr_variance(
                                fte,
                                Variance::Covariant,
                                &table,
                                &mut v,
                                0,
                            );
                        }
                        v
                    }
                    _ => continue,
                };
                if table.get(qname) != Some(&next) {
                    table.insert(qname.clone(), next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        table.remove(&target_key).unwrap_or_default()
    }

    fn collect_portable_type_expr_variance(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        polarity: Variance,
        table: &HashMap<String, Vec<Variance>>,
        out: &mut [Variance],
        depth: usize,
    ) {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > 32 {
            for slot in out.iter_mut() {
                *slot = Variance::Invariant;
            }
            return;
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
            | PortableTypeExpr::Wildcard => {}
            PortableTypeExpr::Var(idx) => {
                if let Some(slot) = out.get_mut(*idx as usize) {
                    *slot = slot.join(polarity);
                }
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.collect_portable_type_expr_variance(ty, polarity, table, out, depth + 1);
            }
            PortableTypeExpr::Neg(inner) => {
                self.collect_portable_type_expr_variance(
                    inner,
                    polarity.flip(),
                    table,
                    out,
                    depth + 1,
                );
            }
            PortableTypeExpr::Tuple(elems)
            | PortableTypeExpr::Union(elems)
            | PortableTypeExpr::Intersection(elems) => {
                for e in elems {
                    self.collect_portable_type_expr_variance(e, polarity, table, out, depth + 1);
                }
            }
            PortableTypeExpr::List(inner) => {
                self.collect_portable_type_expr_variance(inner, polarity, table, out, depth + 1);
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.collect_portable_type_expr_variance(fty, polarity, table, out, depth + 1);
                }
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.collect_portable_type_expr_variance(
                    arg,
                    polarity.flip(),
                    table,
                    out,
                    depth + 1,
                );
                self.collect_portable_type_expr_variance(ret, polarity, table, out, depth + 1);
            }
            PortableTypeExpr::Named(name, args) => match self
                .scopes
                .canonical_type_defs
                .get(name)
                .or_else(|| self.scopes.type_defs.get(name))
            {
                Some(def @ TypeDef::Adt(_))
                | Some(def @ TypeDef::Alias { is_opaque: true, .. })
                | Some(def @ TypeDef::Contract { is_opaque: true, .. }) => {
                    if let Some(vars) = table.get(def.qualified_name()) {
                        for (arg, &v) in args.iter().zip(vars.iter()) {
                            let composed = Variance::compose(polarity, v);
                            if composed != Variance::Bivariant {
                                self.collect_portable_type_expr_variance(
                                    arg,
                                    composed,
                                    table,
                                    out,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
                Some(TypeDef::Record(rec)) => {
                    if let Some(vars) = table.get(&rec.qualified_name) {
                        for (arg, &v) in args.iter().zip(vars.iter()) {
                            let composed = Variance::compose(polarity, v);
                            if composed != Variance::Bivariant {
                                self.collect_portable_type_expr_variance(
                                    arg,
                                    composed,
                                    table,
                                    out,
                                    depth + 1,
                                );
                            }
                        }
                    }
                }
                Some(TypeDef::Alias {
                    param_count,
                    target,
                    ..
                })
                | Some(TypeDef::Contract {
                    param_count,
                    base: target,
                    ..
                }) => {
                    let mut alias_vars = vec![Variance::Bivariant; *param_count];
                    self.collect_portable_type_expr_variance(
                        target,
                        Variance::Covariant,
                        table,
                        &mut alias_vars,
                        depth + 1,
                    );
                    for (arg, v) in args.iter().zip(alias_vars) {
                        let composed = Variance::compose(polarity, v);
                        if composed != Variance::Bivariant {
                            self.collect_portable_type_expr_variance(
                                arg,
                                composed,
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
                        self.collect_portable_type_expr_variance(
                            arg,
                            polarity,
                            table,
                            out,
                            depth + 1,
                        );
                    }
                }
            },
        }
    }
}
