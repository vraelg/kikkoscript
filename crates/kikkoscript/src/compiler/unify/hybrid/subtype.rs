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

    pub(super) fn ty_matches_pred(&self, ty: &Ty, pred: TypePred) -> bool {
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
            (Ty::Named(n, _), TypePred::Record) => {
                matches!(self.lookup_canonical_type_def(&n), Some(TypeDef::Record(_)))
            }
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
                    let res_lhs = self.resolve_ty(&lhs);
                    let res_rhs = self.resolve_ty(&Ty::Union(rhs_members.clone()));
                    let residual = Ty::subtract(&res_lhs, &res_rhs);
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
