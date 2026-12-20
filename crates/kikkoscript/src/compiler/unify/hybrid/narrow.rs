use crate::{
    common::{
        Lit,
        Span, Spanned,
        EffectRow, FieldRow, Scheme, Ty, VarKind,
    },
    compat::*,
    compiler::{
        exhaust::{self, ArmGuardKind},
        syntax::{Note, Syntax},
        unify::{TypeDef, Unifier},
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, MatchArm, Pattern, UnaryOp, SST},
    },
};

use super::{AtomicGuard, TypePred};

impl Unifier {
    /// Applies an atomic guard `(sym, pred, negated)` to `self.scopes.env`, validating
    /// against dead/impossible union predicates and skipping mutable symbols
    /// soundly. Returns `Some((sym, saved_scheme))` if `self.scopes.env` was narrowed.
    fn apply_atomic_guard(
        &mut self,
        guard: AtomicGuard,
        guard_span: &Span,
    ) -> Result<Option<(UniqueSymbol, Scheme)>, Syntax> {
        let Some(orig_scheme) = self.scopes.env.get(&guard.sym).cloned() else {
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
                .scopes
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
        if self.scopes.mutable_symbols.contains(&guard.sym) {
            return Ok(None);
        }

        let target_members = if guard.negated { rest } else { matched };
        if target_members.is_empty() {
            return Ok(None);
        }
        self.scopes.env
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
                if matches!(&fun.item, SST::Base(Base::Symbol(fn_sym)) if self.scopes.prelude_not_sym == Some(*fn_sym)) =>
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
    /// to any immutable union-typed variables in `self.scopes.env`, returning saved
    /// entries to restore after checking the arm body.
    pub(in crate::compiler::unify) fn apply_guard_narrowing_for_arm(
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
                            self.scopes.env.insert(sym, old);
                        }
                        return Err(err);
                    }
                }
            }
        }
        let mut eq_guards = Vec::new();
        self.collect_conjunctive_eq_guards(guard, &mut eq_guards);
        for (sym, lit_ty, negated) in eq_guards {
            if self.scopes.mutable_symbols.contains(&sym) {
                continue;
            }
            if let Some(orig_scheme) = self.scopes.env.get(&sym).cloned() {
                let orig_ty = self.resolve_ty(&orig_scheme.ty);
                let set_mode =
                    self.trackers.intersection_arm_ctx.is_some() || self.ty_contains_union(&orig_ty);
                if set_mode {
                    let narrowed = if negated {
                        Ty::subtract(&orig_ty, &lit_ty)
                    } else {
                        Ty::intersection(vec![orig_ty.clone(), lit_ty.clone()])
                    };
                    if !matches!(narrowed, Ty::Never) {
                        if let Some(old) = self.scopes.env.insert(sym, Scheme::mono(narrowed)) {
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
    /// Evaluates a conditional branch (`if` / `match` arm) inside a lexical
    /// declaration scope so local `trait`/`impl`/`type`/`effect` declarations
    /// inside one branch never leak into sibling branches or outer scopes.
    fn infer_or_check_scoped_branch(
        &mut self,
        expr: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        in_inter: bool,
    ) -> Result<Ty, Syntax> {
        self.with_decl_scope(|u| match expected {
            Some(exp) => u.check_expr(expr, exp, eff).map(|()| exp.clone()),
            None if in_inter => u.refine_expr_ty_shallow(expr, eff),
            None => u.infer(expr, eff),
        })
    }

    /// `x != lit` guards, plus dead-branch skipping inside Castagna intersection arms.
    pub(in crate::compiler::unify) fn infer_if_hybrid(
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
            if !self.scopes.mutable_symbols.contains(&sym) {
                if let Some(orig_scheme) = self.scopes.env.get(&sym).cloned() {
                    let orig_ty = self.resolve_ty(&orig_scheme.ty);
                    let in_inter = self.trackers.intersection_arm_ctx.is_some();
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
                                .trackers
                                .intersection_arm_ctx
                                .as_mut()
                                .map(|c| c.active_input.replace(then_ty_sym.clone()));
                            self.scopes.env.insert(sym, Scheme::mono(then_ty_sym));
                            let res = self.infer_or_check_scoped_branch(then_b, expected, eff, false);
                            self.scopes.env.insert(sym, orig_scheme.clone());
                            if let (Some(ctx), Some(old)) = (self.trackers.intersection_arm_ctx.as_mut(), prev_inp) {
                                ctx.active_input = old;
                            }
                            then_out = Some(res?);
                        }
                        let mut else_out: Option<Ty> = None;
                        if check_else {
                            let prev_inp = self
                                .trackers
                                .intersection_arm_ctx
                                .as_mut()
                                .map(|c| c.active_input.replace(else_ty_sym.clone()));
                            self.scopes.env.insert(sym, Scheme::mono(else_ty_sym));
                            let res = self.infer_or_check_scoped_branch(else_b, expected, eff, false);
                            self.scopes.env.insert(sym, orig_scheme);
                            if let (Some(ctx), Some(old)) = (self.trackers.intersection_arm_ctx.as_mut(), prev_inp) {
                                ctx.active_input = old;
                            }
                            else_out = Some(res?);
                        }
                        return match (then_out, else_out) {
                            (Some(t), Some(e)) => {
                                if expected.is_none() {
                                    self.join_effect_types(&t, &e, span)
                                } else {
                                    Ok(t)
                                }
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
            if self.trackers.intersection_arm_ctx.is_some()
                && narrowing.then_guards.len() == 1
                && narrowing.else_guard.is_some()
            {
                let (g, _) = narrowing.then_guards[0];
                if !self.scopes.mutable_symbols.contains(&g.sym) {
                    if let Some(orig_scheme) = self.scopes.env.get(&g.sym).cloned() {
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
                                let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                    c.active_input.replace(then_sym_ty.clone())
                                });
                                self.scopes.env.insert(g.sym, Scheme::mono(then_sym_ty));
                                let res = self.infer_or_check_scoped_branch(then_b, expected, eff, false);
                                self.scopes.env.insert(g.sym, orig_scheme.clone());
                                if let (Some(ctx), Some(old)) =
                                    (self.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                then_out = Some(res?);
                            }
                            let mut else_out: Option<Ty> = None;
                            if !matches!(else_sym_ty, Ty::Never) {
                                let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                    c.active_input.replace(else_sym_ty.clone())
                                });
                                self.scopes.env.insert(g.sym, Scheme::mono(else_sym_ty));
                                let res = self.infer_or_check_scoped_branch(else_b, expected, eff, false);
                                self.scopes.env.insert(g.sym, orig_scheme);
                                if let (Some(ctx), Some(old)) =
                                    (self.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                else_out = Some(res?);
                            }
                            return match (then_out, else_out) {
                                (Some(t), Some(e)) => {
                                    if expected.is_none() {
                                        self.join_effect_types(&t, &e, span)
                                    } else {
                                        Ok(t)
                                    }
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
                            self.scopes.env.insert(sym, old);
                        }
                        return Err(err);
                    }
                }
            }
            let then_res = self.infer_or_check_scoped_branch(then_b, expected, eff, false);
            for (sym, old) in saved_then.into_iter().rev() {
                self.scopes.env.insert(sym, old);
            }

            let mut saved_else: Option<(UniqueSymbol, Scheme)> = None;
            if let Some((eg, eg_span)) = narrowing.else_guard {
                if let Ok(Some(prev)) = self.apply_atomic_guard(eg, &eg_span) {
                    saved_else = Some(prev);
                }
            }
            let else_res = self.infer_or_check_scoped_branch(else_b, expected, eff, false);
            if let Some((sym, old)) = saved_else {
                self.scopes.env.insert(sym, old);
            }

            let then_ty = then_res?;
            let else_ty = else_res?;
            if expected.is_none() {
                return self.join_effect_types(&then_ty, &else_ty, span);
            }
            return Ok(then_ty);
        }

        if let Some(exp) = expected {
            self.with_decl_scope(|u| u.check_expr(then_b, exp, eff))?;
            self.with_decl_scope(|u| u.check_expr(else_b, exp, eff))?;
            Ok(exp.clone())
        } else {
            let then_ty = self.with_decl_scope(|u| u.infer(then_b, eff))?;
            let else_ty = self.with_decl_scope(|u| u.infer(else_b, eff))?;
            self.join_effect_types(&then_ty, &else_ty, span).map_err(|err| {
                let t_res = self.resolve_ty(&then_ty);
                let e_res = self.resolve_ty(&else_ty);
                if t_res != e_res && !matches!(t_res, Ty::Var(_)) && !matches!(e_res, Ty::Var(_)) {
                    err.with_hint(format!(
                        "`if` branches must agree on one type (`{}` vs `{}`); annotate with `{} | {}` to opt into a union",
                        t_res, e_res, t_res, e_res
                    ))
                } else {
                    err
                }
            })
        }
    }

    /// Flow-sensitive occurrence-typed `match` over a `Ty::Union` scrutinee in
    /// Hybrid B mode, verifying arm narrowing and delegating Castagna structural
    /// subtraction, dead-arm redundancy, and exhaustiveness directly to the
    /// unified Maranget pattern-matrix engine in [`exhaust`].
    pub(in crate::compiler::unify) fn infer_union_match_hybrid(
        &mut self,
        scrut_members: Vec<Ty>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let initial_resolved: Vec<Ty> = scrut_members.iter().map(|m| self.resolve_ty(m)).collect();
        let mut remaining = scrut_members;
        let mut result_ty: Option<Ty> = expected.cloned();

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
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(orig_for_guard));
                        let body_res = self.with_decl_scope(|u| {
                            let g_ty = u.infer(guard, eff)?;
                            u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                            u.scopes
                                .env
                                .insert(*sym, Scheme::mono(Ty::union(cur_matched.clone())));
                            u.infer_or_check_scoped_branch(&arm.body, expected, eff, false)
                        });
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(*sym, old);
                            }
                            None => {
                                self.scopes.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            result_ty = Some(match result_ty.take() {
                                Some(prev) => {
                                    self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                }
                                None => body_ty,
                            });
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
                        let body_ty =
                            self.infer_or_check_scoped_branch(&arm.body, expected, eff, false)?;
                        if expected.is_none() {
                            result_ty = Some(match result_ty.take() {
                                Some(prev) => {
                                    self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                }
                                None => body_ty,
                            });
                        }
                        guard_kinds.push(ArmGuardKind::Normal);
                        covered_arm_indices.push(arm_idx);
                        remaining.clear();
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let cur_ty = Ty::union(remaining.clone());
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(cur_ty));
                        let body_res =
                            self.infer_or_check_scoped_branch(&arm.body, expected, eff, false);
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(*sym, old);
                            }
                            None => {
                                self.scopes.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            result_ty = Some(match result_ty.take() {
                                Some(prev) => {
                                    self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                }
                                None => body_ty,
                            });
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
            self.check_untagged_record_union_overlap_for_pat(
                &arm.pattern.item,
                &remaining,
                &arm.pattern.span,
            )?;
            let matched_members = self.filter_union_for_pattern(&remaining, &arm.pattern.item);
            let matched_opaque_named: Option<Vec<Ty>> = matched_members.as_ref().and_then(|ms| {
                if !ms.is_empty()
                    && matches!(arm.pattern.item, Pattern::Record { name: Some(_), .. })
                    && ms.iter().all(|m| matches!(self.prune_ty(m), Ty::Named(_, _)))
                {
                    Some(ms.clone())
                } else {
                    None
                }
            });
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
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(ty))));
            }
            let arm_res = self.with_decl_scope(|u| -> Result<Ty, Syntax> {
                if let Some(guard) = &arm.guard {
                    let g_ty = u.infer(guard, eff)?;
                    u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                }
                match expected {
                    Some(exp) => {
                        u.check_expr(&arm.body, exp, eff)?;
                        Ok(exp.clone())
                    }
                    None => u.infer(&arm.body, eff),
                }
            });
            for (sym, prev) in saved {
                match prev {
                    Some(old) => {
                        self.scopes.env.insert(sym, old);
                    }
                    None => {
                        self.scopes.env.remove(&sym);
                    }
                }
            }
            let body_ty = arm_res?;
            if expected.is_none() {
                result_ty = Some(match result_ty.take() {
                    Some(prev) => self.join_effect_types(&prev, &body_ty, &arm.body.span)?,
                    None => body_ty,
                });
            }

            let arm_kind = if let Some(opaque_ms) = matched_opaque_named {
                let irrefutable = arm.guard.is_none()
                    && opaque_ms
                        .iter()
                        .all(|m| self.is_irrefutable_for_ty(&arm.pattern.item, m));
                if irrefutable {
                    ArmGuardKind::PureTypeGuard(opaque_ms)
                } else {
                    ArmGuardKind::Normal
                }
            } else {
                ArmGuardKind::Normal
            };
            let contributes = matches!(arm_kind, ArmGuardKind::PureTypeGuard(_))
                || (matches!(arm_kind, ArmGuardKind::Normal) && arm.guard.is_none());
            guard_kinds.push(arm_kind);
            if contributes {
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
        let sv_ctors = self.struct_variant_ctor_names();
        exhaust::check_match_with_guards(
            arms,
            &guard_kinds,
            &resolved_scrut,
            span,
            &sv_ctors,
            &mut |name, args| self.resolve_adt_ctors_for_exhaust(name, args),
        )?;

        Ok(result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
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
        let sv_ctors = self.struct_variant_ctor_names();
        exhaust::uncovered_union_members(
            &covered_pairs,
            &resolved_members,
            &sv_ctors,
            &mut |name, args| self.resolve_adt_ctors_for_exhaust(name, args),
        )
        .map_err(|()| {
            Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            )
        })
    }

    fn check_untagged_record_union_overlap_for_pat(
        &self,
        pat: &Pattern<UniqueSymbol>,
        remaining: &[Ty],
        span: &Span,
    ) -> Result<(), Syntax> {
        let (pat_rec_name, pat_fields) = match pat {
            Pattern::Record {
                name: Some(name),
                fields,
                ..
            } => (name.as_str(), fields.as_slice()),
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                return self.check_untagged_record_union_overlap_for_pat(
                    &inner.item,
                    remaining,
                    span,
                );
            }
            _ => return Ok(()),
        };
        // Struct-variant ADT constructors carry a runtime tag (`Data::Label`) and
        // are always distinguishable in union matches.
        if self.is_struct_variant_ctor(pat_rec_name) {
            return Ok(());
        }
        if !matches!(
            self.scopes.type_defs.get(pat_rec_name),
            Some(TypeDef::Record(_))
        ) {
            return Ok(());
        }
        for other in remaining {
            if matches!(
                self.prune_ty(other),
                Ty::Named(ref on, _) if self.pat_record_matches_named(Some(pat_rec_name), on)
            ) {
                continue;
            }
            if self.ty_overlaps_untagged_record_pattern(other, pat_fields, 0) {
                let other_disp = self.resolve_ty(other);
                return Err(Syntax::error(
                    &format!(
                        "Cannot distinguish nominal record `{}` from `{}` in union `match`: records have no runtime type tag and all matched fields overlap",
                        pat_rec_name, other_disp
                    ),
                    span,
                )
                .with_hint(format!(
                    "wrap overlapping records in a tagged `type` variant (e.g. `type Value = | A {} | B {}`) or include a distinguishing field",
                    pat_rec_name, other_disp
                )));
            }
        }
        Ok(())
    }

    fn ty_overlaps_untagged_record_pattern(
        &self,
        ty: &Ty,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        match self.prune_ty(ty) {
            Ty::Named(ref on, _) => match self.lookup_canonical_type_def(on) {
                Some(TypeDef::Record(orec)) => {
                    if orec.is_opaque && orec.sealed {
                        return true;
                    }
                    pat_fields
                        .iter()
                        .all(|(k, _)| orec.fields.iter().any(|(ok, _)| ok == k))
                }
                Some(TypeDef::Adt(_)) => false,
                Some(TypeDef::Alias { target, .. })
                | Some(TypeDef::Contract { base: target, .. }) => {
                    self.portable_ty_overlaps_record_pattern(target, pat_fields, depth + 1)
                }
                None => false,
            },
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                tail.is_some() || pat_fields.iter().all(|(k, _)| fields.contains_key(k))
            }
            Ty::Union(ms) | Ty::Intersection(ms) => ms
                .iter()
                .any(|m| self.ty_overlaps_untagged_record_pattern(m, pat_fields, depth + 1)),
            Ty::Var(_) | Ty::Skolem(_, _) => true,
            _ => false,
        }
    }

    fn portable_ty_overlaps_record_pattern(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > 16 {
            return true;
        }
        match te {
            PortableTypeExpr::Record { fields, open } => {
                *open || pat_fields.iter().all(|(k, _)| fields.iter().any(|(ok, _)| ok == k))
            }
            PortableTypeExpr::Named(name, _) => match self.lookup_canonical_type_def(name) {
                Some(TypeDef::Record(orec)) => {
                    if orec.is_opaque && orec.sealed {
                        return true;
                    }
                    pat_fields
                        .iter()
                        .all(|(k, _)| orec.fields.iter().any(|(ok, _)| ok == k))
                }
                Some(TypeDef::Adt(_)) => false,
                Some(TypeDef::Alias { target, .. })
                | Some(TypeDef::Contract { base: target, .. }) => {
                    self.portable_ty_overlaps_record_pattern(target, pat_fields, depth + 1)
                }
                None => false,
            },
            PortableTypeExpr::Union(ms) | PortableTypeExpr::Intersection(ms) => ms
                .iter()
                .any(|m| self.portable_ty_overlaps_record_pattern(m, pat_fields, depth + 1)),
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_overlaps_record_pattern(ty, pat_fields, depth + 1)
            }
            PortableTypeExpr::Var(_) | PortableTypeExpr::Wildcard => true,
            _ => false,
        }
    }

    fn pat_record_matches_named(&self, pat_rec_name: Option<&str>, ty_name: &str) -> bool {
        let Some(pn) = pat_rec_name else {
            return false;
        };
        if let Some(def) = self.scopes.type_defs.get(pn) {
            self.named_types_match(def.qualified_name(), ty_name)
        } else if let Some(adt_name) = self.scopes.ctor_to_adt.get(pn) {
            if let Some(def) = self.scopes.type_defs.get(adt_name) {
                self.named_types_match(def.qualified_name(), ty_name)
            } else {
                self.named_types_match(adt_name, ty_name)
            }
        } else {
            self.named_types_match(pn, ty_name)
        }
    }

    /// Filters `remaining` union members to those structurally compatible with
    /// `pat`, returning `None` only for wildcard/symbol/unclassified patterns.
    pub(in crate::compiler::unify) fn filter_union_for_pattern(
        &self,
        remaining: &[Ty],
        pat: &Pattern<UniqueSymbol>,
    ) -> Option<Vec<Ty>> {
        match pat {
            Pattern::Record {
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => {
                let req_fields: Vec<(&str, &Pattern<UniqueSymbol>)> = pat_fields
                    .iter()
                    .map(|(k, p)| (k.as_str(), &p.item))
                    .collect();
                let matched = remaining
                    .iter()
                    .filter(|m| match self.prune_ty(m) {
                        Ty::Named(n, _) => {
                            if pat_rec_name.is_some() {
                                self.pat_record_matches_named(pat_rec_name.as_deref(), &n)
                            } else {
                                matches!(
                                    self.lookup_canonical_type_def(&n),
                                    Some(TypeDef::Record(rdef))
                                        if !(rdef.is_opaque && rdef.sealed)
                                            && req_fields.iter().all(|(k, _)| {
                                                rdef.fields.iter().any(|(ok, _)| ok == k)
                                            })
                                )
                            }
                        }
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
                            self.lookup_canonical_type_def(&adt_name),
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
    pub(in crate::compiler::unify) fn synthesize_pattern_target_ty(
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
                        match self.prune_ty(m) {
                            Ty::Record(row) => {
                                let (rec_fields, _) = self.flatten_field_row(&row);
                                if let Some(ft) = rec_fields.get(k) {
                                    vals.push(ft.clone());
                                } else {
                                    vals.push(self.fresh_ty_var(VarKind::Any));
                                }
                            }
                            Ty::Named(n, args) => {
                                let dummy_span =
                                    Span::point(&crate::common::Source::source(""), 0);
                                if let Ok(Some((rec_fields, false))) =
                                    self.resolve_named_record_fields(&n, &args, &dummy_span)
                                {
                                    if let Some(ft) = rec_fields.get(k) {
                                        vals.push(ft.clone());
                                    } else {
                                        vals.push(self.fresh_ty_var(VarKind::Any));
                                    }
                                }
                            }
                            _ => {}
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
    pub(in crate::compiler::unify) fn infer_set_match_hybrid(
        &mut self,
        scrut_ty: Ty,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut remaining = self.resolve_ty(&scrut_ty);
        let mut result_ty: Option<Ty> = expected.cloned();
        let in_inter = self.trackers.intersection_arm_ctx.is_some();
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
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let body_res = self.with_decl_scope(|u| {
                            let g_ty = u.infer(guard, eff)?;
                            u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                            let prev_inp = u.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                c.active_input.replace(matched.clone())
                            });
                            u.scopes.env.insert(*sym, Scheme::mono(matched.clone()));
                            let res = u.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                            if let (Some(ctx), Some(old)) =
                                (u.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                            {
                                ctx.active_input = old;
                            }
                            res
                        });
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(*sym, old);
                            }
                            None => {
                                self.scopes.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                result_ty = Some(match result_ty.take() {
                                    Some(prev) => {
                                        self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                    }
                                    None => body_ty,
                                });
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
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let body_res = self.with_decl_scope(|u| {
                            let g_ty = u.infer(guard, eff)?;
                            u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                            let prev_inp = u.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                c.active_input.replace(matched.clone())
                            });
                            u.scopes.env.insert(*sym, Scheme::mono(matched.clone()));
                            let res = u.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                            if let (Some(ctx), Some(old)) =
                                (u.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                            {
                                ctx.active_input = old;
                            }
                            res
                        });
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(*sym, old);
                            }
                            None => {
                                self.scopes.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                result_ty = Some(match result_ty.take() {
                                    Some(prev) => {
                                        self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                    }
                                    None => body_ty,
                                });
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
                        let prev_state = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                c.active_input.replace(remaining.clone()),
                                c.catchall_pat_span.replace(arm.pattern.span.clone()),
                            )
                        });
                        let body_res =
                            self.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                        if let (Some(ctx), Some((old_inp, old_pat))) =
                            (self.trackers.intersection_arm_ctx.as_mut(), prev_state)
                        {
                            ctx.active_input = old_inp;
                            ctx.catchall_pat_span = old_pat;
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                result_ty = Some(match result_ty.take() {
                                    Some(prev) => {
                                        self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                    }
                                    None => body_ty,
                                });
                            }
                        }
                        remaining = Ty::Never;
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(remaining.clone()));
                        let prev_state = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                c.active_input.replace(remaining.clone()),
                                c.catchall_pat_span.replace(arm.pattern.span.clone()),
                            )
                        });
                        let body_res =
                            self.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                        if let (Some(ctx), Some((old_inp, old_pat))) =
                            (self.trackers.intersection_arm_ctx.as_mut(), prev_state)
                        {
                            ctx.active_input = old_inp;
                            ctx.catchall_pat_span = old_pat;
                        }
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(*sym, old);
                            }
                            None => {
                                self.scopes.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            if in_inter {
                                inter_inferred_outputs.push(body_ty);
                            } else {
                                result_ty = Some(match result_ty.take() {
                                    Some(prev) => {
                                        self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                    }
                                    None => body_ty,
                                });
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
                let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                    c.active_input.replace(matched.clone())
                });
                let arm_res = self.with_decl_scope(|u| -> Result<Ty, Syntax> {
                    if let Some(guard) = &arm.guard {
                        let g_ty = u.infer(guard, eff)?;
                        u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                    }
                    match expected {
                        Some(exp) => {
                            u.check_expr(&arm.body, exp, eff)?;
                            Ok(exp.clone())
                        }
                        None if in_inter => u.refine_expr_ty_shallow(&arm.body, eff),
                        None => u.infer(&arm.body, eff),
                    }
                });
                if let (Some(ctx), Some(old)) = (self.trackers.intersection_arm_ctx.as_mut(), prev_inp) {
                    ctx.active_input = old;
                }
                let body_ty = arm_res?;
                if expected.is_none() {
                    if in_inter {
                        inter_inferred_outputs.push(body_ty);
                    } else {
                        result_ty = Some(match result_ty.take() {
                            Some(prev) => self.join_effect_types(&prev, &body_ty, &arm.body.span)?,
                            None => body_ty,
                        });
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
                        saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(ty))));
                    }
                    let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                        c.active_input.replace(matched.clone())
                    });
                    let arm_res = self.with_decl_scope(|u| -> Result<Ty, Syntax> {
                        if let Some(guard) = &arm.guard {
                            let g_ty = u.infer(guard, eff)?;
                            u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                        }
                        match expected {
                            Some(exp) => {
                                u.check_expr(&arm.body, exp, eff)?;
                                Ok(exp.clone())
                            }
                            None if in_inter => u.refine_expr_ty_shallow(&arm.body, eff),
                            None => u.infer(&arm.body, eff),
                        }
                    });
                    if let (Some(ctx), Some(old)) = (self.trackers.intersection_arm_ctx.as_mut(), prev_inp) {
                        ctx.active_input = old;
                    }
                    for (sym, prev) in saved {
                        match prev {
                            Some(old) => {
                                self.scopes.env.insert(sym, old);
                            }
                            None => {
                                self.scopes.env.remove(&sym);
                            }
                        }
                    }
                    let body_ty = arm_res?;
                    if expected.is_none() {
                        if in_inter {
                            inter_inferred_outputs.push(body_ty);
                        } else {
                            result_ty = Some(match result_ty.take() {
                                Some(prev) => {
                                    self.join_effect_types(&prev, &body_ty, &arm.body.span)?
                                }
                                None => body_ty,
                            });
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
            self.check_untagged_record_union_overlap_for_pat(
                &arm.pattern.item,
                &cands,
                &arm.pattern.span,
            )?;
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
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(ty))));
            }
            let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                c.active_input.replace(target_ty.clone())
            });
            let arm_res = self.with_decl_scope(|u| -> Result<Ty, Syntax> {
                if let Some(guard) = &arm.guard {
                    let g_ty = u.infer(guard, eff)?;
                    u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                }
                match expected {
                    Some(exp) => {
                        u.check_expr(&arm.body, exp, eff)?;
                        Ok(exp.clone())
                    }
                    None if in_inter => u.refine_expr_ty_shallow(&arm.body, eff),
                    None => u.infer(&arm.body, eff),
                }
            });
            if let (Some(ctx), Some(old)) = (self.trackers.intersection_arm_ctx.as_mut(), prev_inp) {
                ctx.active_input = old;
            }
            for (sym, prev) in saved {
                match prev {
                    Some(old) => {
                        self.scopes.env.insert(sym, old);
                    }
                    None => {
                        self.scopes.env.remove(&sym);
                    }
                }
            }
            let body_ty = arm_res?;
            if expected.is_none() {
                if in_inter {
                    inter_inferred_outputs.push(body_ty);
                } else {
                    result_ty = Some(match result_ty.take() {
                        Some(prev) => self.join_effect_types(&prev, &body_ty, &arm.body.span)?,
                        None => body_ty,
                    });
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
                    let sv_ctors = self.struct_variant_ctor_names();
                    if let Ok(uncovered) = exhaust::uncovered_union_members(
                        &covered_pairs,
                        &rem_members,
                        &sv_ctors,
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
            if let Some(ref ctx) = self.trackers.intersection_arm_ctx {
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
        Ok(result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
    }

    /// Sound, type-aware irrefutability check: returns `true` only when `pat` is
    /// guaranteed to match EVERY runtime value of type `ty`.
    ///
    /// Crucially, `Pattern::Lit(Lit::Unit)` is irrefutable ONLY against `Ty::Unit`,
    /// never against a union like `Int | ()`.
    pub(in crate::compiler::unify) fn is_irrefutable_for_ty(&mut self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> bool {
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
                name: pat_rec_name,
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
                Ty::Named(ref n, ref args) => {
                    if pat_rec_name.is_some()
                        && !self.pat_record_matches_named(pat_rec_name.as_deref(), n)
                    {
                        return false;
                    }
                    if let Some(ctor_name) = pat_rec_name.as_deref() {
                        if self.is_struct_variant_ctor(ctor_name) {
                            let Some(TypeDef::Adt(adt)) = self.lookup_canonical_type_def(n) else {
                                return false;
                            };
                            if adt.constructors.len() != 1
                                || !adt.constructors.contains_key(ctor_name)
                                || (adt.is_opaque && adt.sealed)
                            {
                                return false;
                            }
                            return pat_fields
                                .iter()
                                .all(|(_, p)| matches!(p.item, Pattern::Symbol(_) | Pattern::Wildcard));
                        }
                    }
                    let dummy_span = Span::point(&crate::common::Source::source(""), 0);
                    if let Ok(Some((rec_fields, is_sealed))) =
                        self.resolve_named_record_fields(n, args, &dummy_span)
                    {
                        if is_sealed {
                            return false;
                        }
                        return pat_fields.iter().all(|(k, p)| {
                            rec_fields
                                .get(k)
                                .is_some_and(|ft| self.is_irrefutable_for_ty(&p.item, ft))
                        });
                    }
                    let Some(unsealed) = self.unseal_opaque_alias_ty(n, args) else {
                        return false;
                    };
                    match self.prune_ty(&unsealed) {
                        Ty::Record(row) => {
                            let (rec_fields, _) = self.flatten_field_row(&row);
                            pat_fields.iter().all(|(k, p)| {
                                rec_fields
                                    .get(k)
                                    .is_some_and(|ft| self.is_irrefutable_for_ty(&p.item, ft))
                            })
                        }
                        _ => false,
                    }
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

pub(super) fn is_bool_lit(sst: &SST, expected: bool) -> bool {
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
        SST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => match &inner.item {
            SST::Base(Base::Lit(Lit::Integer(n))) => Some(Ty::singleton_int(*n)),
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
