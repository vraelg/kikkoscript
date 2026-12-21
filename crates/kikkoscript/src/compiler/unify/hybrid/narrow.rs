use crate::{
    common::{
        Lit,
        Span, Spanned,
        EffectRow, FieldRow, RowVarId, Scheme, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        exhaust::{self, ArmGuardKind},
        interface::PortableTypeExpr,
        syntax::{Note, Syntax},
        unify::{TyVarState, TypeDef, Unifier, MAX_UNIFY_STEPS},
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, MatchArm, Pattern, UnaryOp, SST},
    },
};

use super::{
    subtype::{PortableRepArg, RepWalkCtx, REP_WALK_MAX_DEPTH},
    AtomicGuard, GuardNarrowing, TypePred,
};

/// Compact per-arm guard coverage tag storing DAG-shared union members
/// so multi-hundred-arm union matches never flatten boxed `Ty::Var`
/// DAG subtrees per arm while still tracking members split when an
/// initially-unbound `Ty::Var` links to a `Ty::Union` mid-match.
enum LocalGuardKind {
    Normal,
    PureTypeGuard(Vec<Ty>),
    PartialTypeGuard(Vec<Ty>),
}

fn unwrap_exhaust_pat_wrappers(mut pat: &Pattern<UniqueSymbol>) -> &Pattern<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => pat = &inner.item,
            other => return other,
        }
    }
}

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
        let boxed_target = self.box_mono_ty(Ty::union(target_members));
        self.scopes.env
            .insert(guard.sym, Scheme::mono(boxed_target));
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
                let orig_ty = self.prune_ty(&orig_scheme.ty);
                let set_mode =
                    self.trackers.intersection_arm_ctx.is_some() || self.ty_contains_union(&orig_ty);
                if set_mode {
                    let narrowed = self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, negated);
                    if !matches!(narrowed, Ty::Never) {
                        let boxed = self.box_mono_ty(narrowed);
                        if let Some(old) = self.scopes.env.insert(sym, Scheme::mono(boxed)) {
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
        self.with_decl_scope_and_effects_ty(eff, &expr.span, |u| match expected {
            Some(exp) => u.check_expr(expr, exp, eff).map(|()| exp.clone()),
            None if in_inter => u.refine_expr_ty_shallow(expr, eff),
            None => u.infer(expr, eff),
        })
    }

    /// `x != lit` guards, plus dead-branch skipping inside Castagna intersection arms.
    #[inline(never)]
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

        if let Some((sym, lit_ty, negated)) = self.extract_eq_literal_guard(cond) {
            if let Some(res) = self.infer_if_eq_lit_guard(
                sym, lit_ty, negated, then_b, else_b, expected, eff, span,
            )? {
                return Ok(res);
            }
        }

        if let Some(narrowing) = self.extract_guard_narrowing(cond) {
            return self.infer_if_pred_guard(narrowing, then_b, else_b, expected, eff, span);
        }

        self.infer_if_plain(then_b, else_b, expected, eff, span)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_if_eq_lit_guard(
        &mut self,
        sym: UniqueSymbol,
        lit_ty: Ty,
        negated: bool,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        if self.scopes.mutable_symbols.contains(&sym) {
            return Ok(None);
        }
        let Some(orig_scheme) = self.scopes.env.get(&sym).cloned() else {
            return Ok(None);
        };
        let orig_ty = self.prune_ty(&orig_scheme.ty);
        let in_inter = self.trackers.intersection_arm_ctx.is_some();
        let set_mode = in_inter
            || self.ty_contains_union(&orig_ty)
            || expected.is_some_and(|e| self.ty_contains_union(e));
        if !set_mode {
            // Stay in pure Hindley-Milner mode so `if n == 0` never
            // contaminates unannotated container keys with `Int & not 0`.
            return Ok(None);
        }
        let (then_ty_sym, else_ty_sym) = if negated {
            (
                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, true),
                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, false),
            )
        } else {
            (
                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, false),
                self.narrow_ty_by_exact_lit(&orig_ty, &lit_ty, true),
            )
        };
        let check_then = !in_inter || !matches!(then_ty_sym, Ty::Never);
        let check_else = !in_inter || !matches!(else_ty_sym, Ty::Never);

        let mut then_out: Option<Ty> = None;
        if check_then {
            let boxed_then = self.box_mono_ty(then_ty_sym);
            let prev_inp = self
                .trackers
                .intersection_arm_ctx
                .as_mut()
                .map(|c| c.active_input.replace(boxed_then.clone()));
            self.scopes.env.insert(sym, Scheme::mono(boxed_then));
            let res = self.infer_or_check_scoped_branch(then_b, expected, eff, false);
            self.scopes.env.insert(sym, orig_scheme.clone());
            if let (Some(ctx), Some(old)) =
                (self.trackers.intersection_arm_ctx.as_mut(), prev_inp)
            {
                ctx.active_input = old;
            }
            then_out = Some(res?);
        }
        let mut else_out: Option<Ty> = None;
        if check_else {
            let boxed_else = self.box_mono_ty(else_ty_sym);
            let prev_inp = self
                .trackers
                .intersection_arm_ctx
                .as_mut()
                .map(|c| c.active_input.replace(boxed_else.clone()));
            self.scopes.env.insert(sym, Scheme::mono(boxed_else));
            let res = self.infer_or_check_scoped_branch(else_b, expected, eff, false);
            self.scopes.env.insert(sym, orig_scheme);
            if let (Some(ctx), Some(old)) =
                (self.trackers.intersection_arm_ctx.as_mut(), prev_inp)
            {
                ctx.active_input = old;
            }
            else_out = Some(res?);
        }
        let out = match (then_out, else_out) {
            (Some(t), Some(e)) => {
                if expected.is_none() {
                    self.join_effect_types(&t, &e, span)?
                } else {
                    t
                }
            }
            (Some(t), None) => t,
            (None, Some(e)) => e,
            (None, None) => expected.cloned().unwrap_or(Ty::Never),
        };
        Ok(Some(out))
    }

    #[inline(never)]
    fn infer_if_pred_guard(
        &mut self,
        narrowing: GuardNarrowing,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if self.trackers.intersection_arm_ctx.is_some()
            && narrowing.then_guards.len() == 1
            && narrowing.else_guard.is_some()
        {
            let (g, _) = narrowing.then_guards[0];
            if !self.scopes.mutable_symbols.contains(&g.sym) {
                if let Some(orig_scheme) = self.scopes.env.get(&g.sym).cloned() {
                    let orig_ty = self.prune_ty(&orig_scheme.ty);
                    let then_sym_ty = self.narrow_set_by_pred(&orig_ty, g.pred, g.negated);
                    let else_sym_ty = self.narrow_set_by_pred(&orig_ty, g.pred, !g.negated);
                    let mut then_out: Option<Ty> = None;
                    if !matches!(then_sym_ty, Ty::Never) {
                        let boxed_then = self.box_mono_ty(then_sym_ty);
                        let prev_inp = self
                            .trackers
                            .intersection_arm_ctx
                            .as_mut()
                            .map(|c| c.active_input.replace(boxed_then.clone()));
                        self.scopes.env.insert(g.sym, Scheme::mono(boxed_then));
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
                        let boxed_else = self.box_mono_ty(else_sym_ty);
                        let prev_inp = self
                            .trackers
                            .intersection_arm_ctx
                            .as_mut()
                            .map(|c| c.active_input.replace(boxed_else.clone()));
                        self.scopes.env.insert(g.sym, Scheme::mono(boxed_else));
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
        Ok(then_ty)
    }

    #[inline(never)]
    fn infer_if_plain(
        &mut self,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if let Some(exp) = expected {
            self.with_decl_scope_and_effects_unit(exp, eff, &then_b.span, |u| {
                u.check_expr(then_b, exp, eff)
            })?;
            self.with_decl_scope_and_effects_unit(exp, eff, &else_b.span, |u| {
                u.check_expr(else_b, exp, eff)
            })?;
            Ok(exp.clone())
        } else {
            let then_ty = self.with_decl_scope_and_effects_ty(eff, &then_b.span, |u| {
                u.infer(then_b, eff)
            })?;
            let else_ty = self.with_decl_scope_and_effects_ty(eff, &else_b.span, |u| {
                u.infer(else_b, eff)
            })?;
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
        // Keep union members DAG-preserved via shallow union expansion instead of
        // eagerly flattening boxed `Ty::Var` subtrees through `resolve_ty`.
        let mut initial_members: Vec<Ty> = Vec::with_capacity(scrut_members.len());
        let mut init_visited: HashSet<TyVarId> = HashSet::new();
        for m in &scrut_members {
            self.push_shallow_union_members(&mut initial_members, m, 0, &mut init_visited, span)?;
        }
        let mut remaining = initial_members.clone();
        let mut result_ty: Option<Ty> = expected.cloned();

        let mut guard_kinds: Vec<LocalGuardKind> = Vec::with_capacity(arms.len());
        let mut covered_arm_indices: Vec<usize> = Vec::new();

        for (arm_idx, arm) in arms.iter().enumerate() {
            // Expand any top-level `Ty::Var` that linked to a `Ty::Union` during
            // an earlier arm while keeping non-union compound `Ty::Var`s boxed.
            let mut expanded_rem: Vec<Ty> = Vec::with_capacity(remaining.len());
            let mut arm_visited: HashSet<TyVarId> = HashSet::new();
            for m in &remaining {
                self.push_shallow_union_members(
                    &mut expanded_rem,
                    m,
                    0,
                    &mut arm_visited,
                    &arm.pattern.span,
                )?;
            }
            remaining = expanded_rem;
            if remaining.is_empty() {
                return Err(Syntax::error(
                    "Unreachable match arm: all union members have already been covered",
                    &arm.pattern.span,
                ));
            }
            let step_rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let mut rem_cost = 1usize;
            for m in &remaining {
                rem_cost = rem_cost.saturating_add(crate::common::ty_node_count_capped(
                    m,
                    step_rem.saturating_add(1).saturating_sub(rem_cost),
                ));
                if rem_cost > step_rem {
                    break;
                }
            }
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(rem_cost);
            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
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
                        let mut def_covered = remaining.clone();
                        for (g, g_span) in &matching_guards {
                            let (m, r) = self.partition_union_by_pred(&cur_matched, g.pred);
                            let chosen = if g.negated { r } else { m };
                            if chosen.is_empty() {
                                return Err(Syntax::error(
                                    "Unreachable match arm: no remaining union member matches this type guard",
                                    g_span,
                                ));
                            }
                            cur_matched = chosen;
                            def_covered.retain(|mem| {
                                let (may_match, may_fail) = self.ty_pred_outcome(mem, g.pred);
                                if g.negated {
                                    !may_match && may_fail
                                } else {
                                    may_match && !may_fail
                                }
                            });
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
                        let orig_for_guard = self.box_mono_ty(Ty::union(remaining.clone()));
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(orig_for_guard));
                        let body_res = self.with_decl_scope_and_effects_ty(
                            eff,
                            &arm.body.span,
                            |u| {
                                let g_ty = u.infer(guard, eff)?;
                                u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                                let boxed_matched = u.box_mono_ty(Ty::union(cur_matched.clone()));
                                u.scopes
                                    .env
                                    .insert(*sym, Scheme::mono(boxed_matched));
                                u.infer_or_check_scoped_branch(&arm.body, expected, eff, false)
                            },
                        );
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
                        if is_pure_type_guard && !def_covered.is_empty() {
                            guard_kinds.push(LocalGuardKind::PureTypeGuard(def_covered));
                            covered_arm_indices.push(arm_idx);
                            remaining = self.recompute_remaining_union(
                                &initial_members,
                                arms,
                                &guard_kinds,
                                &covered_arm_indices,
                                span,
                            )?;
                        } else {
                            guard_kinds.push(LocalGuardKind::PartialTypeGuard(cur_matched));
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
                        guard_kinds.push(LocalGuardKind::Normal);
                        covered_arm_indices.push(arm_idx);
                        remaining.clear();
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let cur_ty = self.box_mono_ty(Ty::union(remaining.clone()));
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
                        guard_kinds.push(LocalGuardKind::Normal);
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
                let boxed = self.box_mono_ty(ty);
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
            }
            let arm_res = self.with_decl_scope_and_effects_ty(
                eff,
                &arm.body.span,
                |u| -> Result<Ty, Syntax> {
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
                },
            );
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
                    LocalGuardKind::PureTypeGuard(opaque_ms)
                } else {
                    LocalGuardKind::Normal
                }
            } else {
                LocalGuardKind::Normal
            };
            let contributes = matches!(arm_kind, LocalGuardKind::PureTypeGuard(_))
                || (matches!(arm_kind, LocalGuardKind::Normal) && arm.guard.is_none());
            guard_kinds.push(arm_kind);
            if contributes {
                covered_arm_indices.push(arm_idx);
                remaining = self.recompute_remaining_union(
                    &initial_members,
                    arms,
                    &guard_kinds,
                    &covered_arm_indices,
                    span,
                )?;
            }
        }

        // Run unified Maranget redundancy and exhaustiveness verification over
        // the pattern-guided pruned union scrutinee and recorded arm guard kinds.
        let normal_pats: Vec<&Pattern<UniqueSymbol>> = arms
            .iter()
            .zip(guard_kinds.iter())
            .filter_map(|(arm, kind)| {
                matches!(kind, LocalGuardKind::Normal).then_some(&arm.pattern.item)
            })
            .collect();
        let mut effective_members: Vec<Ty> = Vec::with_capacity(initial_members.len());
        let mut eff_visited: HashSet<TyVarId> = HashSet::new();
        for m in &initial_members {
            self.push_shallow_union_members(&mut effective_members, m, 0, &mut eff_visited, span)?;
        }
        let mut pruned_members: Vec<Ty> = Vec::with_capacity(effective_members.len());
        for m in &effective_members {
            pruned_members.push(self.prune_ty_for_exhaust_patterns(m, &normal_pats, span)?);
        }
        let mut exhaust_guard_kinds: Vec<ArmGuardKind> = Vec::with_capacity(guard_kinds.len());
        for k in &guard_kinds {
            exhaust_guard_kinds.push(self.materialize_guard_kind(
                k,
                &effective_members,
                &pruned_members,
                &normal_pats,
                span,
            )?);
        }
        let mut flat_scrut_members: Vec<Ty> = Vec::with_capacity(pruned_members.len());
        for pm in pruned_members {
            Self::push_flattened_union_members(&mut flat_scrut_members, pm);
        }
        let resolved_scrut = Ty::union(flat_scrut_members);
        let mut lookup = self.exhaust_lookup();
        exhaust::check_match_with_guards(
            arms,
            &exhaust_guard_kinds,
            &resolved_scrut,
            span,
            &mut lookup,
        )?;
        if lookup.budget_hit {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                span,
            ));
        }

        Ok(result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
    }

    /// Expands only top-level `Ty::Var` links that resolved to `Ty::Union` or
    /// `Ty::Never`, keeping non-union compound `Ty::Var` boxes untouched in O(1),
    /// memoized across shared DAG variables and metered against `MAX_UNIFY_STEPS`.
    fn push_shallow_union_members(
        &mut self,
        out: &mut Vec<Ty>,
        ty: &Ty,
        depth: usize,
        visited: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        Self::push_shallow_union_members_inner(
            &self.arena.ty_vars,
            &mut self.limits.unify_steps,
            out,
            ty,
            depth,
            visited,
            span,
        )
    }

    fn push_shallow_union_members_inner(
        ty_vars: &[TyVarState],
        unify_steps: &mut usize,
        out: &mut Vec<Ty>,
        ty: &Ty,
        depth: usize,
        visited: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        if depth > 64 {
            if !out.contains(ty) {
                out.push(ty.clone());
            }
            return Ok(());
        }
        let mut cur = ty;
        let mut hops = 0usize;
        while let Ty::Var(id) = cur {
            if !visited.insert(*id) {
                return Ok(());
            }
            hops += 1;
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                    span,
                ));
            }
            if hops > 256 {
                break;
            }
            match ty_vars.get(id.0) {
                Some(TyVarState::Link(next)) => cur = next,
                _ => break,
            }
        }
        match cur {
            Ty::Never => {}
            Ty::Union(ms) => {
                for m in ms {
                    Self::push_shallow_union_members_inner(
                        ty_vars,
                        unify_steps,
                        out,
                        m,
                        depth + 1,
                        visited,
                        span,
                    )?;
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
            | Ty::Singleton(_) => {
                if !out.contains(cur) {
                    out.push(cur.clone());
                }
            }
            _ => {
                if !out.contains(ty) {
                    out.push(ty.clone());
                }
            }
        }
        Ok(())
    }

    fn push_flattened_union_members(out: &mut Vec<Ty>, ty: Ty) {
        match ty {
            Ty::Never => {}
            Ty::Union(ms) => {
                for m in ms {
                    Self::push_flattened_union_members(out, m);
                }
            }
            other => {
                if !out.contains(&other) {
                    out.push(other);
                }
            }
        }
    }

    fn materialize_guard_members(
        &mut self,
        tys: &[Ty],
        effective_members: &[Ty],
        pruned_members: &[Ty],
        normal_pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let mut matched = Vec::with_capacity(tys.len());
        let mut visited: HashSet<TyVarId> = HashSet::new();
        for t in tys {
            if let Some(idx) = effective_members.iter().position(|orig| orig == t) {
                Self::push_flattened_union_members(&mut matched, pruned_members[idx].clone());
                continue;
            }
            let mut sub_parts = Vec::new();
            self.push_shallow_union_members(&mut sub_parts, t, 0, &mut visited, span)?;
            for sub in sub_parts {
                if let Some(idx) = effective_members.iter().position(|orig| orig == &sub) {
                    Self::push_flattened_union_members(&mut matched, pruned_members[idx].clone());
                } else {
                    let pruned = self.prune_ty_for_exhaust_patterns(&sub, normal_pats, span)?;
                    Self::push_flattened_union_members(&mut matched, pruned);
                }
            }
        }
        Ok(matched)
    }

    fn materialize_guard_kind(
        &mut self,
        kind: &LocalGuardKind,
        effective_members: &[Ty],
        pruned_members: &[Ty],
        normal_pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<ArmGuardKind, Syntax> {
        match kind {
            LocalGuardKind::Normal => Ok(ArmGuardKind::Normal),
            LocalGuardKind::PureTypeGuard(tys) => Ok(ArmGuardKind::PureTypeGuard(
                self.materialize_guard_members(
                    tys,
                    effective_members,
                    pruned_members,
                    normal_pats,
                    span,
                )?,
            )),
            LocalGuardKind::PartialTypeGuard(tys) => Ok(ArmGuardKind::PartialTypeGuard(
                self.materialize_guard_members(
                    tys,
                    effective_members,
                    pruned_members,
                    normal_pats,
                    span,
                )?,
            )),
        }
    }

    fn recompute_remaining_union(
        &mut self,
        initial_members: &[Ty],
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        guard_kinds: &[LocalGuardKind],
        covered_arm_indices: &[usize],
        span: &Span,
    ) -> Result<Vec<Ty>, Syntax> {
        let normal_pats: Vec<&Pattern<UniqueSymbol>> = covered_arm_indices
            .iter()
            .filter_map(|&idx| {
                matches!(guard_kinds[idx], LocalGuardKind::Normal).then_some(&arms[idx].pattern.item)
            })
            .collect();
        let mut effective_members: Vec<Ty> = Vec::with_capacity(initial_members.len());
        let mut rem_visited: HashSet<TyVarId> = HashSet::new();
        for m in initial_members {
            self.push_shallow_union_members(&mut effective_members, m, 0, &mut rem_visited, span)?;
        }
        let mut pruned_members: Vec<Ty> = Vec::with_capacity(effective_members.len());
        for m in &effective_members {
            pruned_members.push(self.prune_ty_for_exhaust_patterns(m, &normal_pats, span)?);
        }
        let mut flat_members: Vec<Ty> = Vec::with_capacity(pruned_members.len());
        for pm in &pruned_members {
            Self::push_flattened_union_members(&mut flat_members, pm.clone());
        }
        let mut materialized: Vec<ArmGuardKind> = Vec::with_capacity(covered_arm_indices.len());
        for &idx in covered_arm_indices {
            materialized.push(self.materialize_guard_kind(
                &guard_kinds[idx],
                &effective_members,
                &pruned_members,
                &normal_pats,
                span,
            )?);
        }
        let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> = covered_arm_indices
            .iter()
            .zip(materialized.iter())
            .map(|(&idx, gk)| (&arms[idx].pattern.item, gk))
            .collect();
        let mut lookup = self.exhaust_lookup();
        let uncovered = exhaust::uncovered_union_members(&covered_pairs, &flat_members, &mut lookup)
            .map_err(|()| {
                Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    span,
                )
            })?;
        if lookup.budget_hit {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                span,
            ));
        }
        // Keep the DAG-shared `effective_members` entries for every member that
        // still has at least one uncovered component; top-level union-linked
        // `Ty::Var`s were already split into `effective_members` so covered
        // sub-members are dropped accurately.
        let mut still_remaining = Vec::new();
        for (orig, pm) in effective_members.iter().zip(pruned_members.iter()) {
            let mut parts = Vec::new();
            Self::push_flattened_union_members(&mut parts, pm.clone());
            if parts.iter().any(|p| uncovered.contains(p)) {
                still_remaining.push(orig.clone());
            }
        }
        Ok(still_remaining)
    }

    pub(in crate::compiler::unify) fn check_untagged_record_union_overlap_for_pat(
        &self,
        pat: &Pattern<UniqueSymbol>,
        remaining: &[Ty],
        span: &Span,
    ) -> Result<(), Syntax> {
        let rep_remaining: Vec<PortableRepArg> =
            remaining.iter().cloned().map(PortableRepArg::Ty).collect();
        let mut ctx = RepWalkCtx::new();
        self.check_untagged_record_union_overlap_inner(pat, &rep_remaining, span, 0, &mut ctx)
    }

    fn flatten_union_members_for_overlap(
        &self,
        remaining: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Vec<PortableRepArg> {
        use crate::compiler::interface::PortableTypeExpr;
        let mut out = Vec::new();
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            out.extend_from_slice(remaining);
            return out;
        }
        for m in remaining {
            match m {
                PortableRepArg::Ty(t) => match self.prune_ty(t) {
                    Ty::Union(ms) => {
                        let sub: Vec<PortableRepArg> =
                            ms.into_iter().map(PortableRepArg::Ty).collect();
                        out.extend(self.flatten_union_members_for_overlap(&sub, depth + 1, ctx));
                    }
                    other => out.push(PortableRepArg::Ty(other)),
                },
                PortableRepArg::Portable(pe) => match pe {
                    PortableTypeExpr::Union(ms) => {
                        let sub: Vec<PortableRepArg> = ms
                            .iter()
                            .cloned()
                            .map(PortableRepArg::Portable)
                            .collect();
                        out.extend(self.flatten_union_members_for_overlap(&sub, depth + 1, ctx));
                    }
                    PortableTypeExpr::Constrained { ty, .. } => {
                        let sub = [PortableRepArg::Portable((**ty).clone())];
                        out.extend(self.flatten_union_members_for_overlap(&sub, depth + 1, ctx));
                    }
                    other => out.push(PortableRepArg::Portable(other.clone())),
                },
            }
        }
        out
    }

    fn display_rep_arg(&self, arg: &PortableRepArg) -> String {
        use crate::compiler::interface::PortableTypeExpr;
        fn fmt_portable(pe: &PortableTypeExpr, depth: usize) -> String {
            if depth > 6 {
                return "...".to_string();
            }
            match pe {
                PortableTypeExpr::Unit => "()".to_string(),
                PortableTypeExpr::Int => "Int".to_string(),
                PortableTypeExpr::Float => "Float".to_string(),
                PortableTypeExpr::Bool => "Bool".to_string(),
                PortableTypeExpr::String => "String".to_string(),
                PortableTypeExpr::Never => "Never".to_string(),
                PortableTypeExpr::Wildcard => "_".to_string(),
                PortableTypeExpr::Var(i) => format!("t{}", i),
                PortableTypeExpr::LitBool(b) => b.to_string(),
                PortableTypeExpr::LitInt(n) => n.to_string(),
                PortableTypeExpr::LitString(s) => format!("{:?}", s),
                PortableTypeExpr::LitKeyword(k) => format!(":{}", k),
                PortableTypeExpr::List(inner) => format!("[{}]", fmt_portable(inner, depth + 1)),
                PortableTypeExpr::Tuple(xs) => {
                    let parts: Vec<String> =
                        xs.iter().map(|x| fmt_portable(x, depth + 1)).collect();
                    format!("({})", parts.join(", "))
                }
                PortableTypeExpr::Record { fields, open } => {
                    let mut parts: Vec<String> = fields
                        .iter()
                        .map(|(k, v)| format!("{} :: {}", k, fmt_portable(v, depth + 1)))
                        .collect();
                    if *open {
                        parts.push("..".to_string());
                    }
                    format!("{{ {} }}", parts.join(", "))
                }
                PortableTypeExpr::Function { arg, ret, .. } => format!(
                    "{} -> {}",
                    fmt_portable(arg, depth + 1),
                    fmt_portable(ret, depth + 1)
                ),
                PortableTypeExpr::Named(name, args) => {
                    let disp = crate::common::nominal_display_name(name);
                    if args.is_empty() {
                        disp.to_string()
                    } else {
                        let parts: Vec<String> =
                            args.iter().map(|a| fmt_portable(a, depth + 1)).collect();
                        format!("{} {}", disp, parts.join(" "))
                    }
                }
                PortableTypeExpr::Union(ms) => {
                    let parts: Vec<String> =
                        ms.iter().map(|m| fmt_portable(m, depth + 1)).collect();
                    parts.join(" | ")
                }
                PortableTypeExpr::Intersection(ms) => {
                    let parts: Vec<String> =
                        ms.iter().map(|m| fmt_portable(m, depth + 1)).collect();
                    parts.join(" & ")
                }
                PortableTypeExpr::Neg(inner) => format!("not {}", fmt_portable(inner, depth + 1)),
                PortableTypeExpr::Constrained { ty, .. } => fmt_portable(ty, depth + 1),
            }
        }
        match arg {
            PortableRepArg::Ty(t) => format!("{}", self.resolve_ty(t)),
            PortableRepArg::Portable(pe) => fmt_portable(pe, 0),
        }
    }

    fn ty_covers_all_records(&self, ty: &Ty, depth: usize, ctx: &mut RepWalkCtx) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return false;
        }
        match self.prune_ty(ty) {
            // An open record row `{ .. }` carries an instantiable row variable
            // rather than an existential universal record top type, and nominal
            // or sealed opaque records remain distinct.
            Ty::Record(_) => false,
            Ty::Union(ms) => ms
                .iter()
                .any(|m| self.ty_covers_all_records(m, depth + 1, ctx)),
            Ty::Intersection(ms) => {
                !ms.is_empty()
                    && ms
                        .iter()
                        .all(|m| self.ty_covers_all_records(m, depth + 1, ctx))
            }
            Ty::Named(ref n, ref args) => match self.lookup_canonical_type_def(n) {
                Some(TypeDef::Alias {
                    qualified_name,
                    target,
                    is_opaque,
                    sealed,
                    ..
                }) if !(*is_opaque && *sealed) => {
                    if ctx.visited.contains(qualified_name) {
                        return false;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return false;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_ty_covers_all_records(target, &rep_args, depth + 1, ctx);
                    ctx.visited.remove(qualified_name);
                    res
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn portable_ty_covers_all_records(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return false;
        }
        match te {
            PortableTypeExpr::Record { .. } => false,
            PortableTypeExpr::Union(ms) => ms
                .iter()
                .any(|m| self.portable_ty_covers_all_records(m, args, depth + 1, ctx)),
            PortableTypeExpr::Intersection(ms) => {
                !ms.is_empty()
                    && ms
                        .iter()
                        .all(|m| self.portable_ty_covers_all_records(m, args, depth + 1, ctx))
            }
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => self.ty_covers_all_records(t, depth + 1, ctx),
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_covers_all_records(pe, &[], depth + 1, ctx)
                }
                None => false,
            },
            PortableTypeExpr::Named(name, nargs) => match self.lookup_canonical_type_def(name) {
                Some(TypeDef::Alias {
                    qualified_name,
                    target,
                    is_opaque,
                    sealed,
                    ..
                }) if !(*is_opaque && *sealed) => {
                    if ctx.visited.contains(qualified_name) {
                        return false;
                    }
                    let resolved = self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                    ctx.visited.insert(qualified_name.clone());
                    let res =
                        self.portable_ty_covers_all_records(target, &resolved, depth + 1, ctx);
                    ctx.visited.remove(qualified_name);
                    res
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn ty_has_sealed_opaque_record_rep(
        &self,
        ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match self.prune_ty(ty) {
            Ty::Named(ref on, ref args) => match self.lookup_canonical_type_def(on) {
                Some(TypeDef::Record(orec)) => orec.is_opaque && orec.sealed,
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    ctx.visited.insert(qualified_name.clone());
                    let res = self
                        .portable_ty_pred_outcome(target, args, TypePred::Record, depth + 1, ctx)
                        .0;
                    ctx.visited.remove(qualified_name);
                    res
                }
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
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res =
                        self.portable_has_sealed_opaque_record_rep(target, &rep_args, depth + 1, ctx);
                    ctx.visited.remove(qualified_name);
                    res
                }
                _ => false,
            },
            Ty::Union(ms) => ms
                .iter()
                .any(|m| self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx)),
            Ty::Intersection(ms) => {
                ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx))
                    || (ms
                        .iter()
                        .all(|m| self.ty_pred_outcome_inner(m, TypePred::Record, depth + 1, ctx).0)
                        && ms.iter().any(|m| {
                            !matches!(self.prune_ty(m), Ty::Neg(_))
                                && self.ty_has_sealed_opaque_record_rep(m, depth + 1, ctx)
                        }))
            }
            Ty::Neg(inner) => !self.ty_covers_all_records(&inner, depth + 1, ctx),
            _ => false,
        }
    }

    fn portable_has_sealed_opaque_record_rep(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match te {
            PortableTypeExpr::Named(name, nargs) => match self.lookup_canonical_type_def(name) {
                Some(TypeDef::Record(orec)) => orec.is_opaque && orec.sealed,
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    let resolved_args =
                        self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                    ctx.visited.insert(qualified_name.clone());
                    let res = self
                        .portable_ty_pred_outcome_rep(
                            target,
                            &resolved_args,
                            TypePred::Record,
                            depth + 1,
                            ctx,
                        )
                        .0;
                    ctx.visited.remove(qualified_name);
                    res
                }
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
                        return true;
                    }
                    let resolved_args =
                        self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_has_sealed_opaque_record_rep(
                        target,
                        &resolved_args,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    res
                }
                _ => false,
            },
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.ty_has_sealed_opaque_record_rep(t, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_has_sealed_opaque_record_rep(pe, &[], depth + 1, ctx)
                }
                None => false,
            },
            PortableTypeExpr::Union(ms) => ms
                .iter()
                .any(|m| self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx)),
            PortableTypeExpr::Intersection(ms) => {
                ms.is_empty()
                    || ms
                        .iter()
                        .all(|m| self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx))
                    || (ms.iter().all(|m| {
                        self.portable_ty_pred_outcome_rep(m, args, TypePred::Record, depth + 1, ctx)
                            .0
                    }) && ms.iter().any(|m| {
                        !matches!(m, PortableTypeExpr::Neg(_))
                            && self.portable_has_sealed_opaque_record_rep(m, args, depth + 1, ctx)
                    }))
            }
            PortableTypeExpr::Neg(inner) => {
                !self.portable_ty_covers_all_records(inner, args, depth + 1, ctx)
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_has_sealed_opaque_record_rep(ty, args, depth + 1, ctx)
            }
            PortableTypeExpr::Wildcard => true,
            _ => false,
        }
    }

    fn pat_can_match_ty_conservative(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> bool {
        let mut ctx = RepWalkCtx::new();
        self.pat_can_match_ty_conservative_inner(pat, ty, 0, &mut ctx)
    }

    fn pat_can_match_ty_conservative_inner(
        &self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        if let Some(ex) = pattern_exact_ty(pat) {
            return self.ty_exact_lit_outcome_inner(ty, &ex, depth + 1, ctx).0;
        }
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.pat_can_match_ty_conservative_inner(&inner.item, ty, depth + 1, ctx)
            }
            Pattern::Wildcard | Pattern::Symbol(_) => !matches!(self.prune_ty(ty), Ty::Never),
            Pattern::Tuple(elems) => match self.prune_ty(ty) {
                Ty::Tuple(ts) => {
                    ts.len() == elems.len()
                        && elems.iter().zip(ts.iter()).all(|(e, t)| {
                            self.pat_can_match_ty_conservative_inner(&e.item, t, depth + 1, ctx)
                        })
                }
                Ty::Named(ref name, ref args) => match self.lookup_canonical_type_def(name) {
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
                            return true;
                        }
                        let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                            return true;
                        };
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_pat_can_match(pat, target, &rep_args, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => false,
                    None => {
                        let base_name = crate::common::nominal_display_name(name);
                        !matches!(
                            base_name,
                            "UserData" | "Option" | "Result" | "Json" | "II" | "Tcp-Read"
                        )
                    }
                },
                Ty::Union(ms) => ms
                    .iter()
                    .any(|m| self.pat_can_match_ty_conservative_inner(pat, m, depth + 1, ctx)),
                Ty::Intersection(ms) => ms.iter().all(|m| match self.prune_ty(m) {
                    Ty::Neg(_) => true,
                    pos => self.pat_can_match_ty_conservative_inner(pat, &pos, depth + 1, ctx),
                }),
                Ty::Var(id) => {
                    self.record_constraint_of(id).is_none()
                        && matches!(
                            self.arena.ty_vars.get(id.0),
                            None | Some(crate::compiler::unify::TyVarState::Unbound {
                                kind: VarKind::Any | VarKind::DeepMergeClosed,
                                ..
                            })
                        )
                }
                Ty::Skolem(_, _) | Ty::Neg(_) => true,
                _ => false,
            },
            Pattern::List { .. } => {
                self.ty_pred_outcome_inner(ty, TypePred::List, depth + 1, ctx)
                    .0
            }
            Pattern::Label(tag, inner_pat) => match self.prune_ty(ty) {
                Ty::Named(ref adt_name, ref args) => match self.lookup_canonical_type_def(adt_name) {
                    Some(TypeDef::Adt(adt)) => match adt.constructors.get(tag) {
                        Some(Some(payload_te)) => {
                            let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                                return true;
                            };
                            self.portable_pat_can_match(
                                &inner_pat.item,
                                payload_te,
                                &rep_args,
                                depth + 1,
                                ctx,
                            )
                        }
                        Some(None) => true,
                        None => false,
                    },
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
                            return true;
                        }
                        let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                            return true;
                        };
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_pat_can_match(pat, target, &rep_args, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    Some(TypeDef::Record(_)) => false,
                    None => {
                        let base_name = crate::common::nominal_display_name(adt_name);
                        matches!(
                            (base_name, tag.as_str()),
                            ("Option", "Some" | "None") | ("Result", "Ok" | "Err")
                        )
                    }
                },
                Ty::Variant(row) => {
                    let (fields, tail) = self.flatten_field_row(&row);
                    if let Some(pty) = fields.get(tag) {
                        self.pat_can_match_ty_conservative_inner(&inner_pat.item, pty, depth + 1, ctx)
                    } else {
                        tail.is_some()
                    }
                }
                Ty::Union(ms) => ms
                    .iter()
                    .any(|m| self.pat_can_match_ty_conservative_inner(pat, m, depth + 1, ctx)),
                Ty::Intersection(ms) => ms.iter().all(|m| match self.prune_ty(m) {
                    Ty::Neg(_) => true,
                    pos => self.pat_can_match_ty_conservative_inner(pat, &pos, depth + 1, ctx),
                }),
                Ty::Var(id) => {
                    self.record_constraint_of(id).is_none()
                        && matches!(
                            self.arena.ty_vars.get(id.0),
                            None | Some(crate::compiler::unify::TyVarState::Unbound {
                                kind: VarKind::Any | VarKind::DeepMergeClosed,
                                ..
                            })
                        )
                }
                Ty::Skolem(_, _) | Ty::Neg(_) | Ty::Function { .. } => true,
                _ => false,
            },
            Pattern::Record {
                name: Some(cname),
                fields: pat_fields,
                ..
            } if self.is_struct_variant_ctor(cname) => match self.prune_ty(ty) {
                Ty::Named(ref adt_name, ref args) => match self.lookup_canonical_type_def(adt_name) {
                    Some(TypeDef::Adt(adt)) => match adt.constructors.get(cname) {
                        Some(Some(crate::compiler::interface::PortableTypeExpr::Record {
                            fields: ctor_fields,
                            ..
                        })) => {
                            let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                                return true;
                            };
                            pat_fields.iter().all(|(k, sub_p)| {
                                ctor_fields.iter().find(|(ck, _)| ck == k).is_some_and(|(_, fte)| {
                                    self.portable_pat_can_match(
                                        &sub_p.item,
                                        fte,
                                        &rep_args,
                                        depth + 1,
                                        ctx,
                                    )
                                })
                            })
                        }
                        Some(_) => true,
                        None => false,
                    },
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
                            return true;
                        }
                        let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                            return true;
                        };
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_pat_can_match(pat, target, &rep_args, depth + 1, ctx);
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    Some(TypeDef::Record(_)) | None => false,
                },
                Ty::Union(ms) => ms
                    .iter()
                    .any(|m| self.pat_can_match_ty_conservative_inner(pat, m, depth + 1, ctx)),
                Ty::Intersection(ms) => ms.iter().all(|m| match self.prune_ty(m) {
                    Ty::Neg(_) => true,
                    pos => self.pat_can_match_ty_conservative_inner(pat, &pos, depth + 1, ctx),
                }),
                Ty::Var(id) => {
                    self.record_constraint_of(id).is_none()
                        && matches!(
                            self.arena.ty_vars.get(id.0),
                            None | Some(crate::compiler::unify::TyVarState::Unbound {
                                kind: VarKind::Any | VarKind::DeepMergeClosed,
                                ..
                            })
                        )
                }
                Ty::Skolem(_, _) | Ty::Neg(_) | Ty::Function { .. } => true,
                _ => false,
            },
            Pattern::Record { fields, .. } => {
                self.ty_overlaps_untagged_record_pattern_inner(ty, fields, depth + 1, ctx)
            }
            _ => pattern_type_pred(pat)
                .is_none_or(|pred| self.ty_pred_outcome_inner(ty, pred, depth + 1, ctx).0),
        }
    }

    fn portable_pat_can_match(
        &self,
        pat: &Pattern<UniqueSymbol>,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        if let Some(ex) = pattern_exact_ty(pat) {
            return self
                .portable_ty_exact_lit_outcome(te, args, &ex, depth + 1, ctx)
                .0;
        }
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.portable_pat_can_match(&inner.item, te, args, depth + 1, ctx)
            }
            Pattern::Wildcard | Pattern::Symbol(_) => !matches!(te, PortableTypeExpr::Never),
            Pattern::Tuple(elems) => match te {
                PortableTypeExpr::Tuple(ts) => {
                    ts.len() == elems.len()
                        && elems.iter().zip(ts.iter()).all(|(e, t)| {
                            self.portable_pat_can_match(&e.item, t, args, depth + 1, ctx)
                        })
                }
                PortableTypeExpr::Named(name, nargs) => {
                    if matches!(
                        name.as_str(),
                        "Unit"
                            | "Int"
                            | "Float"
                            | "Rat"
                            | "Bool"
                            | "String"
                            | "Keyword"
                            | "Bytes"
                            | "F64Array"
                            | "Regex"
                            | "Set"
                            | "Map"
                            | "Never"
                            | "UserData"
                            | "Option"
                            | "Result"
                            | "Json"
                            | "II"
                            | "Tcp-Read"
                    ) {
                        return false;
                    }
                    match self.lookup_canonical_type_def(name) {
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
                                return true;
                            }
                            let resolved =
                                self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                            ctx.visited.insert(qualified_name.clone());
                            let res =
                                self.portable_pat_can_match(pat, target, &resolved, depth + 1, ctx);
                            ctx.visited.remove(qualified_name);
                            res
                        }
                        Some(TypeDef::Record(_)) | Some(TypeDef::Adt(_)) => false,
                        None => true,
                    }
                }
                PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                    Some(PortableRepArg::Ty(t)) => {
                        self.pat_can_match_ty_conservative_inner(pat, t, depth + 1, ctx)
                    }
                    Some(PortableRepArg::Portable(pe)) => {
                        self.portable_pat_can_match(pat, pe, &[], depth + 1, ctx)
                    }
                    None => true,
                },
                PortableTypeExpr::Union(ms) => ms
                    .iter()
                    .any(|m| self.portable_pat_can_match(pat, m, args, depth + 1, ctx)),
                PortableTypeExpr::Intersection(ms) => ms.iter().all(|m| {
                    matches!(m, PortableTypeExpr::Neg(_))
                        || self.portable_pat_can_match(pat, m, args, depth + 1, ctx)
                }),
                PortableTypeExpr::Constrained { ty, .. } => {
                    self.portable_pat_can_match(pat, ty, args, depth + 1, ctx)
                }
                PortableTypeExpr::Wildcard | PortableTypeExpr::Neg(_) => true,
                _ => false,
            },
            Pattern::List { .. } => {
                self.portable_ty_pred_outcome_rep(te, args, TypePred::List, depth + 1, ctx)
                    .0
            }
            Pattern::Label(tag, inner_pat) => match te {
                PortableTypeExpr::Named(name, nargs) => {
                    if matches!(
                        name.as_str(),
                        "Unit"
                            | "Int"
                            | "Float"
                            | "Rat"
                            | "Bool"
                            | "String"
                            | "Keyword"
                            | "Bytes"
                            | "F64Array"
                            | "Regex"
                            | "Set"
                            | "Map"
                            | "Never"
                            | "UserData"
                    ) {
                        return false;
                    }
                    match self.lookup_canonical_type_def(name) {
                        Some(TypeDef::Adt(adt)) => match adt.constructors.get(tag) {
                            Some(Some(payload_te)) => {
                                let resolved =
                                    self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                                self.portable_pat_can_match(
                                    &inner_pat.item,
                                    payload_te,
                                    &resolved,
                                    depth + 1,
                                    ctx,
                                )
                            }
                            Some(None) => true,
                            None => false,
                        },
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
                                return true;
                            }
                            let resolved =
                                self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                            ctx.visited.insert(qualified_name.clone());
                            let res =
                                self.portable_pat_can_match(pat, target, &resolved, depth + 1, ctx);
                            ctx.visited.remove(qualified_name);
                            res
                        }
                        Some(TypeDef::Record(_)) => false,
                        None => {
                            let base_name = crate::common::nominal_display_name(name);
                            matches!(
                                (base_name, tag.as_str()),
                                ("Option", "Some" | "None") | ("Result", "Ok" | "Err")
                            )
                        }
                    }
                }
                PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                    Some(PortableRepArg::Ty(t)) => {
                        self.pat_can_match_ty_conservative_inner(pat, t, depth + 1, ctx)
                    }
                    Some(PortableRepArg::Portable(pe)) => {
                        self.portable_pat_can_match(pat, pe, &[], depth + 1, ctx)
                    }
                    None => true,
                },
                PortableTypeExpr::Union(ms) => ms
                    .iter()
                    .any(|m| self.portable_pat_can_match(pat, m, args, depth + 1, ctx)),
                PortableTypeExpr::Intersection(ms) => ms.iter().all(|m| {
                    matches!(m, PortableTypeExpr::Neg(_))
                        || self.portable_pat_can_match(pat, m, args, depth + 1, ctx)
                }),
                PortableTypeExpr::Constrained { ty, .. } => {
                    self.portable_pat_can_match(pat, ty, args, depth + 1, ctx)
                }
                PortableTypeExpr::Wildcard
                | PortableTypeExpr::Neg(_)
                | PortableTypeExpr::Function { .. } => true,
                _ => false,
            },
            Pattern::Record {
                name: Some(cname),
                fields: pat_fields,
                ..
            } if self.is_struct_variant_ctor(cname) => match te {
                PortableTypeExpr::Named(name, nargs) => {
                    if matches!(
                        name.as_str(),
                        "Unit"
                            | "Int"
                            | "Float"
                            | "Rat"
                            | "Bool"
                            | "String"
                            | "Keyword"
                            | "Bytes"
                            | "F64Array"
                            | "Regex"
                            | "Set"
                            | "Map"
                            | "Never"
                            | "UserData"
                    ) {
                        return false;
                    }
                    match self.lookup_canonical_type_def(name) {
                        Some(TypeDef::Adt(adt)) => match adt.constructors.get(cname) {
                            Some(Some(PortableTypeExpr::Record {
                                fields: ctor_fields,
                                ..
                            })) => {
                                let resolved =
                                    self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                                pat_fields.iter().all(|(k, sub_p)| {
                                    ctor_fields
                                        .iter()
                                        .find(|(ck, _)| ck == k)
                                        .is_some_and(|(_, fte)| {
                                            self.portable_pat_can_match(
                                                &sub_p.item,
                                                fte,
                                                &resolved,
                                                depth + 1,
                                                ctx,
                                            )
                                        })
                                })
                            }
                            Some(_) => true,
                            None => false,
                        },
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
                                return true;
                            }
                            let resolved =
                                self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                            ctx.visited.insert(qualified_name.clone());
                            let res =
                                self.portable_pat_can_match(pat, target, &resolved, depth + 1, ctx);
                            ctx.visited.remove(qualified_name);
                            res
                        }
                        Some(TypeDef::Record(_)) | None => false,
                    }
                }
                PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                    Some(PortableRepArg::Ty(t)) => {
                        self.pat_can_match_ty_conservative_inner(pat, t, depth + 1, ctx)
                    }
                    Some(PortableRepArg::Portable(pe)) => {
                        self.portable_pat_can_match(pat, pe, &[], depth + 1, ctx)
                    }
                    None => true,
                },
                PortableTypeExpr::Union(ms) => ms
                    .iter()
                    .any(|m| self.portable_pat_can_match(pat, m, args, depth + 1, ctx)),
                PortableTypeExpr::Intersection(ms) => ms.iter().all(|m| {
                    matches!(m, PortableTypeExpr::Neg(_))
                        || self.portable_pat_can_match(pat, m, args, depth + 1, ctx)
                }),
                PortableTypeExpr::Constrained { ty, .. } => {
                    self.portable_pat_can_match(pat, ty, args, depth + 1, ctx)
                }
                PortableTypeExpr::Wildcard
                | PortableTypeExpr::Neg(_)
                | PortableTypeExpr::Function { .. } => true,
                _ => false,
            },
            Pattern::Record { fields, .. } => {
                self.portable_ty_overlaps_record_pattern_inner(te, args, fields, depth + 1, ctx)
            }
            _ => pattern_type_pred(pat).is_none_or(|pred| {
                self.portable_ty_pred_outcome_rep(te, args, pred, depth + 1, ctx)
                    .0
            }),
        }
    }

    fn rep_overlaps_untagged_record_pattern(
        &self,
        rep: &PortableRepArg,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        ctx: &mut RepWalkCtx,
    ) -> bool {
        match rep {
            PortableRepArg::Ty(t) => {
                self.ty_overlaps_untagged_record_pattern_inner(t, pat_fields, 0, ctx)
            }
            PortableRepArg::Portable(pe) => {
                self.portable_ty_overlaps_record_pattern_inner(pe, &[], pat_fields, 0, ctx)
            }
        }
    }

    fn rep_has_sealed_opaque_record_rep(
        &self,
        rep: &PortableRepArg,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        match rep {
            PortableRepArg::Ty(t) => self.ty_has_sealed_opaque_record_rep(t, 0, ctx),
            PortableRepArg::Portable(pe) => {
                self.portable_has_sealed_opaque_record_rep(pe, &[], 0, ctx)
            }
        }
    }

    fn check_untagged_record_union_overlap_inner(
        &self,
        pat: &Pattern<UniqueSymbol>,
        remaining: &[PortableRepArg],
        span: &Span,
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> Result<(), Syntax> {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || remaining.is_empty() || !ctx.tick() {
            return Ok(());
        }
        let members = self.flatten_union_members_for_overlap(remaining, 0, ctx);
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => self
                .check_untagged_record_union_overlap_inner(
                    &inner.item,
                    &members,
                    span,
                    depth + 1,
                    ctx,
                ),
            Pattern::Tuple(elems) => {
                let compatible: Vec<Vec<PortableRepArg>> = members
                    .iter()
                    .filter_map(|m| match m {
                        PortableRepArg::Ty(t) => match self.prune_ty(t) {
                            Ty::Tuple(ts) if ts.len() == elems.len() => {
                                let ok = elems.iter().zip(ts.iter()).all(|(e, et)| {
                                    self.pat_can_match_ty_conservative_inner(&e.item, et, 0, ctx)
                                });
                                if ok {
                                    Some(ts.into_iter().map(PortableRepArg::Ty).collect())
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        PortableRepArg::Portable(PortableTypeExpr::Tuple(ts))
                            if ts.len() == elems.len() =>
                        {
                            let ok = elems.iter().zip(ts.iter()).all(|(e, et)| {
                                self.portable_pat_can_match(&e.item, et, &[], 0, ctx)
                            });
                            if ok {
                                Some(
                                    ts.iter()
                                        .cloned()
                                        .map(PortableRepArg::Portable)
                                        .collect(),
                                )
                            } else {
                                None
                            }
                        }
                        _ => None,
                    })
                    .collect();
                for (i, elem) in elems.iter().enumerate() {
                    let slot_tys: Vec<PortableRepArg> = compatible
                        .iter()
                        .filter_map(|ts| ts.get(i).cloned())
                        .collect();
                    if !slot_tys.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &elem.item,
                            &slot_tys,
                            &elem.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let mut elem_cands = Vec::new();
                let mut list_cands = Vec::new();
                for m in &members {
                    match m {
                        PortableRepArg::Ty(t) => {
                            if let Ty::List(elem_ty) = self.prune_ty(t) {
                                elem_cands.push(PortableRepArg::Ty(*elem_ty));
                                list_cands.push(m.clone());
                            }
                        }
                        PortableRepArg::Portable(PortableTypeExpr::List(elem_te)) => {
                            elem_cands.push(PortableRepArg::Portable((**elem_te).clone()));
                            list_cands.push(m.clone());
                        }
                        _ => {}
                    }
                }
                if !elem_cands.is_empty() {
                    for h in head {
                        self.check_untagged_record_union_overlap_inner(
                            &h.item,
                            &elem_cands,
                            &h.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                if let Some(r) = rest {
                    if !list_cands.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &r.item,
                            &list_cands,
                            &r.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            Pattern::Label(tag, inner) => {
                let mut payload_cands = Vec::new();
                for m in &members {
                    match m {
                        PortableRepArg::Ty(t) => match self.prune_ty(t) {
                            Ty::Named(adt_name, args) => {
                                if let Some(TypeDef::Adt(adt)) =
                                    self.lookup_canonical_type_def(&adt_name)
                                {
                                    if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                        let rep_args: Vec<PortableRepArg> =
                                            args.into_iter().map(PortableRepArg::Ty).collect();
                                        payload_cands.push(self.resolve_portable_rep_arg(
                                            payload_te,
                                            &rep_args,
                                            0,
                                            ctx,
                                        ));
                                    }
                                }
                            }
                            Ty::Variant(row) => {
                                let (fields, _) = self.flatten_field_row(&row);
                                if let Some(pty) = fields.get(tag) {
                                    payload_cands.push(PortableRepArg::Ty(pty.clone()));
                                }
                            }
                            _ => {}
                        },
                        PortableRepArg::Portable(PortableTypeExpr::Named(adt_name, nargs)) => {
                            if let Some(TypeDef::Adt(adt)) =
                                self.lookup_canonical_type_def(adt_name)
                            {
                                if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                    let rep_args =
                                        self.resolve_portable_rep_args(nargs, &[], 0, ctx);
                                    payload_cands.push(self.resolve_portable_rep_arg(
                                        payload_te,
                                        &rep_args,
                                        0,
                                        ctx,
                                    ));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if !payload_cands.is_empty() {
                    self.check_untagged_record_union_overlap_inner(
                        &inner.item,
                        &payload_cands,
                        &inner.span,
                        depth + 1,
                        ctx,
                    )?;
                }
                Ok(())
            }
            Pattern::Record {
                name: Some(pat_rec_name),
                fields: pat_fields,
                ..
            } => {
                // Struct-variant ADT constructors carry a runtime tag (`Data::Label`)
                // and are distinguishable at their own level, but their field
                // subpatterns can still match nested untagged record unions.
                if self.is_struct_variant_ctor(pat_rec_name) {
                    for (fname, sub_pat) in pat_fields {
                        let mut field_cands = Vec::new();
                        for m in &members {
                            match m {
                                PortableRepArg::Ty(t) => {
                                    if let Ty::Named(adt_name, args) = self.prune_ty(t) {
                                        if let Some(TypeDef::Adt(adt)) =
                                            self.lookup_canonical_type_def(&adt_name)
                                        {
                                            if let Some(Some(PortableTypeExpr::Record {
                                                fields: ctor_fields,
                                                ..
                                            })) = adt.constructors.get(pat_rec_name)
                                            {
                                                if let Some((_, fte)) =
                                                    ctor_fields.iter().find(|(k, _)| k == fname)
                                                {
                                                    let rep_args: Vec<PortableRepArg> = args
                                                        .into_iter()
                                                        .map(PortableRepArg::Ty)
                                                        .collect();
                                                    field_cands.push(
                                                        self.resolve_portable_rep_arg(
                                                            fte,
                                                            &rep_args,
                                                            0,
                                                            ctx,
                                                        ),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                PortableRepArg::Portable(PortableTypeExpr::Named(
                                    adt_name,
                                    nargs,
                                )) => {
                                    if let Some(TypeDef::Adt(adt)) =
                                        self.lookup_canonical_type_def(adt_name)
                                    {
                                        if let Some(Some(PortableTypeExpr::Record {
                                            fields: ctor_fields,
                                            ..
                                        })) = adt.constructors.get(pat_rec_name)
                                        {
                                            if let Some((_, fte)) =
                                                ctor_fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let rep_args = self.resolve_portable_rep_args(
                                                    nargs,
                                                    &[],
                                                    0,
                                                    ctx,
                                                );
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if !field_cands.is_empty() {
                            self.check_untagged_record_union_overlap_inner(
                                &sub_pat.item,
                                &field_cands,
                                &sub_pat.span,
                                depth + 1,
                                ctx,
                            )?;
                        }
                    }
                    return Ok(());
                }
                if !matches!(
                    self.scopes.type_defs.get(pat_rec_name),
                    Some(TypeDef::Record(_))
                ) {
                    return Ok(());
                }
                if members.len() > 1 {
                    for other in &members {
                        let is_self_nominal = match other {
                            PortableRepArg::Ty(t) => matches!(
                                self.prune_ty(t),
                                Ty::Named(ref on, _)
                                    if self.pat_record_matches_named(Some(pat_rec_name), on)
                            ),
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, _)) => {
                                self.pat_record_matches_named(Some(pat_rec_name), on)
                            }
                            _ => false,
                        };
                        if is_self_nominal {
                            continue;
                        }
                        if self.rep_overlaps_untagged_record_pattern(other, pat_fields, ctx) {
                            let other_disp = self.display_rep_arg(other);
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
                }
                // Recurse into field subpatterns of matching nominal record members.
                for (fname, sub_pat) in pat_fields {
                    let mut field_cands = Vec::new();
                    for m in &members {
                        match m {
                            PortableRepArg::Ty(t) => {
                                if let Ty::Named(ref on, ref args) = self.prune_ty(t) {
                                    if self.pat_record_matches_named(Some(pat_rec_name), on) {
                                        if let Some(TypeDef::Record(rdef)) =
                                            self.lookup_canonical_type_def(on)
                                        {
                                            if let Some((_, fte)) =
                                                rdef.fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let rep_args: Vec<PortableRepArg> = args
                                                    .iter()
                                                    .cloned()
                                                    .map(PortableRepArg::Ty)
                                                    .collect();
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                            }
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, nargs))
                                if self.pat_record_matches_named(Some(pat_rec_name), on) =>
                            {
                                if let Some(TypeDef::Record(rdef)) =
                                    self.lookup_canonical_type_def(on)
                                {
                                    if let Some((_, fte)) =
                                        rdef.fields.iter().find(|(k, _)| k == fname)
                                    {
                                        let rep_args = self.resolve_portable_rep_args(
                                            nargs,
                                            &[],
                                            0,
                                            ctx,
                                        );
                                        field_cands.push(self.resolve_portable_rep_arg(
                                            fte,
                                            &rep_args,
                                            0,
                                            ctx,
                                        ));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !field_cands.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &sub_pat.item,
                            &field_cands,
                            &sub_pat.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            Pattern::Record {
                name: None,
                fields: pat_fields,
                ..
            } => {
                if members.len() > 1 {
                    for m in &members {
                        if self.rep_has_sealed_opaque_record_rep(m, ctx) {
                            let m_disp = self.display_rep_arg(m);
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot match unqualified record pattern against union containing sealed opaque type `{}`: records have no runtime type tag and matching `{{ ... }}` would pierce encapsulation",
                                    m_disp
                                ),
                                span,
                            )
                            .with_hint(
                                "wrap union members in a tagged `type` variant instead of matching raw record patterns against a sealed opaque type",
                            ));
                        }
                    }
                    let overlapping: Vec<&PortableRepArg> = members
                        .iter()
                        .filter(|m| self.rep_overlaps_untagged_record_pattern(m, pat_fields, ctx))
                        .collect();
                    if overlapping.len() > 1 {
                        let first_disp = self.display_rep_arg(overlapping[0]);
                        let second_disp = self.display_rep_arg(overlapping[1]);
                        return Err(Syntax::error(
                            &format!(
                                "Cannot distinguish `{}` from `{}` with an unqualified record pattern in union `match`: records have no runtime type tag and matched fields overlap",
                                first_disp, second_disp
                            ),
                            span,
                        )
                        .with_hint(
                            "wrap overlapping record union members in a tagged `type` variant or include a distinguishing field",
                        ));
                    }
                }
                // Recurse into field subpatterns for structural/nominal record members.
                for (fname, sub_pat) in pat_fields {
                    let mut field_cands = Vec::new();
                    for m in &members {
                        match m {
                            PortableRepArg::Ty(t) => match self.prune_ty(t) {
                                Ty::Record(row) => {
                                    let (rec_fields, _) = self.flatten_field_row(&row);
                                    if let Some(fty) = rec_fields.get(fname) {
                                        field_cands.push(PortableRepArg::Ty(fty.clone()));
                                    }
                                }
                                Ty::Named(ref on, ref args) => {
                                    if let Some(TypeDef::Record(rdef)) =
                                        self.lookup_canonical_type_def(on)
                                    {
                                        if !(rdef.is_opaque && rdef.sealed) {
                                            if let Some((_, fte)) =
                                                rdef.fields.iter().find(|(k, _)| k == fname)
                                            {
                                                let rep_args: Vec<PortableRepArg> = args
                                                    .iter()
                                                    .cloned()
                                                    .map(PortableRepArg::Ty)
                                                    .collect();
                                                field_cands.push(self.resolve_portable_rep_arg(
                                                    fte,
                                                    &rep_args,
                                                    0,
                                                    ctx,
                                                ));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            },
                            PortableRepArg::Portable(PortableTypeExpr::Record {
                                fields: rec_fields,
                                ..
                            }) => {
                                if let Some((_, fte)) =
                                    rec_fields.iter().find(|(k, _)| k == fname)
                                {
                                    field_cands.push(PortableRepArg::Portable(fte.clone()));
                                }
                            }
                            PortableRepArg::Portable(PortableTypeExpr::Named(on, nargs)) => {
                                if let Some(TypeDef::Record(rdef)) =
                                    self.lookup_canonical_type_def(on)
                                {
                                    if !(rdef.is_opaque && rdef.sealed) {
                                        if let Some((_, fte)) =
                                            rdef.fields.iter().find(|(k, _)| k == fname)
                                        {
                                            let rep_args = self.resolve_portable_rep_args(
                                                nargs,
                                                &[],
                                                0,
                                                ctx,
                                            );
                                            field_cands.push(self.resolve_portable_rep_arg(
                                                fte,
                                                &rep_args,
                                                0,
                                                ctx,
                                            ));
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if !field_cands.is_empty() {
                        self.check_untagged_record_union_overlap_inner(
                            &sub_pat.item,
                            &field_cands,
                            &sub_pat.span,
                            depth + 1,
                            ctx,
                        )?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn ty_overlaps_untagged_record_pattern(
        &self,
        ty: &Ty,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
    ) -> bool {
        let mut ctx = RepWalkCtx::new();
        self.ty_overlaps_untagged_record_pattern_inner(ty, pat_fields, 0, &mut ctx)
    }

    fn ty_overlaps_untagged_record_pattern_inner(
        &self,
        ty: &Ty,
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match self.prune_ty(ty) {
            Ty::Named(ref on, ref args) => match self.lookup_canonical_type_def(on) {
                Some(TypeDef::Record(orec)) => {
                    if orec.is_opaque && orec.sealed {
                        return true;
                    }
                    pat_fields
                        .iter()
                        .all(|(k, _)| orec.fields.iter().any(|(ok, _)| ok == k))
                }
                Some(TypeDef::Adt(_)) => false,
                Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        is_opaque: true,
                        sealed: true,
                        ..
                    },
                ) => {
                    if ctx.visited.contains(qualified_name) {
                        return true;
                    }
                    ctx.visited.insert(qualified_name.clone());
                    let res = self
                        .portable_ty_pred_outcome(target, args, TypePred::Record, depth + 1, ctx)
                        .0;
                    ctx.visited.remove(qualified_name);
                    res
                }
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
                        return true;
                    }
                    let Some(rep_args) = Self::rep_args_from_tys(args, ctx) else {
                        return true;
                    };
                    ctx.visited.insert(qualified_name.clone());
                    let res = self.portable_ty_overlaps_record_pattern_inner(
                        target,
                        &rep_args,
                        pat_fields,
                        depth + 1,
                        ctx,
                    );
                    ctx.visited.remove(qualified_name);
                    res
                }
                None => {
                    let base_name = crate::common::nominal_display_name(on);
                    !matches!(
                        base_name,
                        "UserData" | "Option" | "Result" | "Json" | "II" | "Tcp-Read"
                    )
                }
            },
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                tail.is_some() || pat_fields.iter().all(|(k, _)| fields.contains_key(k))
            }
            Ty::Union(ms) => ms.iter().any(|m| {
                self.ty_overlaps_untagged_record_pattern_inner(m, pat_fields, depth + 1, ctx)
            }),
            Ty::Intersection(ms) => {
                ms.is_empty()
                    || ms.iter().all(|m| {
                        self.ty_overlaps_untagged_record_pattern_inner(
                            m,
                            pat_fields,
                            depth + 1,
                            ctx,
                        )
                    })
            }
            Ty::Neg(inner) => !self.ty_covers_all_records(&inner, depth + 1, ctx),
            Ty::Var(_) | Ty::Skolem(_, _) => true,
            _ => false,
        }
    }

    fn portable_ty_overlaps_record_pattern_inner(
        &self,
        te: &crate::compiler::interface::PortableTypeExpr,
        args: &[PortableRepArg],
        pat_fields: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        depth: usize,
        ctx: &mut RepWalkCtx,
    ) -> bool {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > REP_WALK_MAX_DEPTH || !ctx.tick() {
            return true;
        }
        match te {
            PortableTypeExpr::Record { fields, open } => {
                *open || pat_fields.iter().all(|(k, _)| fields.iter().any(|(ok, _)| ok == k))
            }
            PortableTypeExpr::Named(name, nargs) => {
                if matches!(
                    name.as_str(),
                    "Unit"
                        | "Int"
                        | "Float"
                        | "Rat"
                        | "Bool"
                        | "String"
                        | "Keyword"
                        | "Bytes"
                        | "F64Array"
                        | "Regex"
                        | "Set"
                        | "Map"
                        | "Never"
                        | "UserData"
                        | "Option"
                        | "Result"
                        | "Json"
                        | "II"
                        | "Tcp-Read"
                ) {
                    return false;
                }
                match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Record(orec)) => {
                        if orec.is_opaque && orec.sealed {
                            return true;
                        }
                        pat_fields
                            .iter()
                            .all(|(k, _)| orec.fields.iter().any(|(ok, _)| ok == k))
                    }
                    Some(TypeDef::Adt(_)) => false,
                    Some(
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            is_opaque: true,
                            sealed: true,
                            ..
                        }
                        | TypeDef::Contract {
                            qualified_name,
                            base: target,
                            is_opaque: true,
                            sealed: true,
                            ..
                        },
                    ) => {
                        if ctx.visited.contains(qualified_name) {
                            return true;
                        }
                        let resolved =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res = self
                            .portable_ty_pred_outcome_rep(
                                target,
                                &resolved,
                                TypePred::Record,
                                depth + 1,
                                ctx,
                            )
                            .0;
                        ctx.visited.remove(qualified_name);
                        res
                    }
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
                            return true;
                        }
                        let resolved =
                            self.resolve_portable_rep_args(nargs, args, depth + 1, ctx);
                        ctx.visited.insert(qualified_name.clone());
                        let res = self.portable_ty_overlaps_record_pattern_inner(
                            target,
                            &resolved,
                            pat_fields,
                            depth + 1,
                            ctx,
                        );
                        ctx.visited.remove(qualified_name);
                        res
                    }
                    None => true,
                }
            }
            PortableTypeExpr::Union(ms) => ms.iter().any(|m| {
                self.portable_ty_overlaps_record_pattern_inner(m, args, pat_fields, depth + 1, ctx)
            }),
            PortableTypeExpr::Intersection(ms) => {
                ms.is_empty()
                    || ms.iter().all(|m| {
                        self.portable_ty_overlaps_record_pattern_inner(
                            m,
                            args,
                            pat_fields,
                            depth + 1,
                            ctx,
                        )
                    })
            }
            PortableTypeExpr::Neg(inner) => {
                !self.portable_ty_covers_all_records(inner, args, depth + 1, ctx)
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_overlaps_record_pattern_inner(ty, args, pat_fields, depth + 1, ctx)
            }
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(PortableRepArg::Ty(t)) => {
                    self.ty_overlaps_untagged_record_pattern_inner(t, pat_fields, depth + 1, ctx)
                }
                Some(PortableRepArg::Portable(pe)) => {
                    self.portable_ty_overlaps_record_pattern_inner(
                        pe,
                        &[],
                        pat_fields,
                        depth + 1,
                        ctx,
                    )
                }
                None => true,
            },
            PortableTypeExpr::Wildcard => true,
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
                name: Some(cname), ..
            } if self.is_struct_variant_ctor(cname) => {
                let matched = remaining
                    .iter()
                    .filter(|m| self.pat_can_match_ty_conservative(pat, m))
                    .cloned()
                    .collect();
                Some(matched)
            }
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
                        Ty::Named(ref n, _) => {
                            if pat_rec_name.is_some() {
                                self.pat_record_matches_named(pat_rec_name.as_deref(), n)
                                    || (matches!(
                                        self.lookup_canonical_type_def(n),
                                        Some(
                                            TypeDef::Alias { .. } | TypeDef::Contract { .. }
                                        )
                                    ) && self.ty_overlaps_untagged_record_pattern(m, pat_fields))
                            } else {
                                self.ty_overlaps_untagged_record_pattern(m, pat_fields)
                            }
                        }
                        Ty::Record(row) => {
                            let (rec_fields, tail) = self.flatten_field_row(&row);
                            req_fields.iter().all(|(k, p)| match rec_fields.get(*k) {
                                Some(ft) => self.pat_can_match_ty_conservative(p, ft),
                                None => tail.is_some(),
                            })
                        }
                        Ty::Union(_)
                        | Ty::Intersection(_)
                        | Ty::Neg(_)
                        | Ty::Var(_)
                        | Ty::Skolem(_, _) => self.ty_overlaps_untagged_record_pattern(m, pat_fields),
                        _ => false,
                    })
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Tuple(_) => {
                let matched = remaining
                    .iter()
                    .filter(|m| self.pat_can_match_ty_conservative(pat, m))
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Label(_, _) => {
                let matched = remaining
                    .iter()
                    .filter(|m| self.pat_can_match_ty_conservative(pat, m))
                    .cloned()
                    .collect();
                Some(matched)
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.filter_union_for_pattern(remaining, &inner.item)
            }
            other => {
                if let Some(ex) = pattern_exact_ty(other) {
                    let matched = remaining
                        .iter()
                        .filter(|m| self.ty_exact_lit_outcome(m, &ex).0)
                        .cloned()
                        .collect();
                    Some(matched)
                } else {
                    pattern_type_pred(other).map(|pred| {
                        let (matched, _) = self.partition_union_by_pred(remaining, pred);
                        matched
                    })
                }
            }
        }
    }

    /// Synthesizes a structural target type when multiple union members match a
    /// structural pattern (e.g., `(Int, Int) | (Int, String)` matched by `(a, b)`
    /// yields `(Int, Int | String)`; `{ a: Int } | { a: String }` matched by `{ a }`
    /// yields `{ a: Int | String | r }`; `[Int] | [String]` matched by `[h, ..t]`
    /// yields `[Int | String]`).
    ///
    /// Only synthesizes a structural target when EVERY member in `matched` is
    /// transparently projected; if any member is an unprojected or sealed
    /// `Ty::Named`, returns `Ty::union(matched.to_vec())` so `bind_pattern`
    /// cleanly rejects unsound destructuring instead of erasing the opaque member.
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
                name: pat_rec_name,
                fields: pat_fields,
                ..
            } => {
                if pat_rec_name.is_some() {
                    return Ty::union(matched.to_vec());
                }
                let dummy_span = Span::point(&crate::common::Source::source(""), 0);
                let mut projected: Vec<BTreeMap<String, Ty>> = Vec::with_capacity(matched.len());
                for m in matched {
                    match self.prune_ty(m) {
                        Ty::Record(row) => {
                            let (rec_fields, _) = self.flatten_field_row(&row);
                            projected.push(rec_fields);
                        }
                        Ty::Named(n, args) => {
                            if self.limits.resolve_type_budget == 0 {
                                return Ty::union(matched.to_vec());
                            }
                            if let Ok(Some((rec_fields, false))) =
                                self.resolve_named_record_fields(&n, &args, &dummy_span)
                            {
                                projected.push(rec_fields);
                            } else {
                                return Ty::union(matched.to_vec());
                            }
                        }
                        _ => return Ty::union(matched.to_vec()),
                    }
                }
                let mut combined_fields = BTreeMap::new();
                for (k, _) in pat_fields {
                    let mut vals = Vec::with_capacity(projected.len());
                    for rec_fields in &projected {
                        if let Some(ft) = rec_fields.get(k) {
                            vals.push(ft.clone());
                        } else {
                            vals.push(self.fresh_ty_var(VarKind::Any));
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
                let mut projected: Vec<Vec<Ty>> = Vec::with_capacity(matched.len());
                for m in matched {
                    match self.prune_ty(m) {
                        Ty::Tuple(ts) if ts.len() == elems.len() => projected.push(ts),
                        _ => return Ty::union(matched.to_vec()),
                    }
                }
                let mut slots = Vec::with_capacity(elems.len());
                for i in 0..elems.len() {
                    let col: Vec<Ty> = projected.iter().map(|ts| ts[i].clone()).collect();
                    slots.push(Ty::union(col));
                }
                Ty::Tuple(slots)
            }
            Pattern::List { .. } => {
                let mut elem_tys = Vec::with_capacity(matched.len());
                for m in matched {
                    match self.prune_ty(m) {
                        Ty::List(e) => elem_tys.push(*e),
                        _ => return Ty::union(matched.to_vec()),
                    }
                }
                Ty::List(Box::new(Ty::union(elem_tys)))
            }
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.synthesize_pattern_target_ty(matched, &inner.item)
            }
            _ => Ty::union(matched.to_vec()),
        }
    }

    fn prune_ty_for_pattern(&self, ty: &Ty, pat: &Pattern<UniqueSymbol>) -> Ty {
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => ty.clone(),
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.prune_ty_for_pattern(ty, &inner.item)
            }
            Pattern::Tuple(elems) => match self.prune_ty(ty) {
                Ty::Union(ms) => Ty::union(
                    ms.iter()
                        .map(|m| self.prune_ty_for_pattern(m, pat))
                        .collect(),
                ),
                Ty::Tuple(ts) if ts.len() == elems.len() => Ty::Tuple(
                    ts.iter()
                        .zip(elems.iter())
                        .map(|(t, e)| self.prune_ty_for_pattern(t, &e.item))
                        .collect(),
                ),
                other => other,
            },
            _ => self.prune_ty(ty),
        }
    }

    /// Pattern-guided, step-budgeted structural pruning for Maranget
    /// exhaustiveness checking: follows `TyVarState::Link` chains and
    /// `FieldRow` links strictly along positions actually destructured by
    /// `pats` (tuples, records, variants, lists, literals, nominal ADTs and
    /// records, plus `HasFields` constraints), leaving wildcard/binder leaf
    /// positions boxed in `O(1)` so deep `Ty::Var` DAGs never flatten.
    pub(in crate::compiler::unify) fn prune_ty_for_exhaust_patterns(
        &mut self,
        ty: &Ty,
        pats: &[&Pattern<UniqueSymbol>],
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut active: Vec<&Pattern<UniqueSymbol>> = Vec::with_capacity(pats.len());
        for &p in pats {
            let inner = unwrap_exhaust_pat_wrappers(p);
            if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                active.push(inner);
            }
        }
        let mut memo: HashMap<(usize, usize), Vec<Vec<&Pattern<UniqueSymbol>>>> = HashMap::new();
        self.prune_ty_for_exhaust_inner(ty, &active, 0, &mut memo, span)
    }

    fn is_pruned_never(&self, ty: &Ty) -> bool {
        let mut cur = ty;
        for _ in 0..1024 {
            match cur {
                Ty::Never => return true,
                Ty::Var(id) => match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Link(next)) => cur = next,
                    _ => return false,
                },
                _ => return false,
            }
        }
        false
    }

    fn prune_ty_checked(&mut self, ty: &Ty, span: &Span) -> Result<Ty, Syntax> {
        let mut cur = ty;
        for _ in 0..1024 {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Match exhaustiveness/redundancy check exceeded complexity limit",
                    span,
                ));
            }
            match cur {
                Ty::Var(id) => match self.arena.ty_vars.get(id.0) {
                    Some(TyVarState::Link(next)) => cur = next,
                    _ => return Ok(Ty::Var(*id)),
                },
                other => return Ok(other.clone()),
            }
        }
        Err(Syntax::error(
            "Match exhaustiveness/redundancy check exceeded complexity limit",
            span,
        ))
    }

    fn prune_ty_for_exhaust_inner<'p>(
        &mut self,
        ty: &Ty,
        active: &[&'p Pattern<UniqueSymbol>],
        depth: usize,
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
        if self.limits.unify_steps > MAX_UNIFY_STEPS || depth > 128 {
            return Err(Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            ));
        }
        if active.is_empty() {
            if self.is_pruned_never(ty) {
                return Ok(Ty::Never);
            }
            return Ok(ty.clone());
        }
        let pruned = self.prune_ty_checked(ty, span)?;
        if let Ty::Var(id) = pruned {
            if let Some(rc) = self.record_constraint_of(id).cloned() {
                let mut out_fields = BTreeMap::new();
                for (fname, fty) in rc.fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                if pf_name == &fname {
                                    let inner = unwrap_exhaust_pat_wrappers(&pf_pat.item);
                                    if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                        sub_active.push(inner);
                                    }
                                }
                            }
                        }
                    }
                    let pruned_fty =
                        self.prune_ty_for_exhaust_inner(&fty, &sub_active, depth + 1, memo, span)?;
                    out_fields.insert(fname, pruned_fty);
                }
                return Ok(Ty::Record(FieldRow::from_fields(
                    out_fields,
                    Some(RowVarId(0)),
                )));
            }
            return Ok(Ty::Var(id));
        }
        match pruned {
            Ty::Union(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.prune_ty_for_exhaust_inner(m, active, depth + 1, memo, span)?);
                }
                Ok(Ty::union(out))
            }
            Ty::Intersection(members) => {
                let mut out = Vec::with_capacity(members.len());
                for m in &members {
                    out.push(self.prune_ty_for_exhaust_inner(m, active, depth + 1, memo, span)?);
                }
                Ok(Ty::intersection(out))
            }
            Ty::Neg(inner) => {
                let pruned_inner =
                    self.prune_ty_for_exhaust_inner(&inner, active, depth + 1, memo, span)?;
                Ok(Ty::Neg(Box::new(pruned_inner)))
            }
            Ty::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for (idx, elem) in elems.iter().enumerate() {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Tuple(ps) = p {
                            if ps.len() == elems.len() {
                                let inner = unwrap_exhaust_pat_wrappers(&ps[idx].item);
                                if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    sub_active.push(inner);
                                }
                            }
                        }
                    }
                    out.push(self.prune_ty_for_exhaust_inner(
                        elem,
                        &sub_active,
                        depth + 1,
                        memo,
                        span,
                    )?);
                }
                Ok(Ty::Tuple(out))
            }
            Ty::List(elem) => {
                let mut elem_active = Vec::new();
                for &p in active {
                    let mut cur = p;
                    let mut hops = 0usize;
                    while let Pattern::List { head, rest } = cur {
                        hops += 1;
                        if hops > 128 {
                            break;
                        }
                        for h in head {
                            let inner = unwrap_exhaust_pat_wrappers(&h.item);
                            if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                elem_active.push(inner);
                            }
                        }
                        match rest {
                            Some(r) => cur = unwrap_exhaust_pat_wrappers(&r.item),
                            None => break,
                        }
                    }
                }
                let pruned_elem =
                    self.prune_ty_for_exhaust_inner(&elem, &elem_active, depth + 1, memo, span)?;
                Ok(Ty::List(Box::new(pruned_elem)))
            }
            Ty::Record(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                let mut out_fields = BTreeMap::new();
                for (fname, fty) in fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                if pf_name == &fname {
                                    let inner = unwrap_exhaust_pat_wrappers(&pf_pat.item);
                                    if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                        sub_active.push(inner);
                                    }
                                }
                            }
                        }
                    }
                    let pruned_fty =
                        self.prune_ty_for_exhaust_inner(&fty, &sub_active, depth + 1, memo, span)?;
                    out_fields.insert(fname, pruned_fty);
                }
                Ok(Ty::Record(FieldRow::from_fields(out_fields, tail)))
            }
            Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                let mut out_fields = BTreeMap::new();
                for (tag, payload_ty) in fields {
                    let mut sub_active = Vec::new();
                    for &p in active {
                        if let Pattern::Label(ptag, inner_pat) = p {
                            if ptag == &tag {
                                let inner = unwrap_exhaust_pat_wrappers(&inner_pat.item);
                                if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    sub_active.push(inner);
                                }
                            }
                        }
                    }
                    let pruned_payload = self.prune_ty_for_exhaust_inner(
                        &payload_ty,
                        &sub_active,
                        depth + 1,
                        memo,
                        span,
                    )?;
                    out_fields.insert(tag, pruned_payload);
                }
                Ok(Ty::Variant(FieldRow::from_fields(out_fields, tail)))
            }
            Ty::Named(name, args) => {
                let unsealed_target = if self.limits.resolve_type_budget > 0 {
                    let budget = self.limits.resolve_type_budget;
                    match self.lookup_canonical_type_def(&name) {
                        Some(
                            TypeDef::Alias {
                                param_count,
                                target,
                                is_opaque: true,
                                sealed: false,
                                ..
                            }
                            | TypeDef::Contract {
                                param_count,
                                base: target,
                                is_opaque: true,
                                sealed: false,
                                ..
                            },
                        ) if *param_count == args.len() => {
                            let cost = Self::portable_type_expr_clone_cost_capped(
                                target,
                                budget.saturating_add(1),
                            );
                            if cost <= budget {
                                Some((target.clone(), cost))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let unsealed_expanded = unsealed_target.and_then(|(target, cost)| {
                    self.limits.resolve_type_budget =
                        self.limits.resolve_type_budget.saturating_sub(cost);
                    self.resolve_portable_type_expr(&target, &args, None, span)
                        .ok()
                });
                if let Some(inner_ty) = unsealed_expanded {
                    return self.prune_ty_for_exhaust_inner(
                        &inner_ty,
                        active,
                        depth + 1,
                        memo,
                        span,
                    );
                }
                if args.is_empty() {
                    return Ok(Ty::Named(name, args));
                }
                let Some(param_pats) =
                    self.collect_named_param_pats(&name, args.len(), active, memo, span)?
                else {
                    return Ok(Ty::Named(name, args));
                };
                let mut new_args = Vec::with_capacity(args.len());
                for (arg, sub_pats) in args.iter().zip(param_pats.iter()) {
                    new_args.push(self.prune_ty_for_exhaust_inner(
                        arg,
                        sub_pats,
                        depth + 1,
                        memo,
                        span,
                    )?);
                }
                Ok(Ty::Named(name, new_args))
            }
            other => Ok(other),
        }
    }

    fn collect_named_param_pats<'p>(
        &mut self,
        name: &str,
        arity: usize,
        active: &[&'p Pattern<UniqueSymbol>],
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        span: &Span,
    ) -> Result<Option<Vec<Vec<&'p Pattern<UniqueSymbol>>>>, Syntax> {
        let mut steps = self.limits.unify_steps;
        let res = (|| -> Result<Option<Vec<Vec<&'p Pattern<UniqueSymbol>>>>, Syntax> {
            let def = match self.lookup_canonical_type_def(name) {
                Some(d) => d,
                None => return Ok(None),
            };
            let mut param_pats: Vec<Vec<&'p Pattern<UniqueSymbol>>> = vec![Vec::new(); arity];
            let mut seen_scope: HashSet<(usize, usize)> = HashSet::new();
            let mut active_named: HashSet<(usize, usize)> = HashSet::new();
            let mut truncated = false;
            match def {
                TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) && adt.param_count == arity => {
                    for &p in active {
                        match p {
                            Pattern::Label(tag, inner_pat) => {
                                let inner = unwrap_exhaust_pat_wrappers(&inner_pat.item);
                                if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                        self.collect_pats_for_portable_params(
                                            payload_te,
                                            inner,
                                            &mut param_pats,
                                            0,
                                            &mut steps,
                                            &mut seen_scope,
                                            memo,
                                            &mut active_named,
                                            &mut truncated,
                                            span,
                                        )?;
                                    }
                                }
                            }
                            Pattern::Record {
                                name: Some(tag), ..
                            } => {
                                if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                    self.collect_pats_for_portable_params(
                                        payload_te,
                                        p,
                                        &mut param_pats,
                                        0,
                                        &mut steps,
                                        &mut seen_scope,
                                        memo,
                                        &mut active_named,
                                        &mut truncated,
                                        span,
                                    )?;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                TypeDef::Record(rec)
                    if !(rec.is_opaque && rec.sealed) && rec.param_count == arity =>
                {
                    for &p in active {
                        if let Pattern::Record { fields: pfs, .. } = p {
                            for (pf_name, pf_pat) in pfs {
                                let inner = unwrap_exhaust_pat_wrappers(&pf_pat.item);
                                if !matches!(inner, Pattern::Wildcard | Pattern::Symbol(_)) {
                                    if let Some((_, fte)) =
                                        rec.fields.iter().find(|(n, _)| n == pf_name)
                                    {
                                        self.collect_pats_for_portable_params(
                                            fte,
                                            inner,
                                            &mut param_pats,
                                            0,
                                            &mut steps,
                                            &mut seen_scope,
                                            memo,
                                            &mut active_named,
                                            &mut truncated,
                                            span,
                                        )?;
                                    }
                                }
                            }
                        }
                    }
                }
                TypeDef::Alias {
                    param_count,
                    target,
                    is_opaque,
                    sealed,
                    ..
                }
                | TypeDef::Contract {
                    param_count,
                    base: target,
                    is_opaque,
                    sealed,
                    ..
                } if !(*is_opaque && *sealed) && *param_count == arity => {
                    for &p in active {
                        self.collect_pats_for_portable_params(
                            target,
                            p,
                            &mut param_pats,
                            0,
                            &mut steps,
                            &mut seen_scope,
                            memo,
                            &mut active_named,
                            &mut truncated,
                            span,
                        )?;
                    }
                }
                _ => return Ok(None),
            }
            Ok(Some(param_pats))
        })();
        self.limits.unify_steps = steps;
        res
    }

    #[inline]
    fn push_unique_pat<'p>(
        slot: &mut Vec<&'p Pattern<UniqueSymbol>>,
        pat: &'p Pattern<UniqueSymbol>,
    ) {
        if !slot.iter().any(|&existing| core::ptr::eq(existing, pat)) {
            slot.push(pat);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_pats_for_portable_params<'p>(
        &self,
        te: &PortableTypeExpr,
        pat: &'p Pattern<UniqueSymbol>,
        out: &mut [Vec<&'p Pattern<UniqueSymbol>>],
        depth: usize,
        steps: &mut usize,
        seen_scope: &mut HashSet<(usize, usize)>,
        memo: &mut HashMap<(usize, usize), Vec<Vec<&'p Pattern<UniqueSymbol>>>>,
        active_named: &mut HashSet<(usize, usize)>,
        truncated: &mut bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        *steps = steps.saturating_add(1);
        if *steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Match exhaustiveness/redundancy check exceeded complexity limit",
                span,
            ));
        }
        if depth > 32 {
            *truncated = true;
            return Ok(());
        }
        let pat = unwrap_exhaust_pat_wrappers(pat);
        if matches!(pat, Pattern::Wildcard | Pattern::Symbol(_)) {
            return Ok(());
        }
        let scope_key = (
            te as *const PortableTypeExpr as usize,
            pat as *const Pattern<UniqueSymbol> as usize,
        );
        if !seen_scope.insert(scope_key) {
            return Ok(());
        }
        match te {
            PortableTypeExpr::Var(idx) => {
                if let Some(slot) = out.get_mut(*idx as usize) {
                    Self::push_unique_pat(slot, pat);
                }
            }
            PortableTypeExpr::Constrained { ty, .. } | PortableTypeExpr::Neg(ty) => {
                self.collect_pats_for_portable_params(
                    ty,
                    pat,
                    out,
                    depth + 1,
                    steps,
                    seen_scope,
                    memo,
                    active_named,
                    truncated,
                    span,
                )?;
            }
            PortableTypeExpr::Union(ms) | PortableTypeExpr::Intersection(ms) => {
                for m in ms {
                    self.collect_pats_for_portable_params(
                        m,
                        pat,
                        out,
                        depth + 1,
                        steps,
                        seen_scope,
                        memo,
                        active_named,
                        truncated,
                        span,
                    )?;
                }
            }
            PortableTypeExpr::Tuple(tes) => {
                if let Pattern::Tuple(ps) = pat {
                    if ps.len() == tes.len() {
                        for (t, p) in tes.iter().zip(ps.iter()) {
                            self.collect_pats_for_portable_params(
                                t,
                                &p.item,
                                out,
                                depth + 1,
                                steps,
                                seen_scope,
                                memo,
                                active_named,
                                truncated,
                                span,
                            )?;
                        }
                    }
                }
            }
            PortableTypeExpr::List(elem_te) => {
                let mut cur = pat;
                let mut hops = 0usize;
                while let Pattern::List { head, rest } = cur {
                    *steps = steps.saturating_add(1);
                    if *steps > MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Match exhaustiveness/redundancy check exceeded complexity limit",
                            span,
                        ));
                    }
                    hops += 1;
                    if hops > 64 {
                        *truncated = true;
                        break;
                    }
                    for h in head {
                        self.collect_pats_for_portable_params(
                            elem_te,
                            &h.item,
                            out,
                            depth + 1,
                            steps,
                            seen_scope,
                            memo,
                            active_named,
                            truncated,
                            span,
                        )?;
                    }
                    match rest {
                        Some(r) => cur = unwrap_exhaust_pat_wrappers(&r.item),
                        None => break,
                    }
                }
            }
            PortableTypeExpr::Record { fields: tfs, .. } => {
                if let Pattern::Record { fields: pfs, .. } = pat {
                    for (pf_name, pf_pat) in pfs {
                        *steps = steps.saturating_add(1);
                        if *steps > MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Match exhaustiveness/redundancy check exceeded complexity limit",
                                span,
                            ));
                        }
                        if let Some((_, fte)) = tfs.iter().find(|(n, _)| n == pf_name) {
                            self.collect_pats_for_portable_params(
                                fte,
                                &pf_pat.item,
                                out,
                                depth + 1,
                                steps,
                                seen_scope,
                                memo,
                                active_named,
                                truncated,
                                span,
                            )?;
                        }
                    }
                }
            }
            PortableTypeExpr::Named(sub_name, sub_args) => {
                if sub_args.is_empty() {
                    return Ok(());
                }
                let Some(def) = self
                    .scopes
                    .canonical_type_defs
                    .get(sub_name)
                    .or_else(|| self.scopes.type_defs.get(sub_name))
                else {
                    return Ok(());
                };
                let memo_key = (
                    def as *const TypeDef as usize,
                    pat as *const Pattern<UniqueSymbol> as usize,
                );
                let sub_pats: Vec<Vec<&'p Pattern<UniqueSymbol>>> =
                    if let Some(cached) = memo.get(&memo_key) {
                        cached.clone()
                    } else {
                        if !active_named.insert(memo_key) {
                            *truncated = true;
                            return Ok(());
                        }
                        let mut computed: Vec<Vec<&'p Pattern<UniqueSymbol>>> =
                            vec![Vec::new(); sub_args.len()];
                        let mut sub_seen: HashSet<(usize, usize)> = HashSet::new();
                        let mut sub_truncated = false;
                        let body_res: Result<bool, Syntax> = match def {
                            TypeDef::Adt(adt)
                                if !(adt.is_opaque && adt.sealed)
                                    && adt.param_count == sub_args.len() =>
                            {
                                match pat {
                                    Pattern::Label(tag, inner_pat) => {
                                        if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                            self.collect_pats_for_portable_params(
                                                payload_te,
                                                &inner_pat.item,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                    Pattern::Record {
                                        name: Some(tag), ..
                                    } => {
                                        if let Some(Some(payload_te)) = adt.constructors.get(tag) {
                                            self.collect_pats_for_portable_params(
                                                payload_te,
                                                pat,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                    _ => {}
                                }
                                Ok(true)
                            }
                            TypeDef::Record(rec)
                                if !(rec.is_opaque && rec.sealed)
                                    && rec.param_count == sub_args.len() =>
                            {
                                if let Pattern::Record { fields: pfs, .. } = pat {
                                    for (pf_name, pf_pat) in pfs {
                                        if let Some((_, fte)) =
                                            rec.fields.iter().find(|(n, _)| n == pf_name)
                                        {
                                            self.collect_pats_for_portable_params(
                                                fte,
                                                &pf_pat.item,
                                                &mut computed,
                                                depth + 1,
                                                steps,
                                                &mut sub_seen,
                                                memo,
                                                active_named,
                                                &mut sub_truncated,
                                                span,
                                            )?;
                                        }
                                    }
                                }
                                Ok(true)
                            }
                            TypeDef::Alias {
                                param_count,
                                target,
                                is_opaque,
                                sealed,
                                ..
                            }
                            | TypeDef::Contract {
                                param_count,
                                base: target,
                                is_opaque,
                                sealed,
                                ..
                            } if !(*is_opaque && *sealed) && *param_count == sub_args.len() => {
                                self.collect_pats_for_portable_params(
                                    target,
                                    pat,
                                    &mut computed,
                                    depth + 1,
                                    steps,
                                    &mut sub_seen,
                                    memo,
                                    active_named,
                                    &mut sub_truncated,
                                    span,
                                )?;
                                Ok(true)
                            }
                            _ => Ok(false),
                        };
                        active_named.remove(&memo_key);
                        if !body_res? {
                            return Ok(());
                        }
                        if sub_truncated {
                            *truncated = true;
                        } else {
                            memo.insert(memo_key, computed.clone());
                        }
                        computed
                    };
                for (sub_arg_te, pats_for_arg) in sub_args.iter().zip(sub_pats.iter()) {
                    for &sp in pats_for_arg {
                        self.collect_pats_for_portable_params(
                            sub_arg_te,
                            sp,
                            out,
                            depth + 1,
                            steps,
                            seen_scope,
                            memo,
                            active_named,
                            truncated,
                            span,
                        )?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn narrow_set_by_pred(&self, ty: &Ty, pred: TypePred, negated: bool) -> Ty {
        let members = match self.prune_ty(ty) {
            Ty::Union(ms) => ms,
            other => vec![other],
        };
        let prim = pred.primitive_ty();
        let mut kept = Vec::new();
        for m in &members {
            let pruned = self.prune_ty(m);
            if !ty_has_direct_var(&pruned) && !self.ty_contains_named_or_var(&pruned) {
                if let Some(ref prim_ty) = prim {
                    let narrowed = if negated {
                        Ty::subtract(&pruned, prim_ty)
                    } else {
                        Ty::intersection(vec![pruned, prim_ty.clone()])
                    };
                    if !matches!(narrowed, Ty::Never) {
                        kept.push(narrowed);
                    }
                    continue;
                }
            }
            let (may_match, may_fail) = self.ty_pred_outcome(&pruned, pred);
            if if negated { may_fail } else { may_match } {
                kept.push(pruned);
            }
        }
        if kept.is_empty() {
            Ty::Never
        } else {
            Ty::union(kept)
        }
    }

    /// Unifier-aware narrowing of `ty` by an exact singleton/unit literal
    /// equality (`negated == false`) or inequality (`negated == true`),
    /// inspecting underlying alias and contract representations (including
    /// sealed `opaque` ones) before concluding a slice is disjoint (`Ty::Never`).
    fn narrow_ty_by_exact_lit(&self, ty: &Ty, lit_ty: &Ty, negated: bool) -> Ty {
        let members = match self.prune_ty(ty) {
            Ty::Union(ms) => ms,
            other => vec![other],
        };
        let mut kept = Vec::new();
        for m in &members {
            let pruned = self.prune_ty(m);
            if !ty_has_direct_var(&pruned) && !self.ty_contains_named_or_var(&pruned) {
                let narrowed = if negated {
                    Ty::subtract(&pruned, lit_ty)
                } else {
                    Ty::intersection(vec![pruned, lit_ty.clone()])
                };
                if !matches!(narrowed, Ty::Never) {
                    kept.push(narrowed);
                }
                continue;
            }
            let (may_match, may_fail) = self.ty_exact_lit_outcome(&pruned, lit_ty);
            if if negated { may_fail } else { may_match } {
                kept.push(pruned);
            }
        }
        if kept.is_empty() {
            Ty::Never
        } else {
            Ty::union(kept)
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
        // Prune only the top-level link chain so boxed `Ty::Var` DAG nodes
        // inside compound scrutinees stay shared instead of flattening through
        // lossy `resolve_ty`.
        let mut remaining = self.prune_ty(&scrut_ty);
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
            let step_rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let rem_cost = crate::common::ty_node_count_capped(
                &remaining,
                step_rem.saturating_add(1),
            )
            .max(1);
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(rem_cost);
            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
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
                        let boxed_rem = self.box_mono_ty(remaining.clone());
                        let boxed_matched = self.box_mono_ty(matched);
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(boxed_rem));
                        let body_res = self.with_decl_scope_and_effects_ty(
                            eff,
                            &arm.body.span,
                            |u| {
                                let g_ty = u.infer(guard, eff)?;
                                u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                                let prev_inp = u.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                    c.active_input.replace(boxed_matched.clone())
                                });
                                u.scopes.env.insert(*sym, Scheme::mono(boxed_matched));
                                let res =
                                    u.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                                if let (Some(ctx), Some(old)) =
                                    (u.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                res
                            },
                        );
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
                        if let Some((eg, _)) = narrowing.else_guard {
                            if eg.sym == *sym {
                                remaining = self.narrow_set_by_pred(&remaining, eg.pred, eg.negated);
                            }
                        }
                        continue;
                    }
                }

                // Case 2: Singleton equality/inequality guard (`| n if n == 0`, `| n if n != 0`).
                if let Some((g_sym, lit_ty, negated)) = self.extract_eq_literal_guard(guard) {
                    if g_sym == *sym {
                        let matched = self.narrow_ty_by_exact_lit(&remaining, &lit_ty, negated);
                        if matches!(matched, Ty::Never) {
                            if in_inter {
                                continue;
                            }
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining value satisfies this guard",
                                &guard.span,
                            ));
                        }
                        let boxed_rem = self.box_mono_ty(remaining.clone());
                        let boxed_matched = self.box_mono_ty(matched);
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(boxed_rem));
                        let body_res = self.with_decl_scope_and_effects_ty(
                            eff,
                            &arm.body.span,
                            |u| {
                                let g_ty = u.infer(guard, eff)?;
                                u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                                let prev_inp = u.trackers.intersection_arm_ctx.as_mut().map(|c| {
                                    c.active_input.replace(boxed_matched.clone())
                                });
                                u.scopes.env.insert(*sym, Scheme::mono(boxed_matched));
                                let res =
                                    u.infer_or_check_scoped_branch(&arm.body, expected, eff, in_inter);
                                if let (Some(ctx), Some(old)) =
                                    (u.trackers.intersection_arm_ctx.as_mut(), prev_inp)
                                {
                                    ctx.active_input = old;
                                }
                                res
                            },
                        );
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
                        remaining = self.narrow_ty_by_exact_lit(&remaining, &lit_ty, !negated);
                        continue;
                    }
                }
            }

            // Case 3: Unconditional catch-all (`_` or bare symbol `x`).
            if arm.guard.is_none() {
                match &arm.pattern.item {
                    Pattern::Wildcard => {
                        let boxed_rem = self.box_mono_ty(remaining.clone());
                        let prev_state = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                c.active_input.replace(boxed_rem),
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
                        let boxed_rem = self.box_mono_ty(remaining.clone());
                        let prev = self.scopes.env.insert(*sym, Scheme::mono(boxed_rem.clone()));
                        let prev_state = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                            (
                                c.active_input.replace(boxed_rem),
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

            // Case 4: Exact singleton / unit literal pattern (`"a"`, `0`, `True`, `False`, `()`,
            // including wrapped `0 as z` and `(0 :: T)` patterns).
            if let Some(pat_ty) = pattern_exact_ty(&arm.pattern.item) {
                let matched = self.narrow_ty_by_exact_lit(&remaining, &pat_ty, false);
                if matches!(matched, Ty::Never) {
                    if in_inter {
                        continue;
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Pattern `{}` cannot match any remaining value of type `{}`",
                            pat_ty,
                            self.resolve_ty(&remaining)
                        ),
                        &arm.pattern.span,
                    ));
                }
                let mut bound = Vec::new();
                self.bind_pattern(&arm.pattern, &matched, &mut bound, true)?;
                let mut saved = Vec::with_capacity(bound.len());
                for (sym, ty) in bound {
                    let boxed = self.box_mono_ty(ty);
                    saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
                }
                let boxed_matched = self.box_mono_ty(matched);
                let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                    c.active_input.replace(boxed_matched)
                });
                let arm_res = self.with_decl_scope_and_effects_ty(
                    eff,
                    &arm.body.span,
                    |u| -> Result<Ty, Syntax> {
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
                    },
                );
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
                    remaining = self.narrow_ty_by_exact_lit(&remaining, &pat_ty, true);
                }
                continue;
            }

            // Case 5: Exact arbitrary-arity tuple pattern with literal / wildcard / symbol slots
            // (enabling exact Castagna Cartesian subtraction across k-argument multi-dispatch).
            if let Pattern::Tuple(_) = &arm.pattern.item {
                let rem_for_pat = self.prune_ty_for_pattern(&remaining, &arm.pattern.item);
                if let Some(pat_dom) = self.pattern_domain_against(&arm.pattern.item, &rem_for_pat) {
                    let matched = Ty::intersection(vec![rem_for_pat.clone(), pat_dom.clone()]);
                    if matches!(matched, Ty::Never) {
                        if in_inter {
                            continue;
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Tuple pattern `{}` cannot match any remaining value of type `{}`",
                                pat_dom,
                                self.resolve_ty(&remaining)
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
                        let boxed = self.box_mono_ty(ty);
                        saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
                    }
                    let boxed_matched = self.box_mono_ty(matched);
                    let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                        c.active_input.replace(boxed_matched)
                    });
                    let arm_res = self.with_decl_scope_and_effects_ty(
                        eff,
                        &arm.body.span,
                        |u| -> Result<Ty, Syntax> {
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
                        },
                    );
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
                        remaining = Ty::subtract(&rem_for_pat, &pat_dom);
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
            let target_ty = if let Some(ref matched) = matched_members {
                if matched.is_empty() {
                    if in_inter {
                        continue;
                    }
                    return Err(Syntax::error(
                        "Pattern does not match any remaining member of type",
                        &arm.pattern.span,
                    ));
                }
                self.synthesize_pattern_target_ty(matched, &arm.pattern.item)
            } else {
                remaining.clone()
            };

            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &target_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                let boxed = self.box_mono_ty(ty);
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
            }
            let boxed_target = self.box_mono_ty(target_ty.clone());
            let prev_inp = self.trackers.intersection_arm_ctx.as_mut().map(|c| {
                c.active_input.replace(boxed_target)
            });
            let arm_res = self.with_decl_scope_and_effects_ty(
                eff,
                &arm.body.span,
                |u| -> Result<Ty, Syntax> {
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
                },
            );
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
                    if !ty_has_direct_var(&remaining)
                        && !ty_has_direct_var(&target_ty)
                        && !self.ty_contains_named_or_var(&remaining)
                        && !self.ty_contains_named_or_var(&target_ty)
                    {
                        remaining = Ty::subtract(&remaining, &target_ty);
                    } else if let Ty::Union(ms) = remaining.clone() {
                        let kept: Vec<Ty> = ms
                            .into_iter()
                            .filter(|m| {
                                let in_matched =
                                    matched_members.as_ref().is_none_or(|mm| mm.contains(m));
                                !(in_matched
                                    && (m == &target_ty
                                        || self.is_irrefutable_for_ty(&arm.pattern.item, m)))
                            })
                            .collect();
                        remaining = if kept.is_empty() {
                            Ty::Never
                        } else {
                            Ty::union(kept)
                        };
                    } else if remaining == target_ty
                        || self.is_irrefutable_for_ty(&arm.pattern.item, &remaining)
                    {
                        remaining = Ty::Never;
                    }
                } else {
                    covered_structural.push(arm_idx);
                    let rem_members = match &remaining {
                        Ty::Union(ms) => ms.clone(),
                        other => vec![other.clone()],
                    };
                    let cov_pats: Vec<&Pattern<UniqueSymbol>> = covered_structural
                        .iter()
                        .map(|&idx| &arms[idx].pattern.item)
                        .collect();
                    let mut pruned_rem_members = Vec::with_capacity(rem_members.len());
                    for m in &rem_members {
                        let pm = self.prune_ty_for_exhaust_patterns(m, &cov_pats, span)?;
                        Self::push_flattened_union_members(&mut pruned_rem_members, pm);
                    }
                    let normal_kind = ArmGuardKind::Normal;
                    let covered_pairs: Vec<(&Pattern<UniqueSymbol>, &ArmGuardKind)> =
                        covered_structural
                            .iter()
                            .map(|&idx| (&arms[idx].pattern.item, &normal_kind))
                            .collect();
                    let mut lookup = self.exhaust_lookup();
                    let uncovered_res = exhaust::uncovered_union_members(
                        &covered_pairs,
                        &pruned_rem_members,
                        &mut lookup,
                    );
                    if lookup.budget_hit {
                        return Err(Syntax::error(
                            "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                            span,
                        ));
                    }
                    if let Ok(uncovered) = uncovered_res {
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
                let pruned: Vec<Ty> = inter_inferred_outputs
                    .iter()
                    .map(|t| self.prune_ty(t))
                    .collect();
                Ty::union(pruned)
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
                    if self.limits.resolve_type_budget == 0 {
                        return false;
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

    /// Computes the exact set-theoretic domain matched by `pat` against `ty` for
    /// arbitrary-arity tuples built from literals, wildcards, symbols, and nested tuples.
    ///
    /// Returns `None` whenever a named alias/contract or type variable overlaps
    /// `pat` at runtime so raw syntactic `Ty::intersection`/`Ty::subtract` cannot
    /// safely decide disjointness; callers fall through to conservative
    /// structural pattern narrowing (Case 6).
    fn pattern_domain_against(&self, pat: &Pattern<UniqueSymbol>, ty: &Ty) -> Option<Ty> {
        let pruned = self.prune_ty(ty);
        if let Ty::Union(members) = pruned {
            let mut slices = Vec::new();
            for m in &members {
                let sub = self.pattern_domain_against(pat, m)?;
                if matches!(sub, Ty::Never) {
                    continue;
                }
                if self.ty_contains_named_or_var(m) && m != &sub {
                    return None;
                }
                let inter = Ty::intersection(vec![m.clone(), sub]);
                if !matches!(inter, Ty::Never) {
                    slices.push(inter);
                }
            }
            return Some(Ty::union(slices));
        }
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) => Some(ty.clone()),
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.pattern_domain_against(&inner.item, &pruned)
            }
            Pattern::Tuple(elems) => match &pruned {
                Ty::Tuple(ts) if ts.len() == elems.len() => {
                    let mut slots = Vec::with_capacity(elems.len());
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        let slot_dom = self.pattern_domain_against(&e.item, t)?;
                        if matches!(slot_dom, Ty::Never)
                            || (!ty_has_direct_var(t)
                                && !self.ty_contains_named_or_var(t)
                                && matches!(
                                    Ty::intersection(vec![t.clone(), slot_dom.clone()]),
                                    Ty::Never
                                ))
                        {
                            return Some(Ty::Never);
                        }
                        slots.push(slot_dom);
                    }
                    Some(Ty::Tuple(slots))
                }
                Ty::Tuple(_) => Some(Ty::Never),
                _ => {
                    if self.pat_can_match_ty_conservative(pat, &pruned) {
                        None
                    } else {
                        Some(Ty::Never)
                    }
                }
            },
            other => {
                let ex = pattern_exact_ty(other)?;
                if !ty_has_direct_var(&pruned) && !self.ty_contains_named_or_var(&pruned) {
                    Some(ex)
                } else if self.ty_exact_lit_outcome(&pruned, &ex).0 {
                    None
                } else {
                    Some(Ty::Never)
                }
            }
        }
    }
}

/// Returns `true` when `ty` contains any syntactic `Ty::Var(_)` node without
/// dereferencing arena links (capped at 256 visited nodes, returning `true`
/// conservatively on cap exhaustion so raw `Ty::subtract`/`Ty::intersection`
/// never run on unexpanded boxed DAGs).
fn ty_has_direct_var(ty: &Ty) -> bool {
    let mut stack = vec![ty];
    let mut visited = 0usize;
    while let Some(cur) = stack.pop() {
        visited += 1;
        if visited > 256 {
            return true;
        }
        match cur {
            Ty::Var(_) => return true,
            Ty::Union(ms) | Ty::Intersection(ms) | Ty::Tuple(ms) | Ty::Named(_, ms) => {
                stack.extend(ms.iter());
            }
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => stack.push(inner),
            Ty::Map(k, v)
            | Ty::EffectHandle {
                arg: k, ret: v, ..
            } => {
                stack.push(k);
                stack.push(v);
            }
            Ty::Function { arg, ret, .. } => {
                stack.push(arg);
                stack.push(ret);
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut r = row;
                while let FieldRow::Extend { ty: ft, tail, .. } = r {
                    visited += 1;
                    if visited > 256 {
                        return true;
                    }
                    stack.push(ft);
                    r = tail;
                }
            }
            _ => {}
        }
    }
    false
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
