use crate::{
    common::{
        Lit,
        Span, Spanned,
        EffectRow, EffectTag, FieldRow, RecordConstraint, Scheme, SingletonTy, Ty, VarKind,
    },
    compat::*,
    compiler::{exhaust, syntax::Syntax},
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, MatchArm, Pattern, ScopedHandle, ScopedRestart, TypeExpr, SST},
    },
};

use super::Unifier;

enum MatchScrutineeKind {
    Set(Ty),
    Union(Vec<Ty>),
    Plain(Ty),
}

struct HandleArmSetup {
    arm_skolems: HashSet<u64>,
    entered_skolem_level: bool,
    saved: Vec<(UniqueSymbol, Option<Scheme>)>,
    saved_cap_schemes: Option<(UniqueSymbol, Option<Arc<super::ModuleExports>>)>,
    arm_non_handle_tys: Vec<Ty>,
}

impl Unifier {
    #[inline(never)]
    fn classify_match_scrutinee(
        &mut self,
        scrutinee: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<MatchScrutineeKind, Syntax> {
        let scrut_ty = self.infer(scrutinee, eff)?;
        let pruned_scrut = self.prune_ty(&scrut_ty);
        let union_has_set_atoms = matches!(
            &pruned_scrut,
            Ty::Union(ms) if ms.iter().any(|m| matches!(
                self.prune_ty(m),
                Ty::Singleton(_) | Ty::Neg(_) | Ty::Intersection(_) | Ty::Never
            ))
        );
        if self.trackers.intersection_arm_ctx.is_some()
            || union_has_set_atoms
            || matches!(
                pruned_scrut,
                Ty::Singleton(_) | Ty::Neg(_) | Ty::Intersection(_) | Ty::Never
            )
        {
            return Ok(MatchScrutineeKind::Set(pruned_scrut));
        }
        if let Ty::Union(members) = pruned_scrut {
            return Ok(MatchScrutineeKind::Union(members));
        }
        Ok(MatchScrutineeKind::Plain(scrut_ty))
    }

    #[inline(never)]
    pub(super) fn infer_match_with_expected(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        match self.classify_match_scrutinee(scrutinee, eff)? {
            MatchScrutineeKind::Set(pruned_scrut) => {
                self.infer_set_match_hybrid(pruned_scrut, arms, expected, eff, span)
            }
            MatchScrutineeKind::Union(members) => {
                self.infer_union_match_hybrid(members, arms, expected, eff, span)
            }
            MatchScrutineeKind::Plain(scrut_ty) => {
                self.infer_match_plain(scrut_ty, arms, expected, eff, span)
            }
        }
    }

    #[inline(never)]
    fn infer_match_plain(
        &mut self,
        scrut_ty: Ty,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut result_ty: Option<Ty> = expected.cloned();

        for arm in arms {
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &scrut_ty, &mut bound, true)?;
            for (sym, ty) in bound {
                let boxed = self.box_mono_ty(ty);
                self.scopes.env.insert(sym, Scheme::mono(boxed));
            }
            let arm_res: Result<Ty, Syntax> = self.with_decl_scope_and_effects_ty(
                eff,
                &arm.body.span,
                |u| {
                    let mut narrowed = Vec::new();
                    if let Some(guard) = &arm.guard {
                        let g_ty = u.infer(guard, eff)?;
                        u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                        narrowed = u.apply_guard_narrowing_for_arm(guard)?;
                    }
                    let body_res = match expected {
                        Some(exp) => u.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                        None => u.infer(&arm.body, eff),
                    };
                    for (sym, old) in narrowed.into_iter().rev() {
                        u.scopes.env.insert(sym, old);
                    }
                    body_res
                },
            );
            let body_ty = arm_res?;
            if expected.is_none() {
                let joined = match result_ty.take() {
                    Some(prev) => self.join_effect_types(&prev, &body_ty, &arm.body.span)?,
                    None => body_ty,
                };
                result_ty = Some(joined);
            }
        }

        let arm_pats: Vec<&Pattern<UniqueSymbol>> = arms.iter().map(|a| &a.pattern.item).collect();
        let resolved_scrut = self.prune_ty_for_exhaust_patterns(&scrut_ty, &arm_pats, span)?;
        let mut lookup = self.exhaust_lookup();
        exhaust::check_match(arms, &resolved_scrut, span, &mut lookup)?;
        if lookup.budget_hit {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during pattern exhaustiveness checking",
                span,
            ));
        }

        Ok(result_ty.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
    }

    pub(super) fn infer_restart(
        &mut self,
        sr: &ScopedRestart<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        self.infer_restart_with_expected(sr, None, eff)
    }

    pub(super) fn infer_restart_with_expected(
        &mut self,
        sr: &ScopedRestart<Spanned<SST>>,
        expected: Option<&Ty>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let mut body_ty = self.with_decl_scope_and_effects_ty(
            eff,
            &sr.body.span,
            |u| match expected {
                Some(exp) => {
                    u.check_expr(&sr.body, exp, eff)?;
                    Ok(exp.clone())
                }
                None => u.infer(&sr.body, eff),
            },
        )?;
        for arm in &sr.arms {
            let arg_ty = self.fresh_ty_var(VarKind::Any);
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &arg_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                let boxed = self.box_mono_ty(ty);
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
            }
            let arm_res = self.with_decl_scope_and_effects_ty_extra(
                eff,
                &[&arg_ty],
                &[],
                &arm.body.span,
                |u| match expected {
                    Some(exp) => u.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                    None => u.infer(&arm.body, eff),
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
            let arm_ty = arm_res?;
            if expected.is_none() {
                body_ty = self.join_effect_types(&body_ty, &arm_ty, &arm.body.span)?;
            }
        }
        Ok(body_ty)
    }

    pub(super) fn infer_handle(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        outer_eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.infer_handle_with_expected(sh, None, outer_eff, span)
    }

    /// Extracts static named condition/warning tags (`raise :tag` / `warn :tag`)
    /// when a `raise` or `warn` expression statically constructs a `(:tag, payload)`
    /// pair or has a singleton keyword-tagged tuple type, falling back to the broad
    /// `Condition` / `Warning` supertag for dynamic values.
    pub(super) fn infer_signal_tags(
        &self,
        expr: &Spanned<SST>,
        expr_ty: &Ty,
        is_warn: bool,
    ) -> Vec<EffectTag> {
        let make_named = |kw: &str| {
            let formatted = format!(":{}", kw);
            if is_warn {
                EffectTag::warning_named(formatted)
            } else {
                EffectTag::condition_named(formatted)
            }
        };
        let make_broad = || {
            if is_warn {
                EffectTag::warning()
            } else {
                EffectTag::condition()
            }
        };

        let mut cur = expr;
        while let SST::Base(Base::TypeAscribe(inner, _)) = &cur.item {
            cur = inner;
        }
        if let SST::Base(Base::Tuple(elems)) = &cur.item {
            if elems.len() == 2 {
                if let SST::Base(Base::Lit(Lit::Keyword(tag))) = &elems[0].item {
                    return vec![make_named(tag)];
                }
            }
        }
        if let Ty::Tuple(elems) = self.prune_ty(expr_ty) {
            if elems.len() == 2 {
                if let Ty::Singleton(SingletonTy::Keyword(tag)) = self.prune_ty(&elems[0]) {
                    return vec![make_named(&tag)];
                }
            }
        }
        vec![make_broad()]
    }

    #[inline(never)]
    pub(super) fn infer_handle_with_expected(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        expected: Option<&Ty>,
        outer_eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let body_eff = self.fresh_effect_row();
        let handle_ret = self.with_decl_scope_and_effects_ty(
            &body_eff,
            &sh.body.span,
            |u| match expected {
                Some(exp) => {
                    u.check_expr(&sh.body, exp, &body_eff)?;
                    Ok(exp.clone())
                }
                None => u.infer(&sh.body, &body_eff),
            },
        )?;
        self.infer_handle_arms_and_discharge(sh, handle_ret, body_eff, expected, outer_eff, span)
    }

    #[inline(never)]
    fn infer_handle_arms_and_discharge(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        handle_ret: Ty,
        body_eff: EffectRow,
        expected: Option<&Ty>,
        outer_eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        // Box `handle_ret` once before cloning it across the 8 `cap` record /
        // scheme slots per arm so nested `handle ... with cap do` chains stay
        // linear in arena size instead of blowing up as `8^N`.
        let handle_ret = self.box_mono_ty(handle_ret);

        let mut discharged: BTreeSet<EffectTag> = BTreeSet::new();

        for arm in &sh.arms {
            self.infer_single_handle_arm(
                sh,
                arm,
                &handle_ret,
                &body_eff,
                expected,
                outer_eff,
                &mut discharged,
            )?;
        }

        // Discharge all fully handled effects from `body_eff` and forward any
        // remaining effects into `outer_eff`:
        //   body_eff ~ <discharged... | outer_eff>
        let mut expected_body_eff = outer_eff.clone();
        for tag in discharged.into_iter().rev() {
            expected_body_eff = EffectRow::Extend {
                tag,
                tail: Box::new(expected_body_eff),
            };
        }
        self.unify_effect_row(&body_eff, &expected_body_eff, span)?;

        Ok(handle_ret)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_single_handle_arm(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        arm: &crate::construct::tree::ScopedHandleArm<Spanned<SST>>,
        handle_ret: &Ty,
        body_eff: &EffectRow,
        expected: Option<&Ty>,
        outer_eff: &EffectRow,
        discharged: &mut BTreeSet<EffectTag>,
    ) -> Result<(), Syntax> {
        let mut setup = self.setup_handle_arm(sh, arm, handle_ret, outer_eff, discharged)?;
        let arm_non_handle_refs: Vec<&Ty> = setup.arm_non_handle_tys.iter().collect();
        let arm_res = self.with_decl_scope_and_effects_ty_extra(
            outer_eff,
            &arm_non_handle_refs,
            &[body_eff],
            &arm.body.span,
            |u| -> Result<Ty, Syntax> {
                let mut narrowed = Vec::new();
                if let Some(guard) = &arm.guard {
                    let g_ty = u.infer(guard, outer_eff)?;
                    u.unify(&g_ty, &Ty::Bool, &guard.span)?;
                    narrowed = u.apply_guard_narrowing_for_arm(guard)?;
                }
                let res = match expected {
                    Some(exp) => u.check_expr(&arm.body, exp, outer_eff).map(|()| exp.clone()),
                    None => u.infer(&arm.body, outer_eff),
                };
                for (sym, old) in narrowed.into_iter().rev() {
                    u.scopes.env.insert(sym, old);
                }
                res
            },
        );
        self.finish_handle_arm(&mut setup, arm, handle_ret, expected, arm_res)
    }

    #[inline(never)]
    fn finish_handle_arm(
        &mut self,
        setup: &mut HandleArmSetup,
        arm: &crate::construct::tree::ScopedHandleArm<Spanned<SST>>,
        handle_ret: &Ty,
        expected: Option<&Ty>,
        arm_res: Result<Ty, Syntax>,
    ) -> Result<(), Syntax> {
        let arm_skolems = core::mem::take(&mut setup.arm_skolems);
        let entered_skolem_level = setup.entered_skolem_level;
        let saved = core::mem::take(&mut setup.saved);
        let saved_cap_schemes = setup.saved_cap_schemes.take();
        if let Some((cap_sym, prev_schemes)) = saved_cap_schemes {
            match prev_schemes {
                Some(old) => {
                    self.scopes.modules.insert(cap_sym, old);
                }
                None => {
                    self.scopes.modules.remove(&cap_sym);
                }
            }
        }
        for (sym, prev) in saved.into_iter().rev() {
            match prev {
                Some(old) => {
                    self.scopes.env.insert(sym, old);
                }
                None => {
                    self.scopes.env.remove(&sym);
                }
            }
        }
        let unify_arm_res = match arm_res {
            Ok(arm_ty) => {
                if expected.is_none() {
                    self.unify(handle_ret, &arm_ty, &arm.body.span)
                } else {
                    Ok(())
                }
            }
            Err(err) => Err(err),
        };
        if entered_skolem_level {
            self.arena.level -= 1;
        }
        unify_arm_res?;
        if let Some(escaped) = self.find_escaped_skolem(handle_ret, &arm_skolems) {
            return Err(Syntax::error(
                &format!(
                    "Rigid polymorphic type variable `{}` cannot escape its `handle` arm into the handler return type",
                    escaped
                ),
                &arm.body.span,
            ));
        }
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn setup_handle_arm(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        arm: &crate::construct::tree::ScopedHandleArm<Spanned<SST>>,
        handle_ret: &Ty,
        outer_eff: &EffectRow,
        discharged: &mut BTreeSet<EffectTag>,
    ) -> Result<Box<HandleArmSetup>, Syntax> {
        let mut arm_skolems: HashSet<u64> = HashSet::new();
        let mut entered_skolem_level = false;
        let (resume_arg_ty, decline_eff, bound) = match &arm.matcher {
                HandleArmMatch::Effect(eff_expr) => {
                    let raw_handle_ty = self.infer(eff_expr, outer_eff)?;
                    // Soundness: look up polymorphic effect schemes by generative
                    // `EffectTag` (never by syntactic `Base::Symbol`), so record
                    // projections `m.p`, non-generalized bindings `p = id Par-Map`,
                    // and `mut p = Par-Map` are ALWAYS instantiated with rigid
                    // scoped Skolems at `self.arena.level + 1`.
                    let eff_handle_ty = match self.prune_ty(&raw_handle_ty) {
                        Ty::EffectHandle { ref tag, .. } => {
                            if let Some(sch) = self.effects.poly_effect_schemes.get(tag).cloned() {
                                self.arena.level += 1;
                                entered_skolem_level = true;
                                let mut subst = HashMap::new();
                                for (idx, &(vid, _)) in sch.ty_vars.iter().enumerate() {
                                    let sk = self.fresh_skolem(&format!("pe{}", idx));
                                    if let Ty::Skolem(id, _) = sk {
                                        arm_skolems.insert(id);
                                    }
                                    subst.insert(vid, sk);
                                }
                                let mut budget = super::MAX_RESOLVE_NODES;
                                self.apply_subst(&sch.ty, &subst, &HashMap::new(), &mut budget)
                                    .unwrap_or(sch.ty)
                            } else {
                                raw_handle_ty
                            }
                        }
                        _ => raw_handle_ty,
                    };
                    match self.prune_ty(&eff_handle_ty) {
                        Ty::EffectHandle { tag, arg, ret } => {
                            let mut bound = Vec::new();
                            if let Err(err) = self.bind_pattern(&arm.pattern, &arg, &mut bound, true) {
                                if entered_skolem_level {
                                    self.arena.level -= 1;
                                }
                                return Err(err);
                            }
                            if arm.guard.is_none()
                                && self.is_irrefutable_for_ty(&arm.pattern.item, &arg)
                            {
                                discharged.insert(tag.clone());
                            }
                            let decline_eff = EffectRow::Extend {
                                tag,
                                tail: Box::new(self.fresh_effect_row()),
                            };
                            (*ret, decline_eff, bound)
                        }
                        other => {
                            if entered_skolem_level {
                                self.arena.level -= 1;
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Expected an algebraic effect handle in `handle` arm, found `{}` (to catch a condition raised with `raise`, write `| raise <pattern> -> ...`)",
                                    self.resolve_ty(&other)
                                ),
                                &eff_expr.span,
                            ))
                        }
                    }
                }
                HandleArmMatch::Raise => {
                    let cond_ty = self.fresh_ty_var(VarKind::Any);
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &cond_ty, &mut bound, true)?;
                    let decline_tag = match unwrap_as_typed(&arm.pattern.item) {
                        Pattern::Tuple(elems)
                            if elems.len() == 2
                                && matches!(
                                    unwrap_as_typed(&elems[0].item),
                                    Pattern::Lit(Lit::Keyword(_))
                                ) =>
                        {
                            let Pattern::Lit(Lit::Keyword(tag_name)) =
                                unwrap_as_typed(&elems[0].item)
                            else {
                                unreachable!()
                            };
                            let named = EffectTag::condition_named(format!(":{}", tag_name));
                            if arm.guard.is_none() && is_unconditional_wildcard(&elems[1].item) {
                                discharged.insert(named.clone());
                            }
                            named
                        }
                        other => {
                            if arm.guard.is_none() && is_unconditional_wildcard(other) {
                                discharged.insert(EffectTag::condition());
                            }
                            EffectTag::condition()
                        }
                    };
                    let decline_eff = EffectRow::Extend {
                        tag: decline_tag,
                        tail: Box::new(self.fresh_effect_row()),
                    };
                    (self.fresh_ty_var(VarKind::Any), decline_eff, bound)
                }
                HandleArmMatch::Warn => {
                    let warn_ty = self.fresh_ty_var(VarKind::Any);
                    let mut bound = Vec::new();
                    self.bind_pattern(&arm.pattern, &warn_ty, &mut bound, true)?;
                    let decline_tag = match unwrap_as_typed(&arm.pattern.item) {
                        Pattern::Tuple(elems)
                            if elems.len() == 2
                                && matches!(
                                    unwrap_as_typed(&elems[0].item),
                                    Pattern::Lit(Lit::Keyword(_))
                                ) =>
                        {
                            let Pattern::Lit(Lit::Keyword(tag_name)) =
                                unwrap_as_typed(&elems[0].item)
                            else {
                                unreachable!()
                            };
                            let named = EffectTag::warning_named(format!(":{}", tag_name));
                            if arm.guard.is_none() && is_unconditional_wildcard(&elems[1].item) {
                                discharged.insert(named.clone());
                            }
                            named
                        }
                        other => {
                            if arm.guard.is_none() && is_unconditional_wildcard(other) {
                                discharged.insert(EffectTag::warning());
                            }
                            EffectTag::warning()
                        }
                    };
                    let decline_eff = EffectRow::Extend {
                        tag: decline_tag,
                        tail: Box::new(self.fresh_effect_row()),
                    };
                    (Ty::Unit, decline_eff, bound)
                }
            };

            let mut saved = Vec::with_capacity(bound.len() + 1);
            for (sym, ty) in bound {
                let boxed = self.box_mono_ty(ty);
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
            }

            let mut saved_cap_schemes: Option<(UniqueSymbol, Option<Arc<super::ModuleExports>>)> =
                None;
            let mut arm_non_handle_tys: Vec<Ty> = vec![resume_arg_ty.clone()];
            if let Some(cap_sym) = sh.cap_sym {
                let mut cap_fields = BTreeMap::new();
                let mut cap_schemes = HashMap::new();
                cap_fields.insert(
                    "decline".to_string(),
                    Ty::Function {
                        arg: Box::new(Ty::Unit),
                        ret: Box::new(handle_ret.clone()),
                        effect: decline_eff,
                    },
                );
                cap_fields.insert(
                    "has-restart".to_string(),
                    Ty::Function {
                        arg: Box::new(Ty::Keyword),
                        ret: Box::new(Ty::Bool),
                        effect: self.fresh_effect_row(),
                    },
                );
                let restart_arg_ty = self.fresh_ty_var(VarKind::Any);
                if let Ty::Var(id) = restart_arg_ty {
                    self.effects.escape_sink_ty_vars.insert(id, ());
                }
                arm_non_handle_tys.push(restart_arg_ty.clone());
                cap_fields.insert(
                    "restart".to_string(),
                    Ty::Function {
                        arg: Box::new(Ty::Keyword),
                        ret: Box::new(Ty::Function {
                            arg: Box::new(restart_arg_ty),
                            ret: Box::new(handle_ret.clone()),
                            effect: outer_eff.clone(),
                        }),
                        effect: self.fresh_effect_row(),
                    },
                );
                let poly_restart_arg_id = match self.fresh_ty_var(VarKind::Any) {
                    Ty::Var(id) => id,
                    _ => unreachable!(),
                };
                self.effects.escape_sink_ty_vars.insert(poly_restart_arg_id, ());
                let poly_restart_eff_id = self.fresh_effect_row_var();
                cap_schemes.insert(
                    "restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_restart_arg_id, VarKind::Any)],
                        row_vars: vec![poly_restart_eff_id],
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        record_constraints: Vec::new(),
                        trait_bounds: Vec::new(),
                        escape_sink_ty_vars: vec![poly_restart_arg_id],
                        escape_sink_row_vars: Vec::new(),
                        ty: Ty::Function {
                            arg: Box::new(Ty::Keyword),
                            ret: Box::new(Ty::Function {
                                arg: Box::new(Ty::Var(poly_restart_arg_id)),
                                ret: Box::new(handle_ret.clone()),
                                effect: outer_eff.clone(),
                            }),
                            effect: EffectRow::Var(poly_restart_eff_id),
                        },
                    },
                );
                cap_fields.insert("restarts".to_string(), Ty::List(Box::new(Ty::Keyword)));
                cap_fields.insert(
                    "resume".to_string(),
                    Ty::Function {
                        arg: Box::new(resume_arg_ty.clone()),
                        ret: Box::new(handle_ret.clone()),
                        effect: self.fresh_effect_row(),
                    },
                );
                let try_restart_arg_ty = self.fresh_ty_var(VarKind::Any);
                if let Ty::Var(id) = try_restart_arg_ty {
                    self.effects.escape_sink_ty_vars.insert(id, ());
                }
                arm_non_handle_tys.push(try_restart_arg_ty.clone());
                cap_fields.insert(
                    "try-restart".to_string(),
                    Ty::Function {
                        arg: Box::new(Ty::Keyword),
                        ret: Box::new(Ty::Function {
                            arg: Box::new(try_restart_arg_ty),
                            ret: Box::new(Ty::Function {
                                arg: Box::new(handle_ret.clone()),
                                ret: Box::new(handle_ret.clone()),
                                effect: outer_eff.clone(),
                            }),
                            effect: self.fresh_effect_row(),
                        }),
                        effect: self.fresh_effect_row(),
                    },
                );
                let poly_try_arg_id = match self.fresh_ty_var(VarKind::Any) {
                    Ty::Var(id) => id,
                    _ => unreachable!(),
                };
                self.effects.escape_sink_ty_vars.insert(poly_try_arg_id, ());
                let poly_try_eff1 = self.fresh_effect_row_var();
                let poly_try_eff2 = self.fresh_effect_row_var();
                cap_schemes.insert(
                    "try-restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_try_arg_id, VarKind::Any)],
                        row_vars: vec![poly_try_eff1, poly_try_eff2],
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        record_constraints: Vec::new(),
                        trait_bounds: Vec::new(),
                        escape_sink_ty_vars: vec![poly_try_arg_id],
                        escape_sink_row_vars: Vec::new(),
                        ty: Ty::Function {
                            arg: Box::new(Ty::Keyword),
                            ret: Box::new(Ty::Function {
                                arg: Box::new(Ty::Var(poly_try_arg_id)),
                                ret: Box::new(Ty::Function {
                                    arg: Box::new(handle_ret.clone()),
                                    ret: Box::new(handle_ret.clone()),
                                    effect: outer_eff.clone(),
                                }),
                                effect: EffectRow::Var(poly_try_eff2),
                            }),
                            effect: EffectRow::Var(poly_try_eff1),
                        },
                    },
                );
                let cap_record = self.box_mono_ty(Ty::Record(FieldRow::from_fields(cap_fields, None)));
                saved.push((cap_sym, self.scopes.env.insert(cap_sym, Scheme::mono(cap_record))));
                saved_cap_schemes = Some((
                    cap_sym,
                    self.scopes.modules.insert(
                        cap_sym,
                        Arc::new(super::ModuleExports {
                            schemes: cap_schemes,
                            ..super::ModuleExports::default()
                        }),
                    ),
                ));
            }

        Ok(Box::new(HandleArmSetup {
            arm_skolems,
            entered_skolem_level,
            saved,
            saved_cap_schemes,
            arm_non_handle_tys,
        }))
    }

    /// Counts the flattened number of non-union leaf members reachable from
    /// `ty` through `TyVarState::Link` chains and nested `Ty::Union` nodes,
    /// capped at `cap` (and returning at least `1` whenever `cap > 0`).
    fn union_leaf_arity_capped(&self, ty: &Ty, cap: usize) -> usize {
        if cap == 0 {
            return 0;
        }
        let mut stack: Vec<&Ty> = vec![ty];
        let mut leaves = 0usize;
        let mut steps = 0usize;
        let step_limit = cap.saturating_mul(2).max(64);
        while let Some(cur) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > step_limit {
                return cap;
            }
            match self.prune_ty_ref(cur) {
                Ty::Union(ms) => {
                    if leaves
                        .saturating_add(stack.len())
                        .saturating_add(ms.len())
                        >= cap
                    {
                        return cap;
                    }
                    for m in ms {
                        stack.push(m);
                    }
                }
                _ => {
                    leaves = leaves.saturating_add(1);
                    if leaves >= cap {
                        return cap;
                    }
                }
            }
        }
        leaves.max(1)
    }

    fn check_subtype_speculative(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<bool, Syntax> {
        let mark = self.begin_trail();
        let res = self.with_silent_mismatch(|u| u.check_subtype(actual, expected, span));
        self.rollback_trail(mark);
        match res {
            Ok(()) => Ok(true),
            Err(err) if err.reason().contains("exceeded") => Err(err),
            Err(_) => Ok(false),
        }
    }

    fn join_or_pattern_binder_ty(&mut self, t1: &Ty, t2: &Ty, span: &Span) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while joining or-pattern binder types";
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, 1, LIMIT_MSG, span)?;
        if let (Some(id1), Some(id2)) = (
            self.follow_ty_var_link_chain(t1),
            self.follow_ty_var_link_chain(t2),
        ) {
            if id1 == id2 {
                return Ok(Ty::Var(id1));
            }
        }
        let p1_ref = self.prune_ty_ref(t1);
        let p2_ref = self.prune_ty_ref(t2);
        if core::ptr::eq(p1_ref, p2_ref) {
            if matches!(t1, Ty::Var(_)) {
                return Ok(t1.clone());
            }
            if matches!(t2, Ty::Var(_)) {
                return Ok(t2.clone());
            }
            if !super::is_compound_unboxed_ty(p1_ref) {
                return Ok(p1_ref.clone());
            }
        }
        let rem1 = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let c1 = self.ty_dag_cost_capped(t1, rem1.saturating_add(1));
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, c1, LIMIT_MSG, span)?;
        let rem2 = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let c2 = self.ty_dag_cost_capped(t2, rem2.saturating_add(1));
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, c2, LIMIT_MSG, span)?;
        if self.prune_ty_ref(t1) == self.prune_ty_ref(t2) {
            return Ok(
                if matches!(t1, Ty::Var(_)) && super::is_compound_unboxed_ty(self.prune_ty_ref(t1))
                {
                    t1.clone()
                } else {
                    self.box_mono_ty(self.prune_ty(t1))
                },
            );
        }
        if c2 <= 16 && !matches!(self.prune_ty_ref(t2), Ty::Var(_) | Ty::Union(_)) {
            let union_len = match self.prune_ty_ref(t1) {
                Ty::Union(ms) => Some(ms.len()),
                _ => None,
            };
            if let Some(len) = union_len {
                let scan_cost = len.saturating_mul(c2);
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    scan_cost,
                    LIMIT_MSG,
                    span,
                )?;
                let already_member = match self.prune_ty_ref(t1) {
                    Ty::Union(ms) => {
                        let p2_ref = self.prune_ty_ref(t2);
                        ms.iter().any(|m| self.prune_ty_ref(m) == p2_ref)
                    }
                    _ => false,
                };
                if already_member {
                    return Ok(
                        if matches!(t1, Ty::Var(_))
                            && super::is_compound_unboxed_ty(self.prune_ty_ref(t1))
                        {
                            t1.clone()
                        } else {
                            self.box_mono_ty(self.prune_ty(t1))
                        },
                    );
                }
            }
        }
        let mark = self.begin_trail();
        match self.with_silent_mismatch(|u| u.join_effect_types(t1, t2, span)) {
            Ok(joined) => {
                self.commit_trail(mark);
                return Ok(self.box_mono_ty(joined));
            }
            Err(err) => {
                self.rollback_trail(mark);
                if err.reason().contains("exceeded") {
                    return Err(err);
                }
            }
        }
        let p1 = self.prune_ty(t1);
        let p2 = self.prune_ty(t2);
        let joined = Ty::union(vec![p1, p2]);
        let rem_j = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let joined_cost = match &joined {
            Ty::Union(ms) => 1usize.saturating_add(ms.len()),
            _ => 1,
        }
        .max(self.ty_dag_cost_capped(&joined, rem_j.saturating_add(1)));
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, joined_cost, LIMIT_MSG, span)?;
        Ok(self.box_mono_ty(joined))
    }

    pub(super) fn bind_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &Ty,
        out: &mut Vec<(UniqueSymbol, Ty)>,
        allow_open_label: bool,
    ) -> Result<(), Syntax> {
        let span = &pat.span;
        // In fallible pattern positions (`match` / `handle` arms), nested union
        // slots such as `(Int | (), Int)` or `Maybe (Bool | ())` narrow to the
        // member(s) compatible with the concrete subpattern.
        if allow_open_label
            && !matches!(
                &pat.item,
                Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Typed(_, _) | Pattern::Or(_)
            )
        {
            let members_cost = if let Ty::Union(members_ref) = self.prune_ty_ref(expected) {
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let mut cost = 1usize;
                for m in members_ref {
                    cost = cost.saturating_add(self.ty_dag_cost_capped(
                        m,
                        rem.saturating_add(1).saturating_sub(cost),
                    ));
                    if cost > rem {
                        break;
                    }
                }
                Some(cost)
            } else {
                None
            };
            if let Some(cost) = members_cost {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    "Type inference exceeded unification complexity limit while narrowing union pattern",
                    span,
                )?;
                if let Ty::Union(ms) = self.prune_ty_ref(expected) {
                    let members = ms.clone();
                    self.check_untagged_record_union_overlap_for_pat(&pat.item, &members, span)?;
                    if let Some(matched) =
                        self.filter_union_for_pattern(&members, &pat.item, span)?
                    {
                        if matched.is_empty() {
                            if self.limits.silent_mismatch_depth > 0 {
                                return Err(Syntax::error("Type mismatch", span));
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern does not match any member of union `{}`",
                                    self.resolve_ty(&Ty::Union(members))
                                ),
                                span,
                            ));
                        }
                        let narrowed =
                            self.synthesize_pattern_target_ty(&matched, &pat.item, span)?;
                        if !matches!(self.prune_ty_ref(&narrowed), Ty::Union(_)) {
                            return self.bind_pattern(pat, &narrowed, out, allow_open_label);
                        }
                    }
                }
            }
        }
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                let stored = self.box_mono_ty(expected.clone());
                out.push((*sym, stored));
                Ok(())
            }
            Pattern::Lit(lit) => {
                let exact_ty = match lit {
                    Lit::Unit => Some(Ty::Unit),
                    Lit::Integer(n) => Some(Ty::singleton_int(*n)),
                    Lit::Boolean(b) => Some(Ty::singleton_bool(*b)),
                    Lit::String(s) => Some(Ty::singleton_str(s.as_str())),
                    Lit::Keyword(k) => Some(Ty::singleton_keyword(k.as_str())),
                    _ => None,
                };
                if let Some(ex) = exact_ty {
                    if matches!(
                        self.prune_ty_ref(expected),
                        Ty::Singleton(_) | Ty::Intersection(_) | Ty::Neg(_) | Ty::Never
                    ) {
                        if self.check_subtype_speculative(&ex, expected, span)? {
                            return Ok(());
                        }
                        if self.limits.silent_mismatch_depth > 0 {
                            return Err(Syntax::error("Type mismatch", span));
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Pattern `{}` cannot match type `{}`",
                                ex,
                                self.resolve_ty(expected)
                            ),
                            span,
                        ));
                    }
                }
                let lit_ty = match lit {
                    Lit::Unit => Ty::Unit,
                    Lit::Integer(_) => Ty::Int,
                    Lit::Float(_) => Ty::Float,
                    Lit::Rat(_) => Ty::Rat,
                    Lit::Regex(_) => Ty::Regex,
                    Lit::Decimal(_) => {
                        let ty = self.fresh_ty_var(VarKind::Fractional);
                        if let Ty::Var(id) = ty {
                            self.trackers.decimal_lit_vars.push((span.key(), id));
                        }
                        ty
                    }
                    Lit::Boolean(_) => Ty::Bool,
                    Lit::String(_) => Ty::String,
                    Lit::Keyword(_) => Ty::Keyword,
                };
                self.unify(expected, &lit_ty, span)
            }
            Pattern::Label(tag, inner) => {
                if let Some((payload_ty, adt_ty, is_nullary)) =
                    self.instantiate_adt_ctor(tag, span)?
                {
                    if is_nullary && !matches!(inner.item, Pattern::Lit(Lit::Unit)) {
                        return Err(Syntax::error(
                            &format!(
                                "Nullary constructor `{0}` takes no payload and cannot match a following pattern (if `{0}` is a parameter before another argument in a lambda or function equation, parenthesize it as `({0})`)",
                                tag
                            ),
                            span,
                        ));
                    }
                    self.unify(expected, &adt_ty, span)?;
                    if is_nullary {
                        self.bind_pattern(inner, &Ty::Unit, out, allow_open_label)
                    } else {
                        self.bind_pattern(inner, &payload_ty, out, allow_open_label)
                    }
                } else {
                    Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in pattern: declare it with `type Name = | {} ...`",
                            tag, tag
                        ),
                        span,
                    ))
                }
            }
            Pattern::Tuple(elems) => {
                if matches!(self.prune_ty_ref(expected), Ty::Tuple(ts) if ts.len() == elems.len()) {
                    const TUP_LIMIT_MSG: &str =
                        "Type inference exceeded unification complexity limit while binding tuple pattern";
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1,
                        TUP_LIMIT_MSG,
                        span,
                    )?;
                    for (idx, sub) in elems.iter().enumerate() {
                        if matches!(sub.item, Pattern::Wildcard) {
                            continue;
                        }
                        let slot_cost = match self.prune_ty_ref(expected) {
                            Ty::Tuple(ts) => ts.get(idx).map(|t| {
                                let rem =
                                    super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                                self.ty_dag_cost_capped(t, rem.saturating_add(1))
                            }),
                            _ => None,
                        };
                        if let Some(cost) = slot_cost {
                            super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                cost,
                                TUP_LIMIT_MSG,
                                &sub.span,
                            )?;
                        }
                        let slot_ty = match self.prune_ty_ref(expected) {
                            Ty::Tuple(ts) => ts.get(idx).cloned(),
                            _ => None,
                        };
                        if let Some(ty) = slot_ty {
                            self.bind_pattern(sub, &ty, out, allow_open_label)?;
                        }
                    }
                    return Ok(());
                }
                let mut elem_tys = Vec::with_capacity(elems.len());
                for _ in elems {
                    elem_tys.push(self.fresh_ty_var(VarKind::Any));
                }
                self.unify(expected, &Ty::Tuple(elem_tys.clone()), span)?;
                for (sub, ty) in elems.iter().zip(elem_tys.iter()) {
                    self.bind_pattern(sub, ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let elem_ty = self.fresh_ty_var(VarKind::Any);
                let list_ty = Ty::List(Box::new(elem_ty.clone()));
                self.unify(expected, &list_ty, span)?;
                for sub in head {
                    self.bind_pattern(sub, &elem_ty, out, allow_open_label)?;
                }
                if let Some(rest_pat) = rest {
                    self.bind_pattern(rest_pat, &list_ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::Record { name, fields, open } => {
                self.traits.trait_plan.has_record_patterns = true;
                if let Some(rec_name) = name {
                    let (expected_fields, struct_ty, rec_ty, _checks, is_struct_variant) =
                        self.instantiate_record_or_struct_variant(rec_name, span)?;
                    if is_struct_variant {
                        self.traits
                            .trait_plan
                            .struct_variant_ctors
                            .insert(span.key());
                    }
                    let mut seen: HashSet<&str> = HashSet::new();
                    let mut pairs = Vec::with_capacity(fields.len());
                    for (fname, sub) in fields {
                        if !seen.insert(fname.as_str()) {
                            return Err(Syntax::error(
                                &format!(
                                    "Duplicate field `{}` in record pattern `{}`",
                                    fname, rec_name
                                ),
                                &sub.span,
                            ));
                        }
                        let Some(fty) = expected_fields.get(fname) else {
                            let declared: Vec<&str> =
                                expected_fields.keys().map(|s| s.as_str()).collect();
                            return Err(Syntax::error(
                                &format!(
                                    "Unknown field `{}` in record pattern `{}` (declared fields: {})",
                                    fname,
                                    rec_name,
                                    declared.join(", ")
                                ),
                                &sub.span,
                            ));
                        };
                        pairs.push((fname, sub, fty.clone()));
                    }
                    if !*open {
                        let missing: Vec<&str> = expected_fields
                            .keys()
                            .filter(|k| !seen.contains(k.as_str()))
                            .map(|s| s.as_str())
                            .collect();
                        if !missing.is_empty() {
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern `{}` is missing field(s) `{}`",
                                    rec_name,
                                    missing.join("`, `")
                                ),
                                span,
                            )
                            .with_hint(format!(
                                "list all fields or write `{} {{ ..., .. }}` to ignore remaining fields",
                                rec_name
                            )));
                        }
                    }
                    if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&rec_ty)
                    {
                        self.check_subtype(expected, &rec_ty, span)?;
                    } else {
                        self.unify(expected, &rec_ty, span)?;
                    }
                    if !pairs.is_empty() {
                        let boxed_struct_ty = self.box_mono_ty(struct_ty);
                        for (fname, sub, ty) in pairs {
                            self.trackers.field_access_sites.push((
                                sub.span.key(),
                                boxed_struct_ty.clone(),
                                fname.clone(),
                            ));
                            self.bind_pattern(sub, &ty, out, allow_open_label)?;
                        }
                    }
                    return Ok(());
                }
                let mut seen: HashSet<&str> = HashSet::new();
                for (fname, sub) in fields {
                    if !seen.insert(fname.as_str()) {
                        return Err(Syntax::error(
                            &format!("Duplicate field `{}` in record pattern", fname),
                            &sub.span,
                        ));
                    }
                }
                let mut field_tys = BTreeMap::new();
                let mut pairs = Vec::with_capacity(fields.len());
                if !fields.is_empty() {
                    let boxed_expected = self.box_mono_ty(expected.clone());
                    for (name, sub) in fields {
                        let fty = self.fresh_ty_var(VarKind::Any);
                        field_tys.insert(name.clone(), fty.clone());
                        self.trackers.field_access_sites.push((
                            sub.span.key(),
                            boxed_expected.clone(),
                            name.clone(),
                        ));
                        pairs.push((sub, fty));
                    }
                }
                let rec_ty =
                    self.fresh_record_var_checked(RecordConstraint::from_fields(field_tys), span)?;
                self.unify(expected, &rec_ty, span)?;
                for (sub, ty) in pairs {
                    self.bind_pattern(sub, &ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.limits.silent_mismatch_depth > 0 {
                    if super::solve::concrete_heads_provably_disjoint(
                        self.prune_ty_ref(expected),
                        self.prune_ty_ref(&ann_ty),
                    ) {
                        return Err(Syntax::error("Type mismatch", &ty_expr.span));
                    }
                    let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cap = rem.saturating_add(1);
                    let exp_cost = self.ty_tree_cost_capped(expected, cap);
                    let ann_cost = self.ty_tree_cost_capped(&ann_ty, cap.saturating_sub(exp_cost));
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        exp_cost.saturating_add(ann_cost),
                        "Type inference exceeded unification complexity limit while checking typed pattern",
                        &ty_expr.span,
                    )?;
                }
                if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&ann_ty) {
                    self.check_subtype(expected, &ann_ty, &ty_expr.span)?;
                } else {
                    self.unify(expected, &ann_ty, &ty_expr.span)?;
                }
                self.bind_pattern(inner, &ann_ty, out, allow_open_label)
            }
            Pattern::As(alias, inner) => {
                let stored = self.box_mono_ty(expected.clone());
                out.push((alias.item, stored.clone()));
                self.bind_pattern(inner, &stored, out, allow_open_label)
            }
            Pattern::Or(alts) => {
                self.bind_or_pattern(alts, expected, out, allow_open_label, span)
            }
        }
    }

    #[inline(never)]
    fn bind_or_pattern(
        &mut self,
        alts: &[Spanned<Pattern<UniqueSymbol>>],
        expected: &Ty,
        out: &mut Vec<(UniqueSymbol, Ty)>,
        allow_open_label: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        if alts.is_empty() {
            return Ok(());
        }
        let in_inter = self.trackers.intersection_arm_ctx.is_some();
        let has_non_wildcard = alts.iter().any(|a| !matches!(a.item, Pattern::Wildcard));
        let shared_expected: Ty;
        let expected_ref: &Ty = if has_non_wildcard && super::is_compound_unboxed_ty(expected) {
            shared_expected = self.box_mono_ty(expected.clone());
            &shared_expected
        } else {
            expected
        };
        let has_typed_alt = alts.iter().any(|a| matches!(a.item, Pattern::Typed(_, _)));
        let union_members = if has_typed_alt {
            let union_cost = match self.prune_ty_ref(expected_ref) {
                Ty::Union(ms) => {
                    let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let mut cost = 1usize;
                    for m in ms {
                        cost = cost.saturating_add(self.ty_dag_cost_capped(
                            m,
                            rem.saturating_add(1).saturating_sub(cost),
                        ));
                        if cost > rem {
                            break;
                        }
                    }
                    Some(cost)
                }
                _ => None,
            };
            if let Some(cost) = union_cost {
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    "Type inference exceeded unification complexity limit while checking or-pattern",
                    span,
                )?;
                if let Ty::Union(ms) = self.prune_ty_ref(expected_ref) {
                    Some(ms.clone())
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let all_root_whole_binders = alts.iter().all(|a| is_root_whole_binder(&a.item));
        let mut matched_alt_bounds: Vec<Vec<(UniqueSymbol, Ty)>> =
            Vec::with_capacity(alts.len());
        let mut matched_typed_domains: Vec<Ty> = Vec::new();
        let mut has_runtime_irrefutable_typed = false;
        let mut has_untyped_whole_binder = false;
        let mut first_err: Option<Syntax> = None;

        for alt in alts {
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking or-pattern",
                &alt.span,
            )?;
            let mut alt_bound = Vec::new();
            if let (Some(members), Pattern::Typed(inner, ty_expr)) =
                (union_members.as_ref(), &alt.item)
            {
                let resolved_ann = self.resolve_type_expr(ty_expr)?;
                let ann_ty = self.box_mono_ty(resolved_ann);
                if all_root_whole_binders {
                    // Bare root whole-scrutinee typed union splitting: every
                    // alternative binds at the exact same root position, so
                    // runtime erasure of `::` cannot bind a subpattern from the
                    // wrong union member provided `expected <: covered`.
                    let rem_ann = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let ann_len =
                        self.union_leaf_arity_capped(&ann_ty, rem_ann.saturating_add(1));
                    let mut has_match = false;
                    for m in members {
                        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cap = rem.saturating_add(1);
                        let m_len = self.union_leaf_arity_capped(m, cap);
                        let m_cost = self.ty_tree_cost_capped(m, cap);
                        let lhs_charge = m_cost.saturating_mul(ann_len);
                        let ann_cost = self.ty_tree_cost_capped(
                            &ann_ty,
                            cap.saturating_sub(lhs_charge),
                        );
                        let step_cost = 1usize
                            .saturating_add(lhs_charge)
                            .saturating_add(m_len.saturating_mul(ann_cost));
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            step_cost,
                            "Type inference exceeded unification complexity limit while checking typed or-pattern",
                            &ty_expr.span,
                        )?;
                        if self.check_subtype_speculative(m, &ann_ty, &ty_expr.span)? {
                            has_match = true;
                            break;
                        }
                    }
                    if !has_match {
                        if in_inter {
                            self.validate_pattern_intrinsic_wellformedness(inner)?;
                            if first_err.is_none() && matched_alt_bounds.is_empty() {
                                first_err = Some(Syntax::error(
                                    &format!(
                                        "Pattern type annotation `{}` does not match any member of union `{}`",
                                        self.resolve_ty(&ann_ty),
                                        self.resolve_ty(expected_ref)
                                    ),
                                    &ty_expr.span,
                                ));
                            }
                            continue;
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Pattern type annotation `{}` does not match any member of union `{}`",
                                self.resolve_ty(&ann_ty),
                                self.resolve_ty(expected_ref)
                            ),
                            &ty_expr.span,
                        ));
                    }
                    if in_inter {
                        let mark = self.begin_trail();
                        let drop_mismatch_diag =
                            first_err.is_some() || !matched_alt_bounds.is_empty();
                        let bind_res = if drop_mismatch_diag {
                            self.with_silent_mismatch(|u| {
                                u.bind_pattern(inner, &ann_ty, &mut alt_bound, allow_open_label)
                            })
                        } else {
                            self.bind_pattern(inner, &ann_ty, &mut alt_bound, allow_open_label)
                        };
                        match bind_res {
                            Ok(()) => {
                                self.commit_trail(mark);
                                has_runtime_irrefutable_typed = true;
                                matched_typed_domains.push(ann_ty);
                                matched_alt_bounds.push(alt_bound);
                            }
                            Err(err) => {
                                self.rollback_trail(mark);
                                if err.reason().contains("exceeded")
                                    || is_intrinsic_pattern_wellformedness_err(&err)
                                {
                                    return Err(err);
                                }
                                self.validate_pattern_intrinsic_wellformedness(inner)?;
                                if first_err.is_none() {
                                    first_err = Some(err);
                                }
                            }
                        }
                    } else {
                        self.bind_pattern(inner, &ann_ty, &mut alt_bound, allow_open_label)?;
                        has_runtime_irrefutable_typed = true;
                        matched_typed_domains.push(ann_ty);
                        matched_alt_bounds.push(alt_bound);
                    }
                    continue;
                }

                // Structural or mixed `Pattern::Typed(inner, ann_ty)` over a
                // union: inline `::` annotations are erased at runtime, so we
                // narrow `expected` strictly via runtime-discriminated
                // structure and require `runtime_narrowed <: ann_ty`.
                let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let mut members_cost = 1usize;
                for m in members {
                    members_cost = members_cost.saturating_add(self.ty_tree_cost_capped(
                        m,
                        rem.saturating_add(1).saturating_sub(members_cost),
                    ));
                    if members_cost > rem {
                        break;
                    }
                }
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    members_cost,
                    "Type inference exceeded unification complexity limit while checking typed or-pattern",
                    &inner.span,
                )?;
                self.check_untagged_record_union_overlap_for_pat(
                    &inner.item,
                    members,
                    &inner.span,
                )?;
                let runtime_narrowed =
                    match self.filter_union_for_pattern(members, &inner.item, &inner.span)? {
                        Some(matched) if matched.is_empty() => {
                            if in_inter {
                                self.validate_pattern_intrinsic_wellformedness(inner)?;
                                if first_err.is_none() && matched_alt_bounds.is_empty() {
                                    first_err = Some(Syntax::error(
                                        &format!(
                                            "Pattern does not match any member of union `{}`",
                                            self.resolve_ty(expected_ref)
                                        ),
                                        &inner.span,
                                    ));
                                }
                                continue;
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern does not match any member of union `{}`",
                                    self.resolve_ty(expected_ref)
                                ),
                                &inner.span,
                            ));
                        }
                        Some(matched) => Ty::union(matched),
                        None => expected_ref.clone(),
                    };
                let rem_sub = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let cap_sub = rem_sub.saturating_add(1);
                let narrowed_len = self.union_leaf_arity_capped(&runtime_narrowed, cap_sub);
                let ann_len = self.union_leaf_arity_capped(&ann_ty, cap_sub);
                let narrowed_cost = self.ty_tree_cost_capped(&runtime_narrowed, cap_sub);
                let lhs_sub_charge = narrowed_cost.saturating_mul(ann_len);
                let ann_cost = self.ty_tree_cost_capped(
                    &ann_ty,
                    cap_sub.saturating_sub(lhs_sub_charge),
                );
                let sub_charge = lhs_sub_charge
                    .saturating_add(narrowed_len.saturating_mul(ann_cost));
                super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    sub_charge,
                    "Type inference exceeded unification complexity limit while checking typed or-pattern",
                    &ty_expr.span,
                )?;
                let sub_mark = self.begin_trail();
                let sub_res = self.with_silent_mismatch(|u| {
                    u.check_subtype(&runtime_narrowed, &ann_ty, &ty_expr.span)
                });
                match sub_res {
                    Ok(()) => {
                        self.commit_trail(sub_mark);
                    }
                    Err(err) => {
                        self.rollback_trail(sub_mark);
                        if err.reason().contains("exceeded") {
                            return Err(err);
                        }
                        return Err(Syntax::error(
                            &format!(
                                "Pattern type annotation `{}` cannot narrow union `{}`: runtime pattern can match `{}` (inline `::` annotations are erased at runtime and cannot discriminate overlapping union members)",
                                self.resolve_ty(&ann_ty),
                                self.resolve_ty(expected_ref),
                                self.resolve_ty(&runtime_narrowed)
                            ),
                            &ty_expr.span,
                        ));
                    }
                }
                if in_inter {
                    let mark = self.begin_trail();
                    match self.bind_pattern(inner, &ann_ty, &mut alt_bound, allow_open_label) {
                        Ok(()) => {
                            self.commit_trail(mark);
                            matched_alt_bounds.push(alt_bound);
                        }
                        Err(err) => {
                            self.rollback_trail(mark);
                            return Err(err);
                        }
                    }
                } else {
                    self.bind_pattern(inner, &ann_ty, &mut alt_bound, allow_open_label)?;
                    matched_alt_bounds.push(alt_bound);
                }
                continue;
            }

            if in_inter {
                let drop_mismatch_diag = first_err.is_some() || !matched_alt_bounds.is_empty();
                let prechecked_can_match = if drop_mismatch_diag && !all_root_whole_binders {
                    let (hit, ticks) =
                        self.pat_can_match_ty_conservative_metered(&alt.item, expected_ref);
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(ticks),
                        "Type inference exceeded unification complexity limit while checking or-pattern",
                        &alt.span,
                    )?;
                    if !hit {
                        self.validate_pattern_intrinsic_wellformedness(alt)?;
                        continue;
                    }
                    Some(true)
                } else {
                    None
                };
                let mark = self.begin_trail();
                let bind_res = if drop_mismatch_diag && all_root_whole_binders {
                    self.with_silent_mismatch(|u| {
                        u.bind_pattern(alt, expected_ref, &mut alt_bound, allow_open_label)
                    })
                } else {
                    self.bind_pattern(alt, expected_ref, &mut alt_bound, allow_open_label)
                };
                match bind_res {
                    Ok(()) => {
                        self.commit_trail(mark);
                        if all_root_whole_binders {
                            has_untyped_whole_binder = true;
                        }
                        matched_alt_bounds.push(alt_bound);
                    }
                    Err(err) => {
                        self.rollback_trail(mark);
                        if err.reason().contains("exceeded")
                            || is_intrinsic_pattern_wellformedness_err(&err)
                        {
                            return Err(err);
                        }
                        self.validate_pattern_intrinsic_wellformedness(alt)?;
                        if !all_root_whole_binders
                            && prechecked_can_match.unwrap_or_else(|| {
                                self.pat_can_match_ty_conservative(&alt.item, expected_ref)
                            })
                        {
                            if pattern_contains_typed(&alt.item) {
                                return Err(Syntax::error(
                                    &format!(
                                        "Pattern type annotation cannot narrow `{}` at runtime: {} (inline `::` annotations are erased at runtime and cannot discriminate overlapping union or intersection cases)",
                                        self.resolve_ty(expected_ref),
                                        err.reason()
                                    ),
                                    &alt.span,
                                ));
                            }
                            return Err(err);
                        }
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                    }
                }
            } else {
                self.bind_pattern(alt, expected_ref, &mut alt_bound, allow_open_label)?;
                if all_root_whole_binders {
                    has_untyped_whole_binder = true;
                }
                matched_alt_bounds.push(alt_bound);
            }
        }

        if matched_alt_bounds.is_empty() {
            return Err(first_err.unwrap_or_else(|| {
                Syntax::error(
                    &format!(
                        "Or-pattern does not match scrutinee type `{}`",
                        self.resolve_ty(expected_ref)
                    ),
                    span,
                )
            }));
        }

        if has_runtime_irrefutable_typed && !has_untyped_whole_binder {
            let mut dedup_domains = Vec::with_capacity(matched_typed_domains.len());
            for d in matched_typed_domains {
                if matches!(d, Ty::Var(_)) {
                    let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let c = self.ty_tree_cost_capped(&d, 65usize.min(rem.saturating_add(1)));
                    if c <= 64 {
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            c,
                            "Type inference exceeded unification complexity limit while checking typed or-pattern coverage",
                            span,
                        )?;
                        dedup_domains.push(self.prune_ty(&d));
                        continue;
                    }
                }
                dedup_domains.push(d);
            }
            let covered = Ty::union(dedup_domains);
            let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let cap = rem.saturating_add(1);
            let covered_len = self.union_leaf_arity_capped(&covered, cap);
            let expected_len = self.union_leaf_arity_capped(expected_ref, cap);
            let expected_cost = self.ty_tree_cost_capped(expected_ref, cap);
            let lhs_cov = expected_cost.saturating_mul(covered_len);
            let cov_rem = cap.saturating_sub(lhs_cov);
            let covered_cost = match &covered {
                Ty::Union(ms) => {
                    let mut total = 0usize;
                    for cm in ms {
                        let c = self.ty_tree_cost_capped(cm, cov_rem.saturating_sub(total));
                        total = total.saturating_add(c);
                        if total >= cov_rem {
                            total = cov_rem;
                            break;
                        }
                    }
                    total
                }
                other => self.ty_tree_cost_capped(other, cov_rem),
            };
            let cov_charge = lhs_cov.saturating_add(expected_len.saturating_mul(covered_cost));
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                cov_charge,
                "Type inference exceeded unification complexity limit while checking typed or-pattern coverage",
                span,
            )?;
            let cov_mark = self.begin_trail();
            let cov_res =
                self.with_silent_mismatch(|u| u.check_subtype(expected_ref, &covered, span));
            match cov_res {
                Ok(()) => {
                    self.commit_trail(cov_mark);
                }
                Err(err) => {
                    self.rollback_trail(cov_mark);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Typed pattern alternatives `{}` do not cover union `{}` (inline `::` annotations are erased at runtime; use `if is-*` guards to narrow a subset of union members)",
                            self.resolve_ty(&covered),
                            self.resolve_ty(expected_ref)
                        ),
                        span,
                    ));
                }
            }
        }

        let mut alt_iter = matched_alt_bounds.into_iter();
        let Some(mut merged) = alt_iter.next() else {
            return Ok(());
        };
        if alt_iter.len() == 0 {
            out.extend(merged);
            return Ok(());
        }
        let mut sym_to_slot: HashMap<UniqueSymbol, usize> = HashMap::new();
        for (idx, (sym, _)) in merged.iter().enumerate() {
            sym_to_slot.insert(*sym, idx);
        }
        for other_bounds in alt_iter {
            for (sym, other_ty) in other_bounds {
                if let Some(&slot) = sym_to_slot.get(&sym) {
                    let joined =
                        self.join_or_pattern_binder_ty(&merged[slot].1, &other_ty, span)?;
                    merged[slot].1 = joined;
                }
            }
        }
        out.extend(merged);
        Ok(())
    }

    /// Validates intrinsic pattern well-formedness (type/effect/trait resolution,
    /// constructor existence and nullary arity, nominal record and struct-variant
    /// duplicate/unknown/missing fields) under a rolled-back trail so an outer
    /// type mismatch never masks an intrinsic error inside a skipped `in_inter`
    /// or-pattern alternative.
    fn validate_pattern_intrinsic_wellformedness(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
    ) -> Result<(), Syntax> {
        let mark = self.begin_trail();
        let res = self.validate_pattern_intrinsic_wellformedness_inner(pat);
        self.rollback_trail(mark);
        match res {
            Ok(()) => Ok(()),
            Err(err)
                if err.reason().contains("exceeded")
                    || is_intrinsic_pattern_wellformedness_err(&err) =>
            {
                Err(err)
            }
            Err(_) => Ok(()),
        }
    }

    fn validate_pattern_intrinsic_wellformedness_inner(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
    ) -> Result<(), Syntax> {
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while validating pattern",
            &pat.span,
        )?;
        match &pat.item {
            Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => Ok(()),
            Pattern::As(_, inner) => self.validate_pattern_intrinsic_wellformedness_inner(inner),
            Pattern::Typed(inner, ty_expr) => {
                let _ = self.resolve_type_expr(ty_expr)?;
                self.validate_pattern_intrinsic_wellformedness_inner(inner)
            }
            Pattern::Label(tag, inner) => {
                let Some((_, _, is_nullary)) = self.instantiate_adt_ctor(tag, &pat.span)? else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in pattern: declare it with `type Name = | {} ...`",
                            tag, tag
                        ),
                        &pat.span,
                    ));
                };
                if is_nullary && !matches!(inner.item, Pattern::Lit(Lit::Unit)) {
                    return Err(Syntax::error(
                        &format!(
                            "Nullary constructor `{0}` takes no payload and cannot match a following pattern (if `{0}` is a parameter before another argument in a lambda or function equation, parenthesize it as `({0})`)",
                            tag
                        ),
                        &pat.span,
                    ));
                }
                self.validate_pattern_intrinsic_wellformedness_inner(inner)
            }
            Pattern::Tuple(elems) | Pattern::Or(elems) => {
                for elem in elems {
                    self.validate_pattern_intrinsic_wellformedness_inner(elem)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                for elem in head {
                    self.validate_pattern_intrinsic_wellformedness_inner(elem)?;
                }
                if let Some(rest_pat) = rest {
                    self.validate_pattern_intrinsic_wellformedness_inner(rest_pat)?;
                }
                Ok(())
            }
            Pattern::Record { name, fields, open } => {
                let mut seen: HashSet<&str> = HashSet::new();
                if let Some(rec_name) = name {
                    let (expected_fields, _, _, _, _) =
                        self.instantiate_record_or_struct_variant(rec_name, &pat.span)?;
                    for (fname, sub) in fields {
                        if !seen.insert(fname.as_str()) {
                            return Err(Syntax::error(
                                &format!(
                                    "Duplicate field `{}` in record pattern `{}`",
                                    fname, rec_name
                                ),
                                &sub.span,
                            ));
                        }
                        if !expected_fields.contains_key(fname) {
                            let declared: Vec<&str> =
                                expected_fields.keys().map(|s| s.as_str()).collect();
                            return Err(Syntax::error(
                                &format!(
                                    "Unknown field `{}` in record pattern `{}` (declared fields: {})",
                                    fname,
                                    rec_name,
                                    declared.join(", ")
                                ),
                                &sub.span,
                            ));
                        }
                    }
                    if !*open {
                        let missing: Vec<&str> = expected_fields
                            .keys()
                            .filter(|k| !seen.contains(k.as_str()))
                            .map(|s| s.as_str())
                            .collect();
                        if !missing.is_empty() {
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern `{}` is missing field(s) `{}`",
                                    rec_name,
                                    missing.join("`, `")
                                ),
                                &pat.span,
                            )
                            .with_hint(format!(
                                "list all fields or write `{} {{ ..., .. }}` to ignore remaining fields",
                                rec_name
                            )));
                        }
                    }
                } else {
                    for (fname, sub) in fields {
                        if !seen.insert(fname.as_str()) {
                            return Err(Syntax::error(
                                &format!("Duplicate field `{}` in record pattern", fname),
                                &sub.span,
                            ));
                        }
                    }
                }
                for (_, sub) in fields {
                    self.validate_pattern_intrinsic_wellformedness_inner(sub)?;
                }
                Ok(())
            }
        }
    }

    /// Extracts an expected type from a compound destructuring pattern if it
    /// carries an explicit Hybrid B union or closed-effect annotation.
    pub(super) fn pattern_union_hint(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
    ) -> Result<Option<Ty>, Syntax> {
        match &pat.item {
            Pattern::Typed(_, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.ty_needs_bidirectional(&ann_ty) {
                    Ok(Some(ann_ty))
                } else {
                    Ok(None)
                }
            }
            Pattern::As(_, inner) => self.pattern_union_hint(inner),
            Pattern::Tuple(elems) => {
                let mut any_union = false;
                let mut hints = Vec::with_capacity(elems.len());
                for elem in elems {
                    let h = self.pattern_union_hint(elem)?;
                    if h.is_some() {
                        any_union = true;
                    }
                    hints.push(h);
                }
                if !any_union {
                    return Ok(None);
                }
                let tys = hints
                    .into_iter()
                    .map(|h| h.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any)))
                    .collect();
                Ok(Some(Ty::Tuple(tys)))
            }
            Pattern::Record { fields, .. } => {
                let mut any_union = false;
                let mut field_hints = Vec::with_capacity(fields.len());
                for (name, sub) in fields {
                    let h = self.pattern_union_hint(sub)?;
                    if h.is_some() {
                        any_union = true;
                    }
                    field_hints.push((name.clone(), h));
                }
                if !any_union {
                    return Ok(None);
                }
                let mut field_tys = BTreeMap::new();
                for (name, h) in field_hints {
                    let ty = h.unwrap_or_else(|| self.fresh_ty_var(VarKind::Any));
                    field_tys.insert(name, ty);
                }
                let tail = Some(self.fresh_field_row_var());
                Ok(Some(Ty::Record(FieldRow::from_fields(field_tys, tail))))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn push_param_contract_checks(
        &mut self,
        sym: UniqueSymbol,
        checks: &[(String, super::DictAccess)],
    ) {
        let entry = self.traits.trait_plan.contract_param_checks.entry(sym).or_default();
        for c in checks {
            if !entry.iter().any(|(n, _)| n == &c.0) {
                entry.push(c.clone());
            }
        }
    }

    /// Adds the built-in `Condition` effect required by a `where` boundary
    /// contract, attaching an actionable hint when the enclosing function is
    /// annotated pure (`can ()`).
    pub(super) fn add_contract_condition_effect(
        &mut self,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.add_effect_tag(eff, EffectTag::condition(), span)
            .map_err(|err| {
                err.with_hint(
                    "`where` boundary contracts raise `:std/contract-failed` (`Condition`); add `can Condition` or handle `:std/contract-failed`",
                )
            })
    }

    /// Walks a pattern and registers any inline `Pattern::Typed(_, Contract)`
    /// boundary checks onto the bound parameter symbols (and adds `Condition`
    /// to `eff`).
    pub(super) fn attach_pattern_typed_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        match &pat.item {
            Pattern::Typed(inner, ty_expr) => {
                let checks = self.contract_chain_for_type_expr(&ty_expr.item, false);
                if !checks.is_empty() {
                    if let Some(sym) = single_pattern_sym(&inner.item) {
                        self.add_contract_condition_effect(eff, &ty_expr.span)?;
                        self.push_param_contract_checks(sym, &checks);
                        if self.scopes.mutable_symbols.contains(&sym) {
                            let mut entry = self
                                .scopes
                                .mut_sym_contracts
                                .get(&sym)
                                .cloned()
                                .unwrap_or_default();
                            for c in &checks {
                                if !entry.iter().any(|(n, _)| n == &c.0) {
                                    entry.push(c.clone());
                                }
                            }
                            self.scopes.mut_sym_contracts.insert(sym, entry);
                        }
                    }
                }
                self.attach_pattern_typed_contracts(inner, eff)
            }
            Pattern::Label(_, inner) | Pattern::As(_, inner) => {
                self.attach_pattern_typed_contracts(inner, eff)
            }
            Pattern::Tuple(elems) => {
                for e in elems {
                    self.attach_pattern_typed_contracts(e, eff)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                for e in head {
                    self.attach_pattern_typed_contracts(e, eff)?;
                }
                if let Some(r) = rest {
                    self.attach_pattern_typed_contracts(r, eff)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for (_, p) in fields {
                    self.attach_pattern_typed_contracts(p, eff)?;
                }
                Ok(())
            }
            Pattern::Or(alts) => {
                for alt in alts {
                    self.attach_pattern_typed_contracts(alt, eff)?;
                }
                Ok(())
            }
            Pattern::Symbol(_) | Pattern::Wildcard | Pattern::Lit(_) => Ok(()),
        }
    }

    /// Attaches boundary contract checks from an explicit function type
    /// annotation (`f: (Port -> Zip -> String) = p -> z -> ...`,
    /// `make-port: (Int -> Port) = n -> n`) onto the lambda's parameter symbols
    /// and return expression.
    #[allow(clippy::only_used_in_recursion)]
    pub(super) fn attach_fn_type_contracts(
        &mut self,
        expr: &Spanned<SST>,
        te: &TypeExpr,
        fn_ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        let te = match te {
            TypeExpr::Constrained { ty, .. } => &ty.item,
            other => other,
        };
        let (
            SST::ScopedLambda(sl),
            TypeExpr::Function { arg, ret, .. },
            Ty::Function {
                ret: fn_ret,
                effect: fn_eff,
                ..
            },
        ) = (&expr.item, te, self.prune_ty(fn_ty))
        else {
            return Ok(());
        };

        self.attach_pattern_type_expr_contracts(&sl.arg, &arg.item, &fn_eff, &arg.span)?;

        let ret_checks = self.contract_chain_for_type_expr(&ret.item, true);
        if !ret_checks.is_empty() {
            self.add_contract_condition_effect(&fn_eff, &ret.span)?;
            self.traits.trait_plan
                .contract_return_sites
                .insert(expr.span.key(), ret_checks);
        } else if matches!(&sl.body.item, SST::ScopedLambda(_)) {
            self.attach_fn_type_contracts(&sl.body, &ret.item, &fn_ret, span)?;
        }
        Ok(())
    }

    fn attach_pattern_type_expr_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        te: &TypeExpr,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let te = match te {
            TypeExpr::Constrained { ty, .. } => &ty.item,
            other => other,
        };
        let checks = self.contract_chain_for_type_expr(te, false);
        if !checks.is_empty() {
            if let Some(sym) = single_pattern_sym(&pat.item) {
                self.add_contract_condition_effect(eff, span)?;
                self.push_param_contract_checks(sym, &checks);
                return Ok(());
            }
        }
        match (&pat.item, te) {
            (Pattern::Typed(inner, _), _) | (Pattern::As(_, inner), _) => {
                self.attach_pattern_type_expr_contracts(inner, te, eff, span)
            }
            (Pattern::Tuple(ps), TypeExpr::Tuple(tes)) if ps.len() == tes.len() => {
                for (p, t) in ps.iter().zip(tes.iter()) {
                    self.attach_pattern_type_expr_contracts(p, &t.item, eff, &t.span)?;
                }
                Ok(())
            }
            (Pattern::Record { fields: pfs, .. }, TypeExpr::Record { fields: tfs, .. }) => {
                for (name, p) in pfs {
                    if let Some((_, t)) = tfs.iter().find(|(k, _)| k == name) {
                        self.attach_pattern_type_expr_contracts(p, &t.item, eff, &t.span)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

pub(super) fn single_pattern_sym(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) => single_pattern_sym(&inner.item),
        _ => None,
    }
}

pub(super) fn unwrap_as_typed(mut pat: &Pattern<UniqueSymbol>) -> &Pattern<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => pat = &inner.item,
            _ => return pat,
        }
    }
}

pub(super) fn is_unconditional_wildcard(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => true,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => is_unconditional_wildcard(&inner.item),
        Pattern::Or(alts) => alts.iter().any(|a| is_unconditional_wildcard(&a.item)),
        _ => false,
    }
}

fn is_intrinsic_pattern_wellformedness_err(err: &Syntax) -> bool {
    let r = err.reason();
    r.starts_with("Unknown field ")
        || r.starts_with("Duplicate field ")
        || (r.starts_with("Pattern ") && r.contains("is missing field(s) "))
        || r.starts_with("Unknown constructor ")
        || r.starts_with("Nullary constructor ")
        || r.starts_with("Unknown record type")
        || (r.starts_with("Variant constructor ") && r.contains("does not have named record fields"))
        || r.starts_with("Cannot construct or pattern-match opaque type ")
        || r.starts_with("Cannot construct, update, or destructure sealed opaque record ")
        || r.starts_with("Unknown type ")
        || r.starts_with("Unknown built-in type ")
        || r.starts_with("Unknown effect or effect alias ")
        || r.starts_with("Unknown trait ")
        || (r.contains(" expects ") && r.contains(" type argument(s), found "))
        || (r.starts_with("Trait ")
            && r.contains(" takes ")
            && r.contains(" type parameter(s), found "))
        || r.starts_with("Cyclic type alias ")
        || r.starts_with("Cyclic contract type ")
}

fn is_root_whole_binder(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => true,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => is_root_whole_binder(&inner.item),
        _ => false,
    }
}

fn pattern_contains_typed(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Typed(_, _) => true,
        Pattern::Label(_, inner) | Pattern::As(_, inner) => pattern_contains_typed(&inner.item),
        Pattern::Tuple(elems) | Pattern::Or(elems) => {
            elems.iter().any(|e| pattern_contains_typed(&e.item))
        }
        Pattern::List { head, rest } => {
            head.iter().any(|e| pattern_contains_typed(&e.item))
                || rest
                    .as_deref()
                    .is_some_and(|r| pattern_contains_typed(&r.item))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_contains_typed(&p.item))
        }
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(_) => false,
    }
}
