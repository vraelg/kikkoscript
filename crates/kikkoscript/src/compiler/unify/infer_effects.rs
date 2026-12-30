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
            let arg_ty = Ty::Neg(Box::new(Ty::Never));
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
        //   body_eff <: <discharged... | outer_eff>
        let mut expected_body_eff = outer_eff.clone();
        for tag in discharged.into_iter().rev() {
            expected_body_eff = EffectRow::Extend {
                tag,
                tail: Box::new(expected_body_eff),
            };
        }
        self.check_effect_subtype(&body_eff, &expected_body_eff, span)?;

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
                            if !self.scopes.session_dep_capture_stack.is_empty() {
                                self.record_session_effect_tag_lookup(&tag);
                                self.record_session_ty_deps(&arg);
                                self.record_session_ty_deps(&ret);
                            }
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
                                tail: Box::new(outer_eff.clone()),
                            };
                            (Some(*ret), decline_eff, bound)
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
                    let cond_ty = Ty::Neg(Box::new(Ty::Never));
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
                        tail: Box::new(outer_eff.clone()),
                    };
                    (None, decline_eff, bound)
                }
                HandleArmMatch::Warn => {
                    let warn_ty = Ty::Neg(Box::new(Ty::Never));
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
                        tail: Box::new(outer_eff.clone()),
                    };
                    (Some(Ty::Unit), decline_eff, bound)
                }
            };

            let mut saved = Vec::with_capacity(bound.len() + 1);
            for (sym, ty) in bound {
                let boxed = self.box_mono_ty(ty);
                saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
            }

            let mut saved_cap_schemes: Option<(UniqueSymbol, Option<Arc<super::ModuleExports>>)> =
                None;
            let mut arm_non_handle_tys: Vec<Ty> = Vec::new();
            if let Some(ref rty) = resume_arg_ty {
                arm_non_handle_tys.push(rty.clone());
            }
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
                        effect: EffectRow::Empty,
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
                        effect: EffectRow::Empty,
                    },
                );
                let poly_restart_arg_id = match self.fresh_ty_var(VarKind::Any) {
                    Ty::Var(id) => id,
                    _ => unreachable!(),
                };
                self.effects.escape_sink_ty_vars.insert(poly_restart_arg_id, ());
                cap_schemes.insert(
                    "restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_restart_arg_id, VarKind::Any)],
                        row_vars: Vec::new(),
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        record_constraints: Vec::new(),
                        trait_bounds: Vec::new(),
                        escape_sink_ty_vars: vec![poly_restart_arg_id],
                        escape_sink_row_vars: Vec::new(),
                        dynamic_record_rows: Vec::new(),
                        ty: Ty::Function {
                            arg: Box::new(Ty::Keyword),
                            ret: Box::new(Ty::Function {
                                arg: Box::new(Ty::Var(poly_restart_arg_id)),
                                ret: Box::new(handle_ret.clone()),
                                effect: outer_eff.clone(),
                            }),
                            effect: EffectRow::Empty,
                        },
                    },
                );
                cap_fields.insert("restarts".to_string(), Ty::List(Box::new(Ty::Keyword)));
                if let Some(resume_arg_ty) = resume_arg_ty {
                    cap_fields.insert(
                        "resume".to_string(),
                        Ty::Function {
                            arg: Box::new(resume_arg_ty),
                            ret: Box::new(handle_ret.clone()),
                            effect: outer_eff.clone(),
                        },
                    );
                }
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
                            effect: EffectRow::Empty,
                        }),
                        effect: EffectRow::Empty,
                    },
                );
                let poly_try_arg_id = match self.fresh_ty_var(VarKind::Any) {
                    Ty::Var(id) => id,
                    _ => unreachable!(),
                };
                self.effects.escape_sink_ty_vars.insert(poly_try_arg_id, ());
                cap_schemes.insert(
                    "try-restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_try_arg_id, VarKind::Any)],
                        row_vars: Vec::new(),
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        record_constraints: Vec::new(),
                        trait_bounds: Vec::new(),
                        escape_sink_ty_vars: vec![poly_try_arg_id],
                        escape_sink_row_vars: Vec::new(),
                        dynamic_record_rows: Vec::new(),
                        ty: Ty::Function {
                            arg: Box::new(Ty::Keyword),
                            ret: Box::new(Ty::Function {
                                arg: Box::new(Ty::Var(poly_try_arg_id)),
                                ret: Box::new(Ty::Function {
                                    arg: Box::new(handle_ret.clone()),
                                    ret: Box::new(handle_ret.clone()),
                                    effect: outer_eff.clone(),
                                }),
                                effect: EffectRow::Empty,
                            }),
                            effect: EffectRow::Empty,
                        },
                    },
                );
                let cap_record = self.box_mono_ty(Ty::Record(FieldRow::from_fields(cap_fields, None)));
                saved.push((cap_sym, self.scopes.env.insert(cap_sym, Scheme::mono(cap_record))));
                saved_cap_schemes = Some((
                    cap_sym,
                    self.scopes.modules.insert(
                        cap_sym,
                        Arc::new(super::ModuleExports::from_schemes(cap_schemes)),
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
                if allow_open_label && self.is_top_ty(expected) {
                    return Ok(());
                }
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
                        let matches_ok = if allow_open_label {
                            self.check_subtype_speculative(&ex, expected, span)?
                        } else {
                            self.check_subtype_speculative(expected, &ex, span)?
                        };
                        if matches_ok {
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
                let lit_ty = self.infer_lit(lit, span);
                self.unify(expected, &lit_ty, span)
            }
            Pattern::Label(tag, inner) => {
                if self.is_top_ty(expected) {
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Constructor pattern `{}` cannot match untyped value of type `not Never`",
                            tag
                        ),
                        span,
                    )
                    .with_hint(
                        "ADT constructors are not runtime-isolated from arbitrary `raise`/`warn`/`on-restart` payloads; use keyword-tagged tuples `(:tag, payload)` or structural patterns with `is-*` guards",
                    ));
                }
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
                if allow_open_label && self.is_top_ty(expected) {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(elems.len()),
                        "Type inference exceeded unification complexity limit while binding tuple pattern",
                        span,
                    )?;
                    let top_ty = Ty::Neg(Box::new(Ty::Never));
                    for sub in elems {
                        self.bind_pattern(sub, &top_ty, out, allow_open_label)?;
                    }
                    return Ok(());
                }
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
                if allow_open_label && self.is_top_ty(expected) {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(head.len()),
                        "Type inference exceeded unification complexity limit while binding list pattern",
                        span,
                    )?;
                    let top_ty = Ty::Neg(Box::new(Ty::Never));
                    let list_top = Ty::List(Box::new(top_ty.clone()));
                    for sub in head {
                        self.bind_pattern(sub, &top_ty, out, allow_open_label)?;
                    }
                    if let Some(rest_pat) = rest {
                        self.bind_pattern(rest_pat, &list_top, out, allow_open_label)?;
                    }
                    return Ok(());
                }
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
                if self.is_top_ty(expected) {
                    if self.limits.silent_mismatch_depth > 0 {
                        return Err(Syntax::error("Type mismatch", span));
                    }
                    let msg = match name {
                        Some(rec_name) => format!(
                            "Nominal record pattern `{}` cannot match untyped value of type `not Never`",
                            rec_name
                        ),
                        None => "Record pattern cannot match untyped value of type `not Never`"
                            .to_string(),
                    };
                    return Err(Syntax::error(&msg, span).with_hint(
                        "bind the value and narrow with `if is-record x do ... record-to-map x ... end`",
                    ));
                }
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

    /// Clears `check.scalar_kind` to `None` unless `self.prune_ty_ref(target_ty)`
    /// is the exact matching unrefined ground scalar type (`Ty::Unit`, `Ty::Int`,
    /// `Ty::Float`, `Ty::Rat`, `Ty::Bool`, `Ty::String`, `Ty::Keyword`, `Ty::Bytes`).
    /// Prevents `:use-value` contract restarts from injecting a wider scalar into
    /// a narrower static type such as a singleton (`1`), union (`1 | 2`),
    /// negation (`not 0`), intersection, nominal type, or unresolved type variable.
    pub(in crate::compiler::unify) fn sanitize_contract_checks_for_ty(
        &self,
        checks: &mut [super::traits::ContractCheck],
        target_ty: &Ty,
    ) {
        let exact_scalar = match self.prune_ty_ref(target_ty) {
            Ty::Unit => Some(super::traits::ContractScalarKind::Unit),
            Ty::Int => Some(super::traits::ContractScalarKind::Int),
            Ty::Float => Some(super::traits::ContractScalarKind::Float),
            Ty::Rat => Some(super::traits::ContractScalarKind::Rat),
            Ty::Bool => Some(super::traits::ContractScalarKind::Bool),
            Ty::String => Some(super::traits::ContractScalarKind::String),
            Ty::Keyword => Some(super::traits::ContractScalarKind::Keyword),
            Ty::Bytes => Some(super::traits::ContractScalarKind::Bytes),
            _ => None,
        };
        for check in checks.iter_mut() {
            if check.scalar_kind != exact_scalar {
                check.scalar_kind = None;
            }
        }
        super::traits::normalize_chain_scalar_kinds(checks);
    }

    pub(super) fn push_param_contract_checks(
        &mut self,
        sym: UniqueSymbol,
        checks: &[super::traits::ContractCheck],
    ) {
        let entry = self
            .traits
            .trait_plan
            .contract_param_checks
            .entry(sym)
            .or_default();
        super::traits::merge_contract_check_chains(entry, checks, true);
    }

    pub(super) fn record_mut_sym_contracts(
        &mut self,
        sym: UniqueSymbol,
        checks: &[super::traits::ContractCheck],
    ) {
        if checks.is_empty() || !self.scopes.mutable_symbols.contains(&sym) {
            return;
        }
        let mut entry = self
            .scopes
            .mut_sym_contracts
            .get(&sym)
            .cloned()
            .unwrap_or_default();
        super::traits::merge_contract_check_chains(&mut entry, checks, true);
        self.scopes.mut_sym_contracts.insert(sym, entry);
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

    /// Walks a pattern and collects any inline `Pattern::Typed(_, Contract)`
    /// boundary checks per bound parameter/alias symbol (including outer and
    /// inner `Pattern::As` aliases) while adding `Condition` to `eff`.
    /// Sanitizes `scalar_kind` against every bound symbol's static type in the
    /// whole-value alias group and clears `scalar_kind` when descending inside
    /// a compound subpattern wrapped by an outer `Pattern::As`.
    pub(super) fn collect_pattern_typed_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        bound: &[(UniqueSymbol, Ty)],
        eff: &EffectRow,
    ) -> Result<Vec<(UniqueSymbol, Vec<super::traits::ContractCheck>)>, Syntax> {
        let mut enclosing_aliases = Vec::new();
        let mut out = Vec::new();
        self.collect_pattern_typed_contracts_inner(
            pat,
            bound,
            eff,
            &mut enclosing_aliases,
            0,
            false,
            &mut out,
        )?;
        Ok(out)
    }

    /// Sanitizes every contract check entry in `site_checks` for a compound
    /// assignment pattern `pat`:
    /// 1. Any check attached to a symbol nested inside a compound subpattern
    ///    wrapped by an outer `Pattern::As` has `scalar_kind` cleared to `None`
    ///    so `:use-value` cannot mutate an inner element without updating the
    ///    outer alias.
    /// 2. Every check attached to any symbol in a whole-value `as`-alias group
    ///    is sanitized against EVERY peer symbol's static type in that group
    ///    (both from `bound` and from `self.scopes.env`, when already bound).
    pub(super) fn sanitize_compound_site_checks(
        &self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        bound: &[(UniqueSymbol, Ty)],
        site_checks: &mut [(UniqueSymbol, Vec<super::traits::ContractCheck>)],
    ) {
        if site_checks.is_empty() {
            return;
        }
        let mut enclosing_aliases = Vec::new();
        self.sanitize_compound_site_checks_inner(
            pat,
            bound,
            &mut enclosing_aliases,
            0,
            false,
            site_checks,
        );
    }

    fn sanitize_compound_site_checks_inner(
        &self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        bound: &[(UniqueSymbol, Ty)],
        enclosing_aliases: &mut Vec<UniqueSymbol>,
        alias_start: usize,
        inside_outer_as: bool,
        site_checks: &mut [(UniqueSymbol, Vec<super::traits::ContractCheck>)],
    ) {
        match &pat.item {
            Pattern::Symbol(sym) => {
                let mut group: Vec<UniqueSymbol> = enclosing_aliases[alias_start..].to_vec();
                if !group.contains(sym) {
                    group.push(*sym);
                }
                self.sanitize_alias_group_site_checks(&group, bound, inside_outer_as, site_checks);
            }
            Pattern::Typed(inner, _) => {
                self.sanitize_compound_site_checks_inner(
                    inner,
                    bound,
                    enclosing_aliases,
                    alias_start,
                    inside_outer_as,
                    site_checks,
                );
            }
            Pattern::As(alias, inner) => {
                let pushed = !enclosing_aliases[alias_start..].contains(&alias.item);
                if pushed {
                    enclosing_aliases.push(alias.item);
                }
                self.sanitize_compound_site_checks_inner(
                    inner,
                    bound,
                    enclosing_aliases,
                    alias_start,
                    inside_outer_as,
                    site_checks,
                );
                if pushed {
                    enclosing_aliases.pop();
                }
            }
            Pattern::Label(_, inner) => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                self.sanitize_compound_site_checks_inner(
                    inner,
                    bound,
                    enclosing_aliases,
                    next_start,
                    child_inside_outer_as,
                    site_checks,
                );
            }
            Pattern::Tuple(elems) => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for e in elems {
                    self.sanitize_compound_site_checks_inner(
                        e,
                        bound,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        site_checks,
                    );
                }
            }
            Pattern::List { head, rest } => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for e in head {
                    self.sanitize_compound_site_checks_inner(
                        e,
                        bound,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        site_checks,
                    );
                }
                if let Some(r) = rest {
                    self.sanitize_compound_site_checks_inner(
                        r,
                        bound,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        site_checks,
                    );
                }
            }
            Pattern::Record { fields, .. } => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for (_, p) in fields {
                    self.sanitize_compound_site_checks_inner(
                        p,
                        bound,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        site_checks,
                    );
                }
            }
            Pattern::Or(alts) => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for alt in alts {
                    self.sanitize_compound_site_checks_inner(
                        alt,
                        bound,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        site_checks,
                    );
                }
            }
            Pattern::Wildcard | Pattern::Lit(_) => {
                if alias_start < enclosing_aliases.len() {
                    let group = enclosing_aliases[alias_start..].to_vec();
                    self.sanitize_alias_group_site_checks(
                        &group,
                        bound,
                        inside_outer_as,
                        site_checks,
                    );
                }
            }
        }
    }

    fn sanitize_alias_group_site_checks(
        &self,
        group: &[UniqueSymbol],
        bound: &[(UniqueSymbol, Ty)],
        inside_outer_as: bool,
        site_checks: &mut [(UniqueSymbol, Vec<super::traits::ContractCheck>)],
    ) {
        for (sym, checks) in site_checks.iter_mut() {
            if !group.contains(sym) {
                continue;
            }
            if inside_outer_as {
                for c in checks.iter_mut() {
                    c.scalar_kind = None;
                }
                continue;
            }
            for &peer in group {
                for (_, bty) in bound.iter().filter(|(s, _)| *s == peer) {
                    self.sanitize_contract_checks_for_ty(checks, bty);
                }
                if let Some(sch) = self.scopes.env.get(&peer) {
                    self.sanitize_contract_checks_for_ty(checks, &sch.ty);
                }
            }
            super::traits::normalize_chain_scalar_kinds(checks);
        }
    }

    /// Walks a pattern and registers any inline `Pattern::Typed(_, Contract)`
    /// boundary checks onto all whole-value bound parameter/alias symbols
    /// (including outer and inner `Pattern::As` aliases) and adds `Condition`
    /// to `eff`.
    pub(in crate::compiler::unify) fn attach_pattern_typed_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        bound: &[(UniqueSymbol, Ty)],
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let collected = self.collect_pattern_typed_contracts(pat, bound, eff)?;
        for (sym, checks) in collected {
            self.push_param_contract_checks(sym, &checks);
            self.record_mut_sym_contracts(sym, &checks);
        }
        Ok(())
    }

    fn push_site_contract_checks(
        out: &mut Vec<(UniqueSymbol, Vec<super::traits::ContractCheck>)>,
        sym: UniqueSymbol,
        checks: &[super::traits::ContractCheck],
    ) {
        if let Some((_, existing)) = out.iter_mut().find(|(s, _)| *s == sym) {
            super::traits::merge_contract_check_chains(existing, checks, false);
        } else {
            let mut normalized = checks.to_vec();
            super::traits::normalize_chain_scalar_kinds(&mut normalized);
            out.push((sym, normalized));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_pattern_typed_contracts_inner(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        bound: &[(UniqueSymbol, Ty)],
        eff: &EffectRow,
        enclosing_aliases: &mut Vec<UniqueSymbol>,
        alias_start: usize,
        inside_outer_as: bool,
        out: &mut Vec<(UniqueSymbol, Vec<super::traits::ContractCheck>)>,
    ) -> Result<(), Syntax> {
        match &pat.item {
            Pattern::Typed(inner, ty_expr) => {
                let mut checks = self.contract_chain_for_type_expr(&ty_expr.item, false);
                if !checks.is_empty() {
                    let mut whole_syms: Vec<UniqueSymbol> =
                        enclosing_aliases[alias_start..].to_vec();
                    collect_whole_pattern_syms(&inner.item, &mut whole_syms);
                    if !whole_syms.is_empty() {
                        if inside_outer_as {
                            for c in &mut checks {
                                c.scalar_kind = None;
                            }
                        } else {
                            for &sym in &whole_syms {
                                let mut found = false;
                                for (_, sym_ty) in bound.iter().filter(|(s, _)| *s == sym) {
                                    found = true;
                                    self.sanitize_contract_checks_for_ty(&mut checks, sym_ty);
                                }
                                if !found {
                                    for c in &mut checks {
                                        c.scalar_kind = None;
                                    }
                                }
                            }
                        }
                        super::traits::normalize_chain_scalar_kinds(&mut checks);
                        self.add_contract_condition_effect(eff, &ty_expr.span)?;
                        for sym in whole_syms {
                            Self::push_site_contract_checks(out, sym, &checks);
                        }
                    }
                }
                self.collect_pattern_typed_contracts_inner(
                    inner,
                    bound,
                    eff,
                    enclosing_aliases,
                    alias_start,
                    inside_outer_as,
                    out,
                )
            }
            Pattern::As(alias, inner) => {
                let pushed = !enclosing_aliases[alias_start..].contains(&alias.item);
                if pushed {
                    enclosing_aliases.push(alias.item);
                }
                let res = self.collect_pattern_typed_contracts_inner(
                    inner,
                    bound,
                    eff,
                    enclosing_aliases,
                    alias_start,
                    inside_outer_as,
                    out,
                );
                if pushed {
                    enclosing_aliases.pop();
                }
                res
            }
            Pattern::Label(_, inner) => {
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                self.collect_pattern_typed_contracts_inner(
                    inner,
                    bound,
                    eff,
                    enclosing_aliases,
                    next_start,
                    child_inside_outer_as,
                    out,
                )
            }
            Pattern::Tuple(elems) => {
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for e in elems {
                    self.collect_pattern_typed_contracts_inner(
                        e,
                        bound,
                        eff,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        out,
                    )?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for e in head {
                    self.collect_pattern_typed_contracts_inner(
                        e,
                        bound,
                        eff,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        out,
                    )?;
                }
                if let Some(r) = rest {
                    self.collect_pattern_typed_contracts_inner(
                        r,
                        bound,
                        eff,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        out,
                    )?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for (_, p) in fields {
                    self.collect_pattern_typed_contracts_inner(
                        p,
                        bound,
                        eff,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        out,
                    )?;
                }
                Ok(())
            }
            Pattern::Or(alts) => {
                let next_start = enclosing_aliases.len();
                let child_inside_outer_as = inside_outer_as || !enclosing_aliases.is_empty();
                for alt in alts {
                    self.collect_pattern_typed_contracts_inner(
                        alt,
                        bound,
                        eff,
                        enclosing_aliases,
                        next_start,
                        child_inside_outer_as,
                        out,
                    )?;
                }
                Ok(())
            }
            Pattern::Symbol(_) | Pattern::Wildcard | Pattern::Lit(_) => Ok(()),
        }
    }

    /// Attaches boundary contract checks from an explicit function type
    /// annotation (`f: (Port -> Zip -> String) = p -> z -> ...`,
    /// `make-port: (Int -> Port) = n -> n`) onto the lambda's parameter symbols
    /// and return expression, merging into existing return/parameter chains and
    /// sanitizing every attached or pre-existing check against both the layer's
    /// arrow type `fn_ty` and the binding's actual static type `binding_ty`.
    #[allow(clippy::only_used_in_recursion)]
    pub(super) fn attach_fn_type_contracts(
        &mut self,
        expr: &Spanned<SST>,
        te: &TypeExpr,
        fn_ty: &Ty,
        binding_ty: &Ty,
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
                arg: fn_arg,
                ret: fn_ret,
                effect: fn_eff,
            },
        ) = (&expr.item, te, self.prune_ty(fn_ty))
        else {
            return Ok(());
        };
        let (binding_arg, binding_ret, binding_eff) = match self.prune_ty(binding_ty) {
            Ty::Function {
                arg: ba,
                ret: br,
                effect: be,
            } => (*ba, *br, Some(be)),
            _ => (Ty::Never, Ty::Never, None),
        };

        self.attach_pattern_type_expr_contracts(
            &sl.arg,
            &arg.item,
            &fn_arg,
            &binding_arg,
            false,
            false,
            &fn_eff,
            binding_eff.as_ref(),
            &arg.span,
        )?;

        let mut ret_checks = self.contract_chain_for_type_expr(&ret.item, true);
        self.sanitize_contract_checks_for_ty(&mut ret_checks, &fn_ret);
        self.sanitize_contract_checks_for_ty(&mut ret_checks, &binding_ret);
        let key = expr.span.key();
        if !ret_checks.is_empty() {
            let Some(ref be) = binding_eff else {
                return Err(Syntax::error(
                    "Cannot attach `where` boundary contract on a function with an intersection type annotation",
                    &ret.span,
                ));
            };
            self.add_contract_condition_effect(&fn_eff, &ret.span)?;
            self.add_contract_condition_effect(be, &ret.span)?;
            let mut merged = self
                .traits
                .trait_plan
                .contract_return_sites
                .remove(&key)
                .unwrap_or_default();
            super::traits::merge_contract_check_chains(&mut merged, &ret_checks, true);
            self.sanitize_contract_checks_for_ty(&mut merged, &fn_ret);
            self.sanitize_contract_checks_for_ty(&mut merged, &binding_ret);
            self.traits
                .trait_plan
                .contract_return_sites
                .insert(key, merged);
        } else {
            if let Some(mut existing_ret) = self.traits.trait_plan.contract_return_sites.remove(&key)
            {
                self.sanitize_contract_checks_for_ty(&mut existing_ret, &fn_ret);
                self.sanitize_contract_checks_for_ty(&mut existing_ret, &binding_ret);
                self.traits
                    .trait_plan
                    .contract_return_sites
                    .insert(key, existing_ret);
            }
            if matches!(&sl.body.item, SST::ScopedLambda(_)) {
                self.attach_fn_type_contracts(&sl.body, &ret.item, &fn_ret, &binding_ret, span)?;
            }
        }
        Ok(())
    }

    fn sanitize_existing_sym_contracts(
        &mut self,
        sym: UniqueSymbol,
        expected_ty: &Ty,
        binding_expected_ty: &Ty,
        peer_syms: &[UniqueSymbol],
        inside_outer_as: bool,
    ) {
        if let Some(mut existing) = self.traits.trait_plan.contract_param_checks.remove(&sym) {
            if inside_outer_as {
                for c in &mut existing {
                    c.scalar_kind = None;
                }
            } else {
                self.sanitize_contract_checks_for_ty(&mut existing, expected_ty);
                self.sanitize_contract_checks_for_ty(&mut existing, binding_expected_ty);
                for &peer in peer_syms {
                    if let Some(sch) = self.scopes.env.get(&peer) {
                        self.sanitize_contract_checks_for_ty(&mut existing, &sch.ty);
                    }
                }
            }
            super::traits::normalize_chain_scalar_kinds(&mut existing);
            self.traits
                .trait_plan
                .contract_param_checks
                .insert(sym, existing);
        }
        if let Some(mut existing) = self.scopes.mut_sym_contracts.get(&sym).cloned() {
            if inside_outer_as {
                for c in &mut existing {
                    c.scalar_kind = None;
                }
            } else {
                self.sanitize_contract_checks_for_ty(&mut existing, expected_ty);
                self.sanitize_contract_checks_for_ty(&mut existing, binding_expected_ty);
                for &peer in peer_syms {
                    if let Some(sch) = self.scopes.env.get(&peer) {
                        self.sanitize_contract_checks_for_ty(&mut existing, &sch.ty);
                    }
                }
            }
            super::traits::normalize_chain_scalar_kinds(&mut existing);
            self.scopes.mut_sym_contracts.insert(sym, existing);
        }
    }

    fn sanitize_existing_pattern_param_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected_ty: &Ty,
        binding_expected_ty: &Ty,
        has_enclosing_as: bool,
        inside_outer_as: bool,
    ) {
        let mut whole_syms = Vec::new();
        collect_whole_pattern_syms(&pat.item, &mut whole_syms);
        for &sym in &whole_syms {
            self.sanitize_existing_sym_contracts(
                sym,
                expected_ty,
                binding_expected_ty,
                &whole_syms,
                inside_outer_as,
            );
        }
        match &pat.item {
            Pattern::Typed(inner, _) => self.sanitize_existing_pattern_param_contracts(
                inner,
                expected_ty,
                binding_expected_ty,
                has_enclosing_as,
                inside_outer_as,
            ),
            Pattern::As(_, inner) => self.sanitize_existing_pattern_param_contracts(
                inner,
                expected_ty,
                binding_expected_ty,
                true,
                inside_outer_as,
            ),
            Pattern::Tuple(ps) => {
                let elem_tys: Option<Vec<Ty>> = match self.prune_ty(expected_ty) {
                    Ty::Tuple(ts) if ts.len() == ps.len() => Some(ts),
                    _ => None,
                };
                let b_elem_tys: Option<Vec<Ty>> = match self.prune_ty(binding_expected_ty) {
                    Ty::Tuple(ts) if ts.len() == ps.len() => Some(ts),
                    _ => None,
                };
                let child_inside = inside_outer_as || has_enclosing_as;
                for (i, p) in ps.iter().enumerate() {
                    let et = elem_tys.as_ref().and_then(|ts| ts.get(i)).unwrap_or(&Ty::Never);
                    let bet = b_elem_tys
                        .as_ref()
                        .and_then(|ts| ts.get(i))
                        .unwrap_or(&Ty::Never);
                    self.sanitize_existing_pattern_param_contracts(p, et, bet, false, child_inside);
                }
            }
            Pattern::Record {
                name, fields: pfs, ..
            } => {
                let child_inside = inside_outer_as || has_enclosing_as;
                if name.is_some() {
                    if child_inside {
                        for (_, p) in pfs {
                            let mut inner_syms = Vec::new();
                            collect_all_pattern_syms(&p.item, &mut inner_syms);
                            for sym in inner_syms {
                                self.sanitize_existing_sym_contracts(
                                    sym,
                                    &Ty::Never,
                                    &Ty::Never,
                                    &[],
                                    true,
                                );
                            }
                        }
                    }
                    return;
                }
                let rec_fields: Option<BTreeMap<String, Ty>> = match self.prune_ty(expected_ty) {
                    Ty::Record(row) => Some(self.flatten_field_row(&row).0),
                    Ty::Var(id) => self.record_constraint_of(id).map(|rc| rc.fields.clone()),
                    _ => None,
                };
                let b_rec_fields: Option<BTreeMap<String, Ty>> =
                    match self.prune_ty(binding_expected_ty) {
                        Ty::Record(row) => Some(self.flatten_field_row(&row).0),
                        Ty::Var(id) => self.record_constraint_of(id).map(|rc| rc.fields.clone()),
                        _ => None,
                    };
                for (fname, p) in pfs {
                    let ft = rec_fields
                        .as_ref()
                        .and_then(|m| m.get(fname))
                        .unwrap_or(&Ty::Never);
                    let bft = b_rec_fields
                        .as_ref()
                        .and_then(|m| m.get(fname))
                        .unwrap_or(&Ty::Never);
                    self.sanitize_existing_pattern_param_contracts(
                        p,
                        ft,
                        bft,
                        false,
                        child_inside,
                    );
                }
            }
            Pattern::List { head, rest } => {
                let elem_ty = match self.prune_ty(expected_ty) {
                    Ty::List(e) => *e,
                    _ => Ty::Never,
                };
                let b_elem_ty = match self.prune_ty(binding_expected_ty) {
                    Ty::List(e) => *e,
                    _ => Ty::Never,
                };
                let child_inside = inside_outer_as || has_enclosing_as;
                for p in head {
                    self.sanitize_existing_pattern_param_contracts(
                        p,
                        &elem_ty,
                        &b_elem_ty,
                        false,
                        child_inside,
                    );
                }
                if let Some(r) = rest {
                    self.sanitize_existing_pattern_param_contracts(
                        r,
                        expected_ty,
                        binding_expected_ty,
                        false,
                        child_inside,
                    );
                }
            }
            Pattern::Label(_, inner) => {
                if inside_outer_as || has_enclosing_as {
                    let mut inner_syms = Vec::new();
                    collect_all_pattern_syms(&inner.item, &mut inner_syms);
                    for sym in inner_syms {
                        self.sanitize_existing_sym_contracts(
                            sym,
                            &Ty::Never,
                            &Ty::Never,
                            &[],
                            true,
                        );
                    }
                }
            }
            Pattern::Or(alts) => {
                let child_inside = inside_outer_as || has_enclosing_as;
                for alt in alts {
                    self.sanitize_existing_pattern_param_contracts(
                        alt,
                        expected_ty,
                        binding_expected_ty,
                        false,
                        child_inside,
                    );
                }
            }
            Pattern::Symbol(_) | Pattern::Wildcard | Pattern::Lit(_) => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn attach_pattern_type_expr_contracts(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        te: &TypeExpr,
        expected_ty: &Ty,
        binding_expected_ty: &Ty,
        has_enclosing_as: bool,
        inside_outer_as: bool,
        eff: &EffectRow,
        binding_eff: Option<&EffectRow>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let te = match te {
            TypeExpr::Constrained { ty, .. } => &ty.item,
            other => other,
        };
        let mut checks = self.contract_chain_for_type_expr(te, false);
        let mut whole_syms = Vec::new();
        collect_whole_pattern_syms(&pat.item, &mut whole_syms);
        if !checks.is_empty() && binding_eff.is_none() {
            return Err(Syntax::error(
                "Cannot attach `where` boundary contract on a function with an intersection type annotation",
                span,
            ));
        }
        if !checks.is_empty() && !whole_syms.is_empty() {
            if inside_outer_as {
                for c in &mut checks {
                    c.scalar_kind = None;
                }
            } else {
                self.sanitize_contract_checks_for_ty(&mut checks, expected_ty);
                self.sanitize_contract_checks_for_ty(&mut checks, binding_expected_ty);
                for &sym in &whole_syms {
                    if let Some(sch) = self.scopes.env.get(&sym) {
                        self.sanitize_contract_checks_for_ty(&mut checks, &sch.ty);
                    }
                }
            }
            super::traits::normalize_chain_scalar_kinds(&mut checks);
            self.add_contract_condition_effect(eff, span)?;
            if let Some(be) = binding_eff {
                self.add_contract_condition_effect(be, span)?;
            }
            for &sym in &whole_syms {
                self.push_param_contract_checks(sym, &checks);
                self.record_mut_sym_contracts(sym, &checks);
            }
            self.sanitize_existing_pattern_param_contracts(
                pat,
                expected_ty,
                binding_expected_ty,
                has_enclosing_as,
                inside_outer_as,
            );
            return Ok(());
        }
        for &sym in &whole_syms {
            self.sanitize_existing_sym_contracts(
                sym,
                expected_ty,
                binding_expected_ty,
                &whole_syms,
                inside_outer_as,
            );
        }
        match (&pat.item, te) {
            (Pattern::Typed(inner, _), _) => self.attach_pattern_type_expr_contracts(
                inner,
                te,
                expected_ty,
                binding_expected_ty,
                has_enclosing_as,
                inside_outer_as,
                eff,
                binding_eff,
                span,
            ),
            (Pattern::As(_, inner), _) => self.attach_pattern_type_expr_contracts(
                inner,
                te,
                expected_ty,
                binding_expected_ty,
                true,
                inside_outer_as,
                eff,
                binding_eff,
                span,
            ),
            (Pattern::Tuple(ps), TypeExpr::Tuple(tes)) if ps.len() == tes.len() => {
                let elem_tys: Option<Vec<Ty>> = match self.prune_ty(expected_ty) {
                    Ty::Tuple(ts) if ts.len() == ps.len() => Some(ts),
                    _ => None,
                };
                let b_elem_tys: Option<Vec<Ty>> = match self.prune_ty(binding_expected_ty) {
                    Ty::Tuple(ts) if ts.len() == ps.len() => Some(ts),
                    _ => None,
                };
                let child_inside_outer_as = inside_outer_as || has_enclosing_as;
                for (i, (p, t)) in ps.iter().zip(tes.iter()).enumerate() {
                    let elem_ty = elem_tys
                        .as_ref()
                        .and_then(|ts| ts.get(i))
                        .unwrap_or(&Ty::Never);
                    let b_elem_ty = b_elem_tys
                        .as_ref()
                        .and_then(|ts| ts.get(i))
                        .unwrap_or(&Ty::Never);
                    self.attach_pattern_type_expr_contracts(
                        p,
                        &t.item,
                        elem_ty,
                        b_elem_ty,
                        false,
                        child_inside_outer_as,
                        eff,
                        binding_eff,
                        &t.span,
                    )?;
                }
                Ok(())
            }
            (Pattern::Record { fields: pfs, .. }, TypeExpr::Record { fields: tfs, .. }) => {
                let rec_fields: Option<BTreeMap<String, Ty>> = match self.prune_ty(expected_ty) {
                    Ty::Record(row) => Some(self.flatten_field_row(&row).0),
                    Ty::Var(id) => self.record_constraint_of(id).map(|rc| rc.fields.clone()),
                    _ => None,
                };
                let b_rec_fields: Option<BTreeMap<String, Ty>> =
                    match self.prune_ty(binding_expected_ty) {
                        Ty::Record(row) => Some(self.flatten_field_row(&row).0),
                        Ty::Var(id) => self.record_constraint_of(id).map(|rc| rc.fields.clone()),
                        _ => None,
                    };
                let child_inside_outer_as = inside_outer_as || has_enclosing_as;
                for (name, p) in pfs {
                    let field_ty = rec_fields
                        .as_ref()
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Ty::Never);
                    let b_field_ty = b_rec_fields
                        .as_ref()
                        .and_then(|m| m.get(name))
                        .unwrap_or(&Ty::Never);
                    if let Some((_, t)) = tfs.iter().find(|(k, _)| k == name) {
                        self.attach_pattern_type_expr_contracts(
                            p,
                            &t.item,
                            field_ty,
                            b_field_ty,
                            false,
                            child_inside_outer_as,
                            eff,
                            binding_eff,
                            &t.span,
                        )?;
                    } else {
                        self.sanitize_existing_pattern_param_contracts(
                            p,
                            field_ty,
                            b_field_ty,
                            false,
                            child_inside_outer_as,
                        );
                    }
                }
                Ok(())
            }
            _ => {
                self.sanitize_existing_pattern_param_contracts(
                    pat,
                    expected_ty,
                    binding_expected_ty,
                    has_enclosing_as,
                    inside_outer_as,
                );
                Ok(())
            }
        }
    }
}

pub(super) fn collect_all_pattern_syms(
    pat: &Pattern<UniqueSymbol>,
    out: &mut Vec<UniqueSymbol>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if !out.contains(sym) {
                out.push(*sym);
            }
        }
        Pattern::As(alias, inner) => {
            if !out.contains(&alias.item) {
                out.push(alias.item);
            }
            collect_all_pattern_syms(&inner.item, out);
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            collect_all_pattern_syms(&inner.item, out);
        }
        Pattern::Tuple(elems) => {
            for e in elems {
                collect_all_pattern_syms(&e.item, out);
            }
        }
        Pattern::List { head, rest } => {
            for e in head {
                collect_all_pattern_syms(&e.item, out);
            }
            if let Some(r) = rest {
                collect_all_pattern_syms(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_all_pattern_syms(&p.item, out);
            }
        }
        Pattern::Or(alts) => {
            for alt in alts {
                collect_all_pattern_syms(&alt.item, out);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

pub(super) fn collect_pattern_sym_type_anns(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    out: &mut HashMap<UniqueSymbol, Vec<Spanned<TypeExpr>>>,
) {
    let mut enclosing_aliases = Vec::new();
    collect_pattern_sym_type_anns_inner(pat, &mut enclosing_aliases, 0, out);
}

fn collect_pattern_sym_type_anns_inner(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    enclosing_aliases: &mut Vec<UniqueSymbol>,
    alias_start: usize,
    out: &mut HashMap<UniqueSymbol, Vec<Spanned<TypeExpr>>>,
) {
    match &pat.item {
        Pattern::Typed(inner, ty_expr) => {
            let mut whole_syms: Vec<UniqueSymbol> = enclosing_aliases[alias_start..].to_vec();
            collect_whole_pattern_syms(&inner.item, &mut whole_syms);
            for sym in whole_syms {
                out.entry(sym).or_default().push((**ty_expr).clone());
            }
            collect_pattern_sym_type_anns_inner(inner, enclosing_aliases, alias_start, out);
        }
        Pattern::As(alias, inner) => {
            let pushed = !enclosing_aliases[alias_start..].contains(&alias.item);
            if pushed {
                enclosing_aliases.push(alias.item);
            }
            collect_pattern_sym_type_anns_inner(inner, enclosing_aliases, alias_start, out);
            if pushed {
                enclosing_aliases.pop();
            }
        }
        Pattern::Label(_, inner) => {
            let next_start = enclosing_aliases.len();
            collect_pattern_sym_type_anns_inner(inner, enclosing_aliases, next_start, out);
        }
        Pattern::Tuple(elems) => {
            let next_start = enclosing_aliases.len();
            for e in elems {
                collect_pattern_sym_type_anns_inner(e, enclosing_aliases, next_start, out);
            }
        }
        Pattern::List { head, rest } => {
            let next_start = enclosing_aliases.len();
            for e in head {
                collect_pattern_sym_type_anns_inner(e, enclosing_aliases, next_start, out);
            }
            if let Some(r) = rest {
                collect_pattern_sym_type_anns_inner(r, enclosing_aliases, next_start, out);
            }
        }
        Pattern::Record { fields, .. } => {
            let next_start = enclosing_aliases.len();
            for (_, p) in fields {
                collect_pattern_sym_type_anns_inner(p, enclosing_aliases, next_start, out);
            }
        }
        Pattern::Or(alts) => {
            let next_start = enclosing_aliases.len();
            for alt in alts {
                collect_pattern_sym_type_anns_inner(alt, enclosing_aliases, next_start, out);
            }
        }
        Pattern::Symbol(_) | Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

pub(super) fn collect_whole_pattern_syms(
    pat: &Pattern<UniqueSymbol>,
    out: &mut Vec<UniqueSymbol>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if !out.contains(sym) {
                out.push(*sym);
            }
        }
        Pattern::As(alias, inner) => {
            if !out.contains(&alias.item) {
                out.push(alias.item);
            }
            collect_whole_pattern_syms(&inner.item, out);
        }
        Pattern::Typed(inner, _) => {
            collect_whole_pattern_syms(&inner.item, out);
        }
        _ => {}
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

#[cfg(test)]
mod r3_infer_effects_tests {
    use super::*;
    use crate::common::{FieldRow, SingletonTy, Source, Span};
    use crate::compiler::hoist::HoistMeta;
    use crate::compiler::unify::traits::{ContractCheck, ContractScalarKind};
    use crate::compiler::unify::DictAccess;

    #[test]
    fn r3_b_l1_open_record_extra_field_sanitizes_existing_param_contract() {
        let src = Source::source("");
        let sp = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let sym_a = UniqueSymbol(101);
        let sym_b = UniqueSymbol(102);
        let chk_sym = UniqueSymbol(103);

        // Pre-populate an existing scalar Int param contract on `sym_b` (as attached
        // from an inner layer or inline pattern annotation).
        u.traits.trait_plan.contract_param_checks.insert(
            sym_b,
            vec![ContractCheck {
                name: "Small".to_string(),
                qualified_name: "Small\x1froot".to_string(),
                access: DictAccess::Local(chk_sym),
                scalar_kind: Some(ContractScalarKind::Int),
            }],
        );

        let pat = Spanned::new(
            Pattern::Record {
                name: None,
                fields: vec![
                    ("a".to_string(), Spanned::new(Pattern::Symbol(sym_a), sp.clone())),
                    ("b".to_string(), Spanned::new(Pattern::Symbol(sym_b), sp.clone())),
                ],
                open: true,
            },
            sp.clone(),
        );
        // Open `TypeExpr::Record` mentions only `a`, omitting extra pattern field `b`.
        let te = TypeExpr::Record {
            fields: vec![("a".to_string(), Spanned::new(TypeExpr::Int, sp.clone()))],
            open: true,
        };
        let mut expected_fields = BTreeMap::new();
        expected_fields.insert("a".to_string(), Ty::Int);
        expected_fields.insert("b".to_string(), Ty::Int);
        let expected_ty = Ty::Record(FieldRow::from_fields(expected_fields, None));

        // Refined binding type narrows extra field `b` to `1 | 2`, which must strip
        // `scalar_kind` from `sym_b`'s existing contract.
        let mut binding_fields = BTreeMap::new();
        binding_fields.insert("a".to_string(), Ty::Int);
        binding_fields.insert(
            "b".to_string(),
            Ty::Union(vec![
                Ty::Singleton(SingletonTy::Int(1)),
                Ty::Singleton(SingletonTy::Int(2)),
            ]),
        );
        let binding_ty = Ty::Record(FieldRow::from_fields(binding_fields, None));

        let eff = EffectRow::Empty;
        u.attach_pattern_type_expr_contracts(
            &pat,
            &te,
            &expected_ty,
            &binding_ty,
            false,
            false,
            &eff,
            Some(&eff),
            &sp,
        )
        .expect("sanitizing open record extra field must succeed");

        let sanitized = u
            .traits
            .trait_plan
            .contract_param_checks
            .get(&sym_b)
            .expect("sym_b contract must remain attached");
        assert_eq!(sanitized.len(), 1);
        assert_eq!(
            sanitized[0].scalar_kind, None,
            "extra field in open TypeExpr::Record must strip scalar_kind against refined binding field"
        );
    }
}
