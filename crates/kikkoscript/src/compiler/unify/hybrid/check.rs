use crate::{
    common::{
        Builtin,
        Lit,
        Span, Spanned,
        EffectRow, FieldRow, RecordConstraint, Scheme, SingletonTy, Ty,
    },
    compat::*,
    compiler::{
        syntax::{Note, Syntax},
        unify::{
            IntersectionArmCtx, TypeDef, Unifier, MAX_HYBRID_BACKTRACK_DEPTH,
            MAX_HYBRID_CHECK_DEPTH, MAX_UNIFY_STEPS,
        },
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, Pattern, ScopedLambda, TypeExpr, UnaryOp, SST},
    },
};

impl Unifier {
    /// Bidirectional expression checking against an expected type containing an
    /// explicit Hybrid B union (`Int | String`, `[Int | String]`,
    /// `Map String (Int | String)`, `Bool -> Int | String`, etc.).
    pub(in crate::compiler::unify) fn check_expr(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded complexity limit during bidirectional union checking",
                &expr.span,
            ));
        }
        if self.limits.hybrid_check_depth >= MAX_HYBRID_CHECK_DEPTH {
            return Err(Syntax::error(
                "Bidirectional union checking exceeded maximum expression depth",
                &expr.span,
            ));
        }
        self.limits.hybrid_check_depth += 1;
        let res = self.check_expr_inner(expr, expected, eff);
        self.limits.hybrid_check_depth -= 1;
        if res.is_ok() {
            if let Some(ref mut st) = self.trackers.side_table {
                let key = expr.span.key();
                if !st.expr_types.contains_key(&key) {
                    st.expr_types.insert(key, expected.clone());
                }
            }
        }
        res
    }

    #[inline(never)]
    fn check_expr_inner(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let exp = self.prune_ty(expected);
        let allow_singleton_base_check = (matches!(exp, Ty::Int | Ty::Bool | Ty::String | Ty::Keyword)
            || self.trackers.intersection_arm_ctx.is_some())
            && matches!(
                &expr.item,
                SST::Base(Base::Block(_) | Base::If(..) | Base::Match(..) | Base::List(_))
                    | SST::ScopedHandle(_)
                    | SST::ScopedRestart(_)
            );
        if !self.ty_needs_bidirectional(&exp) && !allow_singleton_base_check {
            return self.check_expr_fallback_infer(expr, &exp, eff);
        }

        match &expr.item {
            SST::Base(Base::Block(stmts)) => self.check_expr_block(stmts, &exp, eff, &expr.span),
            SST::Base(Base::If(cond, then_b, else_b)) => {
                self.infer_if_hybrid(cond, then_b, else_b, Some(&exp), eff, &expr.span)
                    .map(|_| ())
            }
            SST::Base(Base::Match(scrutinee, arms)) => self
                .infer_match_with_expected(scrutinee, arms, Some(&exp), eff, &expr.span)
                .map(|_| ()),
            SST::ScopedHandle(sh) => self
                .infer_handle_with_expected(sh, Some(&exp), eff, &expr.span)
                .map(|_| ()),
            SST::ScopedRestart(sr) => self
                .infer_restart_with_expected(sr, Some(&exp), eff)
                .map(|_| ()),
            _ => self.check_expr_compound(expr, exp, eff),
        }
    }

    #[inline(never)]
    fn check_expr_fallback_infer(
        &mut self,
        expr: &Spanned<SST>,
        exp: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let actual = self.infer(expr, eff)?;
        self.check_subtype(&actual, exp, &expr.span)
    }

    #[inline(never)]
    fn check_expr_compound(
        &mut self,
        expr: &Spanned<SST>,
        exp: Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        match (&expr.item, &exp) {
            (SST::ScopedLambda(sl), Ty::Intersection(arms))
                if arms
                    .iter()
                    .all(|m| matches!(self.prune_ty(m), Ty::Function { .. })) =>
            {
                self.check_expr_lambda_intersection(sl, arms)
            }
            (
                SST::ScopedLambda(sl),
                Ty::Function {
                    arg: exp_arg,
                    ret: exp_ret,
                    effect: exp_eff,
                },
            ) => self.check_expr_lambda_fn(sl, exp_arg, exp_ret, exp_eff),
            (SST::Base(Base::List(items)), Ty::List(elem_exp)) => {
                for item in items {
                    self.check_expr(item, elem_exp, eff)?;
                }
                Ok(())
            }
            // List concatenation `[1] ++ ["two"] :: [Int | String]`
            (SST::Base(Base::BinOp(BinOp::SeqConcat, left, right)), Ty::List(_)) => {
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
                self.check_expr_record(fields, row, &exp, eff, &expr.span)
            }
            (SST::Base(Base::NominalRecord(rec_name, fields)), Ty::Record(_) | Ty::Named(_, _)) => {
                self.check_expr_nominal_record(rec_name, fields, &exp, eff, &expr.span)
            }
            (
                SST::Base(Base::NominalRecordUpdate(rec_name, base, fields)),
                Ty::Record(_) | Ty::Named(_, _),
            ) => self.check_expr_nominal_record_update(rec_name, base, fields, &exp, eff, &expr.span),
            // Record update `{ ..base, port: "8080" } : { host: String, port: Int | String }`
            (SST::Base(Base::RecordUpdate(base, fields)), Ty::Record(row)) => {
                self.check_expr_record_update(base, fields, row, &exp, eff, &expr.span)
            }
            // Label / ADT constructor checking (e.g. `Some (if flag then 1 else "x") : Option (Int | String)`).
            (SST::Base(Base::Label(_, tag)), Ty::Variant(row)) => {
                self.check_expr_variant_label(expr, tag, row, &exp, eff)
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Variant(row))
                if matches!(&fun.item, SST::Base(Base::Label(_, _))) =>
            {
                self.check_expr_variant_call(expr, fun, arg, row, &exp, eff)
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Named(adt_name, args))
                if matches!(&fun.item, SST::Base(Base::Label(_, _))) =>
            {
                self.check_expr_named_ctor_call(expr, fun, arg, adt_name, args, &exp, eff)
            }
            // Bidirectional map literal checking (`{ :k v, ... }` / `map-from [...]`
            // and `{ ..base, :k v }` / `map-assoc k v base`) against `Map K V`
            // so arbitrarily nested union-typed open maps check cleanly without
            // premature homogeneous unification.
            (SST::Base(Base::Call(fun, arg)), Ty::Map(k_exp, v_exp))
                if matches!(&fun.item, SST::Base(Base::Builtin(Builtin::MapFrom))) =>
            {
                self.record_session_builtin_ref(Builtin::MapFrom.name());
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
                self.record_session_builtin_ref(Builtin::MapAssoc.name());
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
                self.record_session_builtin_ref(Builtin::SetFrom.name());
                self.check_expr(arg, &Ty::List(elem_exp.clone()), eff)
            }
            // Structural `record-to-map` lifts heterogeneous closed records OR
            // homogeneously constrained open rows into `Map String (T1 | T2 | ...)`.
            (SST::Base(Base::Call(fun, arg)), Ty::Map(k_exp, v_exp))
                if matches!(&fun.item, SST::Base(Base::Builtin(Builtin::RecordToMap))) =>
            {
                self.record_session_builtin_ref(Builtin::RecordToMap.name());
                self.check_expr_record_to_map(arg, k_exp, v_exp, eff, &expr.span)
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
                ) && !self.is_std_map_path_call_spine(fun) =>
            {
                self.check_expr_call_spine(fun, arg, &exp, eff, &expr.span)
            }
            (SST::Base(Base::TypeAscribe(inner, ty_expr)), _) => {
                self.check_expr_type_ascribe(inner, ty_expr, &exp, eff, &expr.span)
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
                    | Base::BinOp(BinOp::SeqConcat, _, _),
                )
                | SST::ScopedLambda(_),
                Ty::Union(members),
            ) => self.check_expr_union_fallback(expr, members, &exp, eff),
            _ => {
                let actual = self.refine_expr_ty_shallow(expr, eff)?;
                self.check_subtype(&actual, &exp, &expr.span)
            }
        }
    }

    #[inline(never)]
    fn check_expr_block(
        &mut self,
        stmts: &[Spanned<SST>],
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        if stmts.is_empty() {
            return self.check_subtype(&Ty::Unit, exp, span);
        }
        let is_root = core::mem::replace(&mut self.effects.in_root_block, false);
        let pre_mut_len = self.scopes.live_mut_syms.len();
        if !is_root {
            self.push_effect_scope();
        }
        let res = (|| {
            let last_idx = stmts.len() - 1;
            if last_idx > 0 {
                let _ = self.infer_block_inner(&stmts[..last_idx], eff)?;
            }
            self.check_expr(&stmts[last_idx], exp, eff)
        })();
        // `do ... end` (`Base::Block`) does not close a lexical variable
        // scope; `mut` bindings introduced inside it remain live in the
        // enclosing scope, so keep `live_mut_syms` intact across exit
        // while retaining `pre_mut_len` for the local-effect escape scan.
        let block_frame = if !is_root {
            Some(self.pop_effect_scope())
        } else {
            None
        };
        if let Err(err) = res {
            self.maybe_clear_effect_mut_logs();
            return Err(err);
        }
        if let Some(frame) = block_frame {
            let prop_tags = frame.tags.clone();
            let check_res =
                self.check_no_escaping_local_effects(frame, exp, eff, pre_mut_len, span);
            self.maybe_clear_effect_mut_logs();
            check_res?;
            self.propagate_effect_tags_to_parent(prop_tags);
        }
        Ok(())
    }

    #[inline(never)]
    fn check_expr_lambda_intersection(
        &mut self,
        sl: &ScopedLambda<Spanned<SST>>,
        arms: &[Ty],
    ) -> Result<(), Syntax> {
        let ScopedLambda { arg, body, .. } = sl;
        let param_name = match &arg.item {
            Pattern::Symbol(sym) => self.scopes.symbol_names.get(sym).cloned(),
            Pattern::Typed(inner, _) => match &inner.item {
                Pattern::Symbol(sym) => self.scopes.symbol_names.get(sym).cloned(),
                _ => None,
            },
            _ => None,
        };
        let arm_spans = self.trackers.pending_inter_arm_spans.take();
        let total_arms = arms.len();
        let mut failures: Vec<Syntax> = Vec::new();
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        enum InterElabSiteKey {
            Method(crate::common::SpanKey, UniqueSymbol),
            FieldMethod(crate::common::SpanKey),
            Call(crate::common::SpanKey, UniqueSymbol),
            FieldCall(crate::common::SpanKey),
            ImplInfo(UniqueSymbol),
            ContractDef(UniqueSymbol),
            ContractAscribe(crate::common::SpanKey),
            ContractAssign(crate::common::SpanKey),
            ContractCompoundAssign(crate::common::SpanKey),
            ContractCtorArg(crate::common::SpanKey),
            ContractCtorFn(crate::common::SpanKey),
            ContractReturn(crate::common::SpanKey),
            ContractParam(UniqueSymbol),
        }
        // Track per-`SpanKey` smartmatch (`~~`), static trait/contract
        // dispatch decisions, local helper dict-param arities, and
        // decimal literal representations (`Rat` vs `Float`) across
        // committed intersection arms so two arms never silently
        // overwrite or mismatch each other's elaboration sites.
        let mut committed_sm_decisions: HashMap<
            crate::common::SpanKey,
            (Option<String>, usize, String),
        > = HashMap::new();
        let mut committed_site_decisions: HashMap<
            InterElabSiteKey,
            (String, String, usize, String),
        > = HashMap::new();
        let mut committed_fn_dict_params: HashMap<
            UniqueSymbol,
            (Vec<UniqueSymbol>, Vec<String>, usize, String),
        > = HashMap::new();
        let mut committed_decimal_kinds: HashMap<
            crate::common::SpanKey,
            (bool, usize, String),
        > = HashMap::new();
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
            let active_input = self.box_mono_ty(self.prune_ty(&exp_arg));
            let prev_ctx = self.trackers.intersection_arm_ctx.replace(IntersectionArmCtx {
                arm_index: idx + 1,
                total_arms,
                arm_sig: arm_sig.clone(),
                arm_span: arm_span.clone(),
                param_name: param_name.clone(),
                active_input: Some(active_input),
                catchall_pat_span: None,
            });
            let dec_vars_start = self.trackers.decimal_lit_vars.len();
            let sm_trail_start = self.traits.smartmatch_sites_trail.len();
            let sm_stack_start = self.traits.smartmatch_stack.last().map_or(0, Vec::len);
            let mark = self.begin_trail();
            let saved_sites = self.take_trait_plan_sites();
            self.push_ann_scope(HashMap::new());
            let arm_res = self.check_expr_lambda_intersection_arm_body(
                arg,
                body,
                &exp_arg,
                &exp_ret,
                &exp_eff,
                sm_stack_start,
            );
            let newly_bound = self
                .scopes
                .env
                .newly_inserted_keys_since(mark.env_trail_len);
            let mut arm_local_bound_syms: Vec<(UniqueSymbol, Vec<String>)> = newly_bound
                .into_iter()
                .filter_map(|k| {
                    let sch = self.scopes.env.get(&k)?;
                    Some((
                        k,
                        sch.trait_bounds
                            .iter()
                            .map(|b| b.trait_name.clone())
                            .collect(),
                    ))
                })
                .collect();
            let mut arm_sites = self.take_trait_plan_sites();
            for &sym in arm_sites.fn_dict_params.keys() {
                if !arm_local_bound_syms.iter().any(|(s, _)| *s == sym) {
                    let bounds = self
                        .scopes
                        .env
                        .get(&sym)
                        .map(|sch| {
                            sch.trait_bounds
                                .iter()
                                .map(|b| b.trait_name.clone())
                                .collect()
                        })
                        .unwrap_or_default();
                    arm_local_bound_syms.push((sym, bounds));
                }
            }
            self.restore_trait_plan_sites(saved_sites);
            self.scopes.env.rollback_to_mark(mark.env_trail_len);
            self.scopes.modules.rollback_to_mark(mark.modules_trail_len);
            self.scopes
                .mut_sym_contracts
                .rollback_to_mark(mark.mut_contracts_trail_len);
            self.scopes
                .pending_forward_mut_decls
                .rollback_to_mark(mark.pending_forward_mut_trail_len);
            self.scopes
                .uninitialized_forward_syms
                .rollback_to_mark(mark.uninit_forward_syms_trail_len);
            self.pop_ann_scope();
            self.trackers.intersection_arm_ctx = prev_ctx;
            let arm_res = match arm_res {
                Ok(()) => {
                    let mut conflict: Option<Syntax> = None;
                    let mut arm_param_canon: HashMap<UniqueSymbol, (UniqueSymbol, usize)> =
                        HashMap::new();
                    for (&owner, params) in &arm_sites.fn_dict_params {
                        for (slot, &p) in params.iter().enumerate() {
                            arm_param_canon.insert(p, (owner, slot));
                        }
                    }
                    let mut arm_param_remap: HashMap<UniqueSymbol, UniqueSymbol> = HashMap::new();
                    for (sym, cur_bounds) in &arm_local_bound_syms {
                        let cur_params: &[UniqueSymbol] = arm_sites
                            .fn_dict_params
                            .get(sym)
                            .map_or(&[], Vec::as_slice);
                        if let Some((prev_params, prev_bounds, prev_idx, prev_sig)) =
                            committed_fn_dict_params.get(sym)
                        {
                            if prev_params.len() != cur_params.len() || prev_bounds != cur_bounds {
                                let bname = self
                                    .scopes
                                    .symbol_names
                                    .get(sym)
                                    .map(|s| s.as_str())
                                    .unwrap_or("<local>");
                                conflict = Some(
                                    Syntax::error(
                                        &format!(
                                            "Conflicting trait dictionary parameters for local binding `{}` across intersection arms {} (`{}`) and {} (`{}`): arm {} expects {} ({:?}), while arm {} expects {} ({:?})",
                                            bname,
                                            prev_idx,
                                            prev_sig,
                                            idx + 1,
                                            arm_sig,
                                            prev_idx,
                                            prev_params.len(),
                                            prev_bounds,
                                            idx + 1,
                                            cur_params.len(),
                                            cur_bounds
                                        ),
                                        &body.span,
                                    )
                                    .with_hint(
                                        "give the local helper an explicit type annotation or separate it per match branch so every arm compiles the same dictionary calling convention",
                                    ),
                                );
                                break;
                            }
                            for (&p_prev, &p_cur) in prev_params.iter().zip(cur_params.iter()) {
                                if p_cur != p_prev {
                                    arm_param_remap.insert(p_cur, p_prev);
                                }
                            }
                        }
                    }
                    let mut touched: Vec<(crate::common::SpanKey, Option<String>)> = Vec::new();
                    for (k, _) in &self.traits.smartmatch_sites_trail[sm_trail_start..] {
                        if !touched.iter().any(|(ek, _)| ek == k) {
                            touched.push((
                                *k,
                                self.smartmatch_site_dispatch_key_canon(*k, &arm_param_canon),
                            ));
                        }
                    }
                    if let Some(sframe) = self.traits.smartmatch_stack.last() {
                        for sm in &sframe[sm_stack_start.min(sframe.len())..] {
                            let k = sm.span.key();
                            let pending_dec = Some(format!(
                                "deferred `~~` ({:?}, {:?})",
                                self.prune_ty(&sm.lhs_ty),
                                self.prune_ty(&sm.rhs_ty)
                            ));
                            if !touched.iter().any(|(ek, _)| *ek == k) {
                                touched.push((k, pending_dec));
                            }
                        }
                    }
                    let mut arm_entries: Vec<(crate::common::SpanKey, Option<String>)> =
                        Vec::with_capacity(touched.len());
                    if conflict.is_none() {
                        for (k, cur_dec) in touched {
                            if let Some((prev_dec, prev_idx, prev_sig)) =
                                committed_sm_decisions.get(&k)
                            {
                                if prev_dec != &cur_dec {
                                    let prev_desc = prev_dec
                                        .as_deref()
                                        .unwrap_or("native/equality `~~`");
                                    let cur_desc = cur_dec
                                        .as_deref()
                                        .unwrap_or("native/equality `~~`");
                                    conflict = Some(
                                        Syntax::error(
                                            &format!(
                                                "Conflicting smartmatch `~~` dispatch across intersection arms {} (`{}`) and {} (`{}`): arm {} uses {}, while arm {} uses {}",
                                                prev_idx,
                                                prev_sig,
                                                idx + 1,
                                                arm_sig,
                                                prev_idx,
                                                prev_desc,
                                                idx + 1,
                                                cur_desc
                                            ),
                                            &body.span,
                                        )
                                        .with_hint(
                                            "branch on the operand type with `match` or `if is-...` so each `~~` site has a single static dispatch target",
                                        ),
                                    );
                                    break;
                                }
                            }
                            arm_entries.push((k, cur_dec));
                        }
                    }
                    let mut site_entries: Vec<(InterElabSiteKey, String, String)> = Vec::new();
                    if conflict.is_none() {
                        for ((sk, sym), (mname, dict)) in &arm_sites.method_sites {
                            let (dk, dd) =
                                self.dict_expr_dispatch_key_canon(dict, &arm_param_canon);
                            site_entries.push((
                                InterElabSiteKey::Method(*sk, *sym),
                                format!("method:{}:{}", mname, dk),
                                format!("trait method `{}` ({})", mname, dd),
                            ));
                        }
                        for (sk, (mname, dict)) in &arm_sites.field_method_sites {
                            let (dk, dd) =
                                self.dict_expr_dispatch_key_canon(dict, &arm_param_canon);
                            site_entries.push((
                                InterElabSiteKey::FieldMethod(*sk),
                                format!("fmethod:{}:{}", mname, dk),
                                format!("module trait method `.{}` ({})", mname, dd),
                            ));
                        }
                        for ((sk, sym), dicts) in &arm_sites.call_sites {
                            let parts: Vec<(String, String)> = dicts
                                .iter()
                                .map(|d| self.dict_expr_dispatch_key_canon(d, &arm_param_canon))
                                .collect();
                            let ck = parts
                                .iter()
                                .map(|(k, _)| k.as_str())
                                .collect::<Vec<_>>()
                                .join(", ");
                            let cd = parts
                                .iter()
                                .map(|(_, d)| d.as_str())
                                .collect::<Vec<_>>()
                                .join(", ");
                            site_entries.push((
                                InterElabSiteKey::Call(*sk, *sym),
                                format!("call:[{}]", ck),
                                format!("constrained call [{}]", cd),
                            ));
                        }
                        for (sk, dicts) in &arm_sites.field_call_sites {
                            let parts: Vec<(String, String)> = dicts
                                .iter()
                                .map(|d| self.dict_expr_dispatch_key_canon(d, &arm_param_canon))
                                .collect();
                            let ck = parts
                                .iter()
                                .map(|(k, _)| k.as_str())
                                .collect::<Vec<_>>()
                                .join(", ");
                            let cd = parts
                                .iter()
                                .map(|(_, d)| d.as_str())
                                .collect::<Vec<_>>()
                                .join(", ");
                            site_entries.push((
                                InterElabSiteKey::FieldCall(*sk),
                                format!("fcall:[{}]", ck),
                                format!("module constrained call [{}]", cd),
                            ));
                        }
                        for (sym, info) in &arm_sites.impl_info {
                            let mnames: Vec<&str> = info
                                .method_syms
                                .iter()
                                .map(|(n, _)| n.as_str())
                                .collect();
                            let key =
                                format!("impl:{}:{}", info.param_syms.len(), mnames.join(","));
                            site_entries.push((
                                InterElabSiteKey::ImplInfo(*sym),
                                key.clone(),
                                key,
                            ));
                        }
                        for (sym, kind) in &arm_sites.contract_defs {
                            let key = format!("cdef:{:?}", kind);
                            site_entries.push((
                                InterElabSiteKey::ContractDef(*sym),
                                key.clone(),
                                key,
                            ));
                        }
                        let fmt_checks = |checks: &[super::super::ContractCheck]| {
                            let names: Vec<&str> =
                                checks.iter().map(|c| c.name.as_str()).collect();
                            (
                                format!("{:?}", checks),
                                format!("contract check(s) [{}]", names.join(", ")),
                            )
                        };
                        for (sk, checks) in &arm_sites.contract_ascribe_sites {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((InterElabSiteKey::ContractAscribe(*sk), ck, cd));
                        }
                        for (sk, checks) in &arm_sites.contract_assign_sites {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((InterElabSiteKey::ContractAssign(*sk), ck, cd));
                        }
                        for (sk, entries) in &arm_sites.contract_compound_assign_sites {
                            let mut parts_k = Vec::with_capacity(entries.len());
                            let mut parts_d = Vec::with_capacity(entries.len());
                            for (sym, checks) in entries {
                                let (ck, cd) = fmt_checks(checks);
                                parts_k.push(format!("{:?}:{}", sym, ck));
                                parts_d.push(cd);
                            }
                            site_entries.push((
                                InterElabSiteKey::ContractCompoundAssign(*sk),
                                parts_k.join(";"),
                                format!("compound {}", parts_d.join(", ")),
                            ));
                        }
                        for (sk, checks) in &arm_sites.contract_ctor_arg_sites {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((InterElabSiteKey::ContractCtorArg(*sk), ck, cd));
                        }
                        for (sk, (cname, checks)) in &arm_sites.contract_ctor_fn_sites {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((
                                InterElabSiteKey::ContractCtorFn(*sk),
                                format!("{}:{}", cname, ck),
                                format!("constructor `{}` {}", cname, cd),
                            ));
                        }
                        for (sk, checks) in &arm_sites.contract_return_sites {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((InterElabSiteKey::ContractReturn(*sk), ck, cd));
                        }
                        for (sym, checks) in &arm_sites.contract_param_checks {
                            let (ck, cd) = fmt_checks(checks);
                            site_entries.push((InterElabSiteKey::ContractParam(*sym), ck, cd));
                        }
                        for (sk, cur_canon, cur_desc) in &site_entries {
                            if let Some((prev_canon, prev_desc, prev_idx, prev_sig)) =
                                committed_site_decisions.get(sk)
                            {
                                if prev_canon != cur_canon {
                                    conflict = Some(
                                        Syntax::error(
                                            &format!(
                                                "Conflicting static dispatch across intersection arms {} (`{}`) and {} (`{}`): arm {} uses {}, while arm {} uses {}",
                                                prev_idx,
                                                prev_sig,
                                                idx + 1,
                                                arm_sig,
                                                prev_idx,
                                                prev_desc,
                                                idx + 1,
                                                cur_desc
                                            ),
                                            &body.span,
                                        )
                                        .with_hint(
                                            "branch on the operand type with `match` or `if is-...` so each trait or contract site has a single static dispatch target",
                                        ),
                                    );
                                    break;
                                }
                            }
                        }
                    }
                    let mut arm_dec_entries: Vec<(crate::common::SpanKey, bool)> = Vec::new();
                    if conflict.is_none() {
                        for &(sk, var_id) in &self.trackers.decimal_lit_vars[dec_vars_start..] {
                            let is_float = matches!(self.prune_ty(&Ty::Var(var_id)), Ty::Float);
                            if let Some(&(prev_float, prev_idx, ref prev_sig)) =
                                committed_decimal_kinds.get(&sk)
                            {
                                if prev_float != is_float {
                                    conflict = Some(
                                        Syntax::error(
                                            &format!(
                                                "Conflicting decimal literal representation across intersection arms {} (`{}`) and {} (`{}`): arm {} compiles it as `{}`, while arm {} compiles it as `{}`",
                                                prev_idx,
                                                prev_sig,
                                                idx + 1,
                                                arm_sig,
                                                prev_idx,
                                                if prev_float { "Float" } else { "Rat" },
                                                idx + 1,
                                                if is_float { "Float" } else { "Rat" },
                                            ),
                                            &body.span,
                                        )
                                        .with_hint(
                                            "branch on the operand type so each decimal literal has a single runtime representation (`Rat` or `Float`)",
                                        ),
                                    );
                                    break;
                                }
                            }
                            if !arm_dec_entries.iter().any(|(ek, _)| *ek == sk) {
                                arm_dec_entries.push((sk, is_float));
                            }
                        }
                    }
                    if let Some(err) = conflict {
                        Err(err)
                    } else {
                        if !arm_param_remap.is_empty() {
                            for (_, dict) in arm_sites.method_sites.values_mut() {
                                self.remap_dict_expr_params(dict, &arm_param_remap, 0);
                            }
                            for (_, dict) in arm_sites.field_method_sites.values_mut() {
                                self.remap_dict_expr_params(dict, &arm_param_remap, 0);
                            }
                            for dicts in arm_sites.call_sites.values_mut() {
                                for dict in dicts {
                                    self.remap_dict_expr_params(dict, &arm_param_remap, 0);
                                }
                            }
                            for dicts in arm_sites.field_call_sites.values_mut() {
                                for dict in dicts {
                                    self.remap_dict_expr_params(dict, &arm_param_remap, 0);
                                }
                            }
                            for (k, _) in &arm_entries {
                                if let Some(mut dict) =
                                    self.traits.trait_plan.smartmatch_sites.remove(k)
                                {
                                    self.remap_dict_expr_params(&mut dict, &arm_param_remap, 0);
                                    self.traits.trait_plan.smartmatch_sites.insert(*k, dict);
                                }
                            }
                        }
                        for (sym, bounds) in arm_local_bound_syms {
                            let params = arm_sites
                                .fn_dict_params
                                .get(&sym)
                                .cloned()
                                .unwrap_or_default();
                            committed_fn_dict_params.entry(sym).or_insert((
                                params,
                                bounds,
                                idx + 1,
                                arm_sig.clone(),
                            ));
                        }
                        for (k, is_float) in arm_dec_entries {
                            committed_decimal_kinds.entry(k).or_insert((
                                is_float,
                                idx + 1,
                                arm_sig.clone(),
                            ));
                        }
                        for (k, dec) in arm_entries {
                            committed_sm_decisions
                                .entry(k)
                                .or_insert((dec, idx + 1, arm_sig.clone()));
                        }
                        for (sk, canon, desc) in site_entries {
                            committed_site_decisions.entry(sk).or_insert((
                                canon,
                                desc,
                                idx + 1,
                                arm_sig.clone(),
                            ));
                        }
                        self.merge_trait_plan_sites(arm_sites);
                        Ok(())
                    }
                }
                Err(e) => Err(e),
            };
            match arm_res {
                Ok(()) => self.commit_trail(mark),
                Err(mut err) => {
                    self.rollback_trail(mark);
                    if !err.reason().starts_with("Intersection arm ") {
                        let new_reason = format!(
                            "Intersection arm {} of {} `{}` failed: {}",
                            idx + 1,
                            total_arms,
                            arm_sig,
                            err.reason()
                        );
                        *err.reason_mut() = new_reason;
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
        let mut fail_iter = failures.into_iter();
        if let Some(mut primary) = fail_iter.next() {
            let extra: Vec<String> = fail_iter.take(3).map(|e| e.into_parts().0).collect();
            if !extra.is_empty() {
                let new_reason = format!(
                    "{}\n  ; also: {}",
                    primary.reason(),
                    extra.join("\n  ; also: ")
                );
                *primary.reason_mut() = new_reason;
            }
            Err(primary)
        } else {
            Ok(())
        }
    }

    #[inline(never)]
    fn check_expr_lambda_intersection_arm_body(
        &mut self,
        arg: &Spanned<Pattern<UniqueSymbol>>,
        body: &Spanned<SST>,
        exp_arg: &Ty,
        exp_ret: &Ty,
        exp_eff: &EffectRow,
        sm_stack_start: usize,
    ) -> Result<(), Syntax> {
        let mut bound = Vec::new();
        self.bind_pattern(arg, exp_arg, &mut bound, false)?;
        self.attach_pattern_typed_contracts(arg, &bound, exp_eff)?;
        for (sym, ty) in bound {
            let boxed = self.box_mono_ty(ty);
            self.scopes.env.insert(sym, Scheme::mono(boxed));
        }
        self.with_decl_scope_and_effects_unit_extra(
            exp_ret,
            exp_eff,
            &[exp_arg],
            &[],
            &body.span,
            |u| u.check_expr(body, exp_ret, exp_eff),
        )?;
        self.drain_active_tuple_indices(&body.span)?;
        // Drain deferred smartmatches created inside this arm
        // before inspecting `smartmatch_sites_trail`, so higher-order
        // or helper-deferred `~~` calls (e.g. `zip-with (a b -> a ~~ b)`)
        // record their concrete dispatch inside this arm's trail.
        let arm_new_sm: Vec<super::super::traits::DeferredSmartMatch> = self
            .traits
            .smartmatch_stack
            .last_mut()
            .map(|frame| frame.split_off(sm_stack_start.min(frame.len())))
            .unwrap_or_default();
        if !arm_new_sm.is_empty() {
            let mut arm_wanted = Vec::new();
            let still_pending =
                self.drain_resolved_smartmatches(arm_new_sm, &mut arm_wanted, false)?;
            if let Some(wframe) = self.traits.wanted_stack.last_mut() {
                wframe.extend(arm_wanted);
            }
            if let Some(sframe) = self.traits.smartmatch_stack.last_mut() {
                sframe.extend(still_pending);
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_expr_lambda_fn(
        &mut self,
        sl: &ScopedLambda<Spanned<SST>>,
        exp_arg: &Ty,
        exp_ret: &Ty,
        exp_eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let ScopedLambda { arg, body, .. } = sl;
        self.push_ann_scope(HashMap::new());
        let mut bound = Vec::new();
        if let Err(err) = self.bind_pattern(arg, exp_arg, &mut bound, false) {
            self.pop_ann_scope();
            return Err(err);
        }
        if let Err(err) = self.attach_pattern_typed_contracts(arg, &bound, exp_eff) {
            self.pop_ann_scope();
            return Err(err);
        }
        let mut saved = Vec::with_capacity(bound.len());
        for (sym, ty) in bound {
            let boxed = self.box_mono_ty(ty);
            saved.push((sym, self.scopes.env.insert(sym, Scheme::mono(boxed))));
        }
        let res = self.with_decl_scope_and_effects_unit_extra(
            exp_ret,
            exp_eff,
            &[exp_arg],
            &[],
            &body.span,
            |u| u.check_expr(body, exp_ret, exp_eff),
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
        self.pop_ann_scope();
        res
    }

    #[inline(never)]
    fn check_expr_record(
        &mut self,
        fields: &[(String, Spanned<SST>)],
        row: &FieldRow,
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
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
                        self.resolve_ty(exp)
                    ),
                    &v.span,
                ));
            }
        }
        for req_k in exp_fields.keys() {
            if !fields.iter().any(|(k, _)| k == req_k) {
                return Err(Syntax::error(
                    &format!("Record literal is missing required field `{}`", req_k),
                    span,
                ));
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_expr_nominal_record(
        &mut self,
        rec_name: &str,
        fields: &[(String, Spanned<SST>)],
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (expected_fields, _struct_ty, result_ty, checks, is_struct_variant) =
            self.instantiate_record_or_struct_variant(rec_name, span)?;
        if is_struct_variant {
            self.traits
                .trait_plan
                .struct_variant_ctors
                .insert(span.key());
        }
        let mark = self.begin_trail();
        if self.unify(&result_ty, exp, span).is_ok() {
            self.commit_trail(mark);
        } else {
            self.rollback_trail(mark);
        }
        self.validate_nominal_record_fields(
            rec_name,
            &expected_fields,
            fields,
            checks,
            false,
            true,
            eff,
            span,
        )?;
        self.check_subtype(&result_ty, exp, span)
    }

    #[inline(never)]
    fn check_expr_nominal_record_update(
        &mut self,
        rec_name: &str,
        base: &Spanned<SST>,
        fields: &[(String, Spanned<SST>)],
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (expected_fields, _struct_ty, result_ty, checks) =
            self.instantiate_record_def(rec_name, span)?;
        let mark = self.begin_trail();
        if self.unify(&result_ty, exp, span).is_ok() {
            self.commit_trail(mark);
        } else {
            self.rollback_trail(mark);
        }
        let pruned_res = self.prune_ty(&result_ty);
        self.check_expr(base, &pruned_res, eff)?;
        self.validate_nominal_record_fields(
            rec_name,
            &expected_fields,
            fields,
            checks,
            true,
            true,
            eff,
            span,
        )?;
        self.check_subtype(&result_ty, exp, span)
    }

    #[inline(never)]
    fn check_expr_record_update(
        &mut self,
        base: &Spanned<SST>,
        fields: &[(String, Spanned<SST>)],
        row: &FieldRow,
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        // Infer `base` before checking updated `fields` to match
        // `infer_record_update`, `check_expr_nominal_record_update`,
        // and `is_non_expansive_inner` typechecking order.
        let base_ty = self.infer(base, eff)?;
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
                        self.resolve_ty(exp)
                    ),
                    &v.span,
                ));
            }
        }
        let (base_fields, base_tail) =
            self.extract_structural_record_fields(&base_ty, &base.span)?;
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
                    &format!("Record update is missing required field `{}`", req_k),
                    span,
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
                self.unify_field_row(&FieldRow::Var(bt), &FieldRow::Empty, false, &base.span)?;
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
                span,
            )?;
        } else {
            for k in base_fields.keys() {
                if !exp_fields.contains_key(k) {
                    return Err(Syntax::error(
                        &format!(
                            "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                            self.resolve_ty(&base_ty),
                            k,
                            self.resolve_ty(exp)
                        ),
                        &base.span,
                    ));
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn check_expr_variant_label(
        &mut self,
        expr: &Spanned<SST>,
        tag: &str,
        row: &FieldRow,
        exp: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let (fields, tail) = self.flatten_field_row(row);
        if let Some(payload_exp) = fields.get(tag) {
            self.check_subtype(&Ty::Unit, payload_exp, &expr.span)
        } else if tail.is_some() {
            let actual = self.infer(expr, eff)?;
            self.check_subtype(&actual, exp, &expr.span)
        } else {
            Err(Syntax::error(
                &format!(
                    "Variant label `{}` is not permitted by `{}`",
                    tag,
                    self.resolve_ty(exp)
                ),
                &expr.span,
            ))
        }
    }

    #[inline(never)]
    fn check_expr_variant_call(
        &mut self,
        expr: &Spanned<SST>,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        row: &FieldRow,
        exp: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let SST::Base(Base::Label(_, tag)) = &fun.item else {
            unreachable!()
        };
        let (fields, tail) = self.flatten_field_row(row);
        if let Some(payload_exp) = fields.get(tag) {
            self.check_expr(arg, payload_exp, eff)
        } else if tail.is_some() {
            let actual = self.infer(expr, eff)?;
            self.check_subtype(&actual, exp, &expr.span)
        } else {
            Err(Syntax::error(
                &format!(
                    "Variant label `{}` is not permitted by `{}`",
                    tag,
                    self.resolve_ty(exp)
                ),
                &expr.span,
            ))
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_expr_named_ctor_call(
        &mut self,
        expr: &Spanned<SST>,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        adt_name: &str,
        args: &[Ty],
        exp: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let SST::Base(Base::Label(_, tag)) = &fun.item else {
            unreachable!()
        };
        let (has_live_local_ctor, lexically_matches) = match self.scopes.ctor_to_adt.get(tag) {
            Some(local_adt_name) => match self.scopes.type_defs.get(local_adt_name) {
                Some(TypeDef::Adt(adt)) if adt.constructors.contains_key(tag) => {
                    (true, self.named_types_match(&adt.qualified_name, adt_name))
                }
                _ => (false, false),
            },
            None => (false, false),
        };
        // Preserve the targeted sealed-ADT diagnostic when `tag` is an unbound
        // constructor belonging to a sealed private/opaque `adt_name`, while
        // requiring lexical scope ownership for all unsealed public ADTs so
        // unimported constructors fail consistently and shadowed constructors
        // never misattach or drop contracts.
        let is_unbound_sealed_ctor = !has_live_local_ctor
            && matches!(
                self.lookup_canonical_type_def(adt_name),
                Some(TypeDef::Adt(def)) if def.sealed && def.constructors.contains_key(tag)
            );
        if lexically_matches || is_unbound_sealed_ctor {
            if let Some(payload_exp) = self.adt_ctor_payload_ty(adt_name, args, tag, &expr.span)? {
                if let Some(local_adt_name) = self.scopes.ctor_to_adt.get(tag) {
                    if let Some(def @ TypeDef::Adt(adt)) = self.scopes.type_defs.get(local_adt_name)
                    {
                        if adt.constructors.contains_key(tag)
                            && self.named_types_match(&adt.qualified_name, adt_name)
                        {
                            Self::record_session_dep_lookup_on(
                                &mut self.scopes.session_dep_capture_stack,
                                local_adt_name,
                                def,
                            );
                            Self::record_session_ctor_dep_lookup_on(
                                &mut self.scopes.session_dep_capture_stack,
                                tag,
                                def,
                            );
                        }
                    }
                }
                if let Some(payload_te) = self.adt_ctor_payload_type_expr(tag) {
                    let mut checks = self.contract_chain_for_portable_type_expr(&payload_te, true);
                    self.sanitize_contract_checks_for_ty(&mut checks, &payload_exp);
                    if !checks.is_empty() {
                        self.add_effect_tag(eff, crate::common::EffectTag::condition(), &arg.span)?;
                        self.traits
                            .trait_plan
                            .contract_ctor_arg_sites
                            .insert(expr.span.key(), checks);
                    }
                }
                return self.check_expr(arg, &payload_exp, eff);
            }
        }
        let actual = self.infer(expr, eff)?;
        self.check_subtype(&actual, exp, &expr.span)
    }

    #[inline(never)]
    fn check_expr_record_to_map(
        &mut self,
        arg: &Spanned<SST>,
        k_exp: &Ty,
        v_exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.check_subtype(&Ty::String, k_exp, span)?;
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
                    self.attach_homogeneous(tail_rv, v_exp.clone(), &arg.span)?;
                }
                Ok(())
            }
            Ty::Named(rname, rargs) => {
                if let Some((fields, is_sealed)) =
                    self.resolve_named_record_fields(&rname, &rargs, &arg.span)?
                {
                    if is_sealed {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot convert sealed opaque record `{}` with `record-to-map` outside its defining module",
                                self.resolve_ty(&rec_ty)
                            ),
                            &arg.span,
                        ));
                    }
                    for field_ty in fields.values() {
                        self.check_subtype(field_ty, v_exp, &arg.span)?;
                    }
                    return Ok(());
                }
                self.attach_record_constraint(
                    &rec_ty,
                    RecordConstraint::homogeneous(v_exp.clone()),
                    &arg.span,
                )
            }
            _ => self.attach_record_constraint(
                &rec_ty,
                RecordConstraint::homogeneous(v_exp.clone()),
                &arg.span,
            ),
        }
    }

    #[inline(never)]
    fn check_expr_call_spine(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut spine: Vec<(&Spanned<SST>, &Span)> = vec![(arg, span)];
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
            let saved_sites = self.take_trait_plan_sites();
            let mut first_err: Option<Syntax> = None;
            if self.unify(&p_ret, exp, span).is_ok() {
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
                if all_ok && self.drain_active_tuple_indices(span).is_ok() {
                    let cand_sites = self.take_trait_plan_sites();
                    self.restore_trait_plan_sites(saved_sites);
                    self.merge_trait_plan_sites(cand_sites);
                    self.commit_trail(mark);
                    return Ok(());
                }
            }
            self.restore_trait_plan_sites(saved_sites);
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
                fallback = self.check_subtype(&p_ret, exp, span);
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
            self.check_subtype(&actual, exp, span)
        }
    }

    #[inline(never)]
    fn check_expr_type_ascribe(
        &mut self,
        inner: &Spanned<SST>,
        ty_expr: &Spanned<TypeExpr>,
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let ann_ty = self.resolve_type_expr(ty_expr)?;
        let mut checks = self.contract_chain_for_type_expr(&ty_expr.item, true);
        let prev_spans = self.trackers.pending_inter_arm_spans.take();
        if let TypeExpr::Intersection(arm_exprs) = &ty_expr.item {
            self.trackers.pending_inter_arm_spans =
                Some(arm_exprs.iter().map(|a| a.span.clone()).collect());
        }
        let check_res = self.check_expr(inner, &ann_ty, eff);
        self.trackers.pending_inter_arm_spans = prev_spans;
        check_res?;
        self.check_subtype(&ann_ty, exp, &ty_expr.span)?;
        self.sanitize_contract_checks_for_ty(&mut checks, &ann_ty);
        if !checks.is_empty() {
            self.add_effect_tag(eff, crate::common::EffectTag::condition(), &ty_expr.span)?;
            self.traits
                .trait_plan
                .contract_ascribe_sites
                .insert(span.key(), checks);
        }
        Ok(())
    }

    #[inline(never)]
    fn check_expr_union_fallback(
        &mut self,
        expr: &Spanned<SST>,
        members: &[Ty],
        exp: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        if self.limits.hybrid_backtrack_depth >= MAX_HYBRID_BACKTRACK_DEPTH {
            return Err(Syntax::error(
                "Union checking exceeded maximum backtracking depth",
                &expr.span,
            ));
        }
        self.limits.hybrid_backtrack_depth += 1;
        let mut matched = false;
        let mut budget_err: Option<Syntax> = None;
        for candidate in members {
            let mark = self.begin_trail();
            let saved_sites = self.take_trait_plan_sites();
            match self
                .check_expr(expr, candidate, eff)
                .and_then(|()| self.drain_active_tuple_indices(&expr.span))
            {
                Ok(()) => {
                    let cand_sites = self.take_trait_plan_sites();
                    self.restore_trait_plan_sites(saved_sites);
                    self.merge_trait_plan_sites(cand_sites);
                    self.commit_trail(mark);
                    matched = true;
                    break;
                }
                Err(err) => {
                    self.restore_trait_plan_sites(saved_sites);
                    self.rollback_trail(mark);
                    if err.reason().contains("exceeded") {
                        budget_err = Some(err);
                        break;
                    }
                }
            }
        }
        self.limits.hybrid_backtrack_depth -= 1;
        if let Some(err) = budget_err {
            return Err(err);
        }
        if matched {
            Ok(())
        } else {
            let actual = self.infer(expr, eff)?;
            self.check_subtype(&actual, exp, &expr.span)
        }
    }

    /// Computes a precise set-theoretic type for literals, unary `-n`,
    /// static singleton equality/inequality (`n != 0`, `s == "a"`), and
    /// boolean `not` when checking against set-theoretic annotations or
    /// calling intersection functions. Falls back to standard HM `infer`
    /// everywhere else so ordinary inference is unaffected.
    pub(in crate::compiler::unify) fn refine_expr_ty_shallow(
        &mut self,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit during expression refinement";
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            LIMIT_MSG,
            &expr.span,
        )?;
        if self.limits.infer_depth >= crate::compiler::unify::MAX_INFER_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum expression nesting depth",
                &expr.span,
            ));
        }
        self.limits.infer_depth += 1;
        let res = self.refine_expr_ty_shallow_inner(expr, eff);
        self.limits.infer_depth -= 1;
        res
    }

    fn refine_expr_ty_shallow_inner(
        &mut self,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit during expression refinement";
        match &expr.item {
            SST::Base(Base::Lit(Lit::Boolean(b))) => Ok(Ty::singleton_bool(*b)),
            SST::Base(Base::Lit(Lit::Integer(n))) => Ok(Ty::singleton_int(*n)),
            SST::Base(Base::Lit(Lit::String(s))) => {
                self.charge_ty_str_unify_steps(s.as_str(), &expr.span)?;
                Ok(Ty::singleton_str(s.as_str()))
            }
            SST::Base(Base::Lit(Lit::Keyword(k))) => {
                self.charge_ty_str_unify_steps(k.as_str(), &expr.span)?;
                Ok(Ty::singleton_keyword(k.as_str()))
            }
            SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => {
                if let SST::Base(Base::Lit(Lit::Integer(n))) = &inner.item {
                    if let Some(neg) = n.checked_neg() {
                        return Ok(Ty::singleton_int(neg));
                    }
                }
                self.infer(expr, eff)
            }
            SST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => {
                if let SST::Base(Base::Lit(Lit::Integer(n))) = &inner.item {
                    return Ok(Ty::singleton_int(*n));
                }
                self.infer(expr, eff)
            }
            SST::Base(Base::Block(stmts)) if stmts.len() == 1 => {
                self.refine_expr_ty_shallow(&stmts[0], eff)
            }
            SST::Base(Base::BinOp(op @ (BinOp::Equal | BinOp::NotEqual), left, right)) => {
                let lt = self.refine_expr_ty_shallow(left, eff)?;
                let rt = self.refine_expr_ty_shallow(right, eff)?;
                let w_lt = self.widen_singleton_or_refinement_metered(&lt, &expr.span)?;
                let w_rt = self.widen_singleton_or_refinement_metered(&rt, &expr.span)?;
                if !(self.is_top_ty(&w_lt) || self.is_top_ty(&w_rt)) {
                    self.unify(&w_lt, &w_rt, &expr.span)?;
                }
                let r_lt = self.resolve_ty_metered_subtype(&lt, &expr.span)?;
                let r_rt = self.resolve_ty_metered_subtype(&rt, &expr.span)?;
                let is_eq = matches!(op, BinOp::Equal);
                if let (Ty::Singleton(s1), Ty::Singleton(s2)) = (&r_lt, &r_rt) {
                    let eq = self.singleton_eq_metered(s1, s2, &expr.span)?;
                    let holds = if is_eq { eq } else { !eq };
                    return Ok(Ty::singleton_bool(holds));
                }
                let (may_overlap, ticks) = self.types_may_overlap_metered(&r_lt, &r_rt);
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    1usize.saturating_add(ticks),
                    LIMIT_MSG,
                    &expr.span,
                )?;
                if !may_overlap {
                    return Ok(Ty::singleton_bool(!is_eq));
                }
                Ok(Ty::Bool)
            }
            SST::Base(Base::Call(fun, arg))
                if matches!(&fun.item, SST::Base(Base::Symbol(s)) if self.scopes.prelude_not_sym == Some(*s)) =>
            {
                if let SST::Base(Base::Symbol(s)) = &fun.item {
                    self.record_session_sym_ref(*s);
                }
                let arg_ty = self.refine_expr_ty_shallow(arg, eff)?;
                let w_arg = self.widen_singleton_or_refinement_metered(&arg_ty, &arg.span)?;
                self.unify(&w_arg, &Ty::Bool, &arg.span)?;
                if let Ty::Singleton(SingletonTy::Bool(b)) = self.prune_ty_ref(&arg_ty) {
                    return Ok(Ty::singleton_bool(!*b));
                }
                Ok(Ty::Bool)
            }
            SST::Base(Base::Tuple(elems)) => {
                crate::compiler::unify::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    elems.len(),
                    LIMIT_MSG,
                    &expr.span,
                )?;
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
    pub(in crate::compiler::unify) fn apply_intersection_arrows(
        &mut self,
        arms: &[Ty],
        arg_ty: &Ty,
        call_eff: &EffectRow,
        call_span: &Span,
        arg_span: &Span,
    ) -> Result<Ty, Syntax> {
        const LIMIT_MSG: &str =
            "Type inference exceeded unification complexity limit while applying intersection function";
        #[inline]
        fn is_o1_subtype_disjoint(sub: &Ty, sup: &Ty) -> bool {
            let is_callable_scalar = |t: &Ty| {
                matches!(
                    t,
                    Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)) | Ty::Regex
                )
            };
            if (is_callable_scalar(sub) && matches!(sup, Ty::Function { .. }))
                || (matches!(sub, Ty::Function { .. }) && is_callable_scalar(sup))
            {
                return false;
            }
            let is_scalar = |t: &Ty| {
                matches!(
                    t,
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
                        | Ty::Singleton(_)
                )
            };
            let is_compound = |t: &Ty| {
                matches!(
                    t,
                    Ty::Tuple(_)
                        | Ty::List(_)
                        | Ty::Set(_)
                        | Ty::Map(_, _)
                        | Ty::Record(_)
                        | Ty::Variant(_)
                        | Ty::Function { .. }
                )
            };
            if (is_scalar(sub) && is_compound(sup)) || (is_compound(sub) && is_scalar(sup)) {
                return true;
            }
            matches!((sub, sup), (Ty::Tuple(ls), Ty::Tuple(rs)) if ls.len() != rs.len())
        }

        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1usize.saturating_add(arms.len()),
            LIMIT_MSG,
            call_span,
        )?;
        let fn_indices: Vec<usize> = arms
            .iter()
            .enumerate()
            .filter_map(|(i, arm)| {
                matches!(self.prune_ty_ref(arm), Ty::Function { .. }).then_some(i)
            })
            .collect();
        if fn_indices.is_empty() {
            return Err(Syntax::error(
                "Intersection type contains no callable function arms",
                call_span,
            ));
        }
        let resolved_arg = self.resolve_ty_metered_subtype(arg_ty, arg_span)?;

        // Resolve one arm's parameter type on demand, avoiding upfront cloning
        // of every arm's parameter and return types.
        let resolve_arm_arg = |u: &mut Self, arm: &Ty| -> Result<Ty, Syntax> {
            if let Ty::Function { arg, .. } = arm {
                return u.resolve_ty_metered_subtype(arg, arg_span);
            }
            let cost = {
                let Ty::Function { arg, .. } = u.prune_ty_ref(arm) else {
                    unreachable!();
                };
                let rem = MAX_UNIFY_STEPS.saturating_sub(u.limits.unify_steps);
                crate::compiler::unify::cost::ty_cost_capped(arg, rem.saturating_add(1))
            };
            crate::compiler::unify::cost::charge_unify_steps(
                &mut u.limits.unify_steps,
                cost,
                LIMIT_MSG,
                arg_span,
            )?;
            let arg_cloned = match u.prune_ty_ref(arm) {
                Ty::Function { arg, .. } => arg.as_ref().clone(),
                _ => unreachable!(),
            };
            u.resolve_ty_metered_subtype(&arg_cloned, arg_span)
        };
        let resolve_arm_ret = |u: &mut Self, arm: &Ty| -> Result<Ty, Syntax> {
            if let Ty::Function { ret, .. } = arm {
                return u.resolve_ty_metered_subtype(ret, call_span);
            }
            let cost = {
                let Ty::Function { ret, .. } = u.prune_ty_ref(arm) else {
                    unreachable!();
                };
                let rem = MAX_UNIFY_STEPS.saturating_sub(u.limits.unify_steps);
                crate::compiler::unify::cost::ty_cost_capped(ret, rem.saturating_add(1))
            };
            crate::compiler::unify::cost::charge_unify_steps(
                &mut u.limits.unify_steps,
                cost,
                LIMIT_MSG,
                call_span,
            )?;
            let ret_cloned = match u.prune_ty_ref(arm) {
                Ty::Function { ret, .. } => ret.as_ref().clone(),
                _ => unreachable!(),
            };
            u.resolve_ty_metered_subtype(&ret_cloned, call_span)
        };
        let clone_arm_eff = |u: &Self, arm: &Ty| -> EffectRow {
            let Ty::Function { effect, .. } = u.prune_ty_ref(arm) else {
                unreachable!();
            };
            effect.clone()
        };

        // Case 1: One or more arms contain `arg_ty` outright (`arg_ty <: arm_arg`).
        // Skip Case 1 when `arg_ty` is an unconstrained type variable so multi-arm
        // intersections do not arbitrarily specialize it to whichever arm is listed first.
        if !matches!(resolved_arg, Ty::Var(_)) {
            let case1_mark = self.begin_trail();
            let mut containing_indices: Vec<usize> = Vec::new();
            for &idx in &fn_indices {
                let head_disjoint = {
                    let Ty::Function { arg: a_arg, .. } = self.prune_ty_ref(&arms[idx]) else {
                        unreachable!();
                    };
                    is_o1_subtype_disjoint(&resolved_arg, self.prune_ty_ref(a_arg))
                };
                if head_disjoint {
                    continue;
                }
                let a_arg_res = match resolve_arm_arg(self, &arms[idx]) {
                    Ok(t) => t,
                    Err(err) => {
                        self.rollback_trail(case1_mark);
                        return Err(err);
                    }
                };
                let can_fast_sub = !self.ty_contains_named_or_var(&resolved_arg)
                    && !self.ty_contains_named_or_var(&a_arg_res)
                    && !super::subtype::ty_contains_neg(&a_arg_res)
                    && !super::subtype::ty_contains_intersection(&resolved_arg);
                let fast_contained = if can_fast_sub {
                    let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    let cap = rem.saturating_add(1);
                    let arg_cost = crate::compiler::unify::cost::ty_cost_capped(&resolved_arg, cap);
                    let arm_arg_cost = crate::compiler::unify::cost::ty_cost_capped(
                        &a_arg_res,
                        cap.saturating_sub(arg_cost),
                    );
                    if let Err(err) = crate::compiler::unify::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        arg_cost.saturating_add(arm_arg_cost),
                        LIMIT_MSG,
                        arg_span,
                    ) {
                        self.rollback_trail(case1_mark);
                        return Err(err);
                    }
                    matches!(Ty::subtract(&resolved_arg, &a_arg_res), Ty::Never)
                } else {
                    false
                };
                if fast_contained {
                    containing_indices.push(idx);
                } else {
                    let arm_mark = self.begin_trail();
                    let sub_res = self.with_silent_mismatch(|u| {
                        u.check_subtype(&resolved_arg, &a_arg_res, arg_span)
                            .and_then(|()| u.drain_active_tuple_indices(arg_span))
                    });
                    match sub_res {
                        Ok(()) => {
                            // Commit winning arm unification bindings (e.g. `?a := Int`
                            // when matching `Option Int` against `Option ?a -> ?a`).
                            self.commit_trail(arm_mark);
                            containing_indices.push(idx);
                        }
                        Err(err) => {
                            self.rollback_trail(arm_mark);
                            if err.reason().contains("exceeded") {
                                self.rollback_trail(case1_mark);
                                return Err(err);
                            }
                        }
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
                    let eff = clone_arm_eff(self, &arms[idx]);
                    let mark = self.begin_trail();
                    match self.check_effect_subtype(&eff, call_eff, call_span) {
                        Ok(()) => {
                            self.commit_trail(mark);
                            eff_ok = true;
                            break;
                        }
                        Err(err) => {
                            self.rollback_trail(mark);
                            if err.reason().contains("exceeded") {
                                self.rollback_trail(case1_mark);
                                return Err(err);
                            }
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
                let mut containing_rets = Vec::with_capacity(containing_indices.len());
                for &idx in &containing_indices {
                    containing_rets.push(resolve_arm_ret(self, &arms[idx])?);
                }
                return Ok(Ty::intersection(containing_rets));
            }
            self.rollback_trail(case1_mark);
        }

        // Case 2: `arg_ty` splits across multiple arms (e.g. `String` across
        // `"a"` and `String & not "a"`, or `Option Int | Result Int String`
        // across polymorphic `Option ?a` and `Result ?a ?e`). Verify full domain
        // coverage first and preserve polymorphic domain bindings on success.
        let mut resolved_arm_args = Vec::with_capacity(fn_indices.len());
        for &idx in &fn_indices {
            resolved_arm_args.push(resolve_arm_arg(self, &arms[idx])?);
        }
        let total_domain = Ty::union(resolved_arm_args);
        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let cap = rem.saturating_add(1);
        let arg_cost = crate::compiler::unify::cost::ty_cost_capped(&resolved_arg, cap);
        let dom_cost = crate::compiler::unify::cost::ty_cost_capped(
            &total_domain,
            cap.saturating_sub(arg_cost),
        );
        crate::compiler::unify::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            arg_cost.saturating_add(dom_cost),
            LIMIT_MSG,
            arg_span,
        )?;
        let safe_raw_sub = !self.ty_contains_named_or_var(&resolved_arg)
            && !self.ty_contains_named_or_var(&total_domain);
        let uncovered = if safe_raw_sub {
            Ty::subtract(&resolved_arg, &total_domain)
        } else {
            resolved_arg.clone()
        };
        if safe_raw_sub && matches!(uncovered, Ty::Never) {
            if super::subtype::ty_contains_neg(&total_domain)
                || super::subtype::ty_contains_intersection(&resolved_arg)
            {
                self.note_effect_escape_payload(arg_ty);
                self.note_ty_escape_sink_vars(arg_ty, arg_span)?;
            }
        } else {
            let mark = self.begin_trail();
            let sub_res = self.check_subtype(&resolved_arg, &total_domain, arg_span);
            match sub_res {
                Ok(()) => {
                    self.commit_trail(mark);
                }
                Err(err) => {
                    self.rollback_trail(mark);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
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
        }

        let resolved_arg = self.resolve_ty_metered_subtype(arg_ty, arg_span)?;
        let mut overlap_rets: Vec<Ty> = Vec::new();
        for &idx in &fn_indices {
            let a_arg_res = resolve_arm_arg(self, &arms[idx])?;
            let (may_overlap, ticks) = self.types_may_overlap_metered(&resolved_arg, &a_arg_res);
            crate::compiler::unify::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                1usize.saturating_add(ticks),
                LIMIT_MSG,
                arg_span,
            )?;
            if may_overlap {
                let a_eff = clone_arm_eff(self, &arms[idx]);
                self.check_effect_subtype(&a_eff, call_eff, call_span)?;
                overlap_rets.push(resolve_arm_ret(self, &arms[idx])?);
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
    pub(in crate::compiler::unify) fn adt_ctor_payload_ty(
        &mut self,
        adt_name: &str,
        args: &[Ty],
        ctor: &str,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        let (payload_expr, canon_dep) = match self.lookup_canonical_type_def(adt_name) {
            Some(TypeDef::Adt(def)) => {
                if def.sealed {
                    let kind = if def.is_opaque { "opaque" } else { "private" };
                    return Err(Syntax::error(
                        &format!(
                            "Cannot construct or pattern-match {} type `{}` outside its defining module",
                            kind, def.name
                        ),
                        span,
                    ));
                }
                let Some(payload_opt) = def.constructors.get(ctor) else {
                    return Ok(None);
                };
                if def.param_count != args.len() {
                    return Ok(None);
                }
                let canon_dep = (!self.scopes.session_dep_capture_stack.is_empty()
                    && def
                        .qualified_name
                        .contains(crate::common::NOMINAL_PROVENANCE_SEP))
                .then(|| (def.qualified_name.clone(), def.is_opaque && def.sealed));
                match payload_opt {
                    Some(expr) => (Some(expr.clone()), canon_dep),
                    None => (None, canon_dep),
                }
            }
            _ => return Ok(None),
        };
        if let Some((qname, sealed)) = canon_dep {
            Self::record_session_canonical_dep_qname_on(
                &mut self.scopes.session_dep_capture_stack,
                &qname,
                sealed,
            );
        }
        match payload_expr {
            Some(expr) => self
                .resolve_portable_type_expr(&expr, args, None, span)
                .map(Some),
            None => Ok(Some(Ty::Unit)),
        }
    }
}

#[cfg(test)]
mod w12a_check_tests {
    use super::*;
    use crate::common::{Source, Span, Spanned};
    use crate::compiler::hoist::HoistMeta;

    #[test]
    fn w12a_refine_expr_ty_shallow_meters_strings_equality_and_depth() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // 1. Long string literal charges str_cost and fails closed near MAX_UNIFY_STEPS.
        let long_a = "x".repeat(64 * 120);
        let str_expr = Spanned::new(
            SST::Base(Base::Lit(Lit::String(long_a.clone()))),
            span.clone(),
        );
        let mut u = Unifier::new(&meta);
        let before = u.limits.unify_steps;
        let ty = u
            .refine_expr_ty_shallow(&str_expr, &EffectRow::Empty)
            .expect("long string literal within budget must succeed");
        assert_eq!(ty, Ty::singleton_str(long_a.as_str()));
        assert!(
            u.limits.unify_steps - before >= 120,
            "refine_expr_ty_shallow must charge str_cost for long string literal"
        );

        let mut u_near = Unifier::new(&meta);
        u_near.limits.unify_steps = MAX_UNIFY_STEPS - 10;
        let err = u_near
            .refine_expr_ty_shallow(&str_expr, &EffectRow::Empty)
            .expect_err("long string literal near MAX_UNIFY_STEPS must fail closed");
        assert!(err.reason().contains("complexity limit"));

        // 2. Equality comparison on long string singletons refines to exact bool and meters cost.
        let eq_expr = Spanned::new(
            SST::Base(Base::BinOp(
                BinOp::Equal,
                Box::new(str_expr.clone()),
                Box::new(Spanned::new(
                    SST::Base(Base::Lit(Lit::String(long_a))),
                    span.clone(),
                )),
            )),
            span.clone(),
        );
        let mut u_eq = Unifier::new(&meta);
        let before_eq = u_eq.limits.unify_steps;
        let eq_ty = u_eq
            .refine_expr_ty_shallow(&eq_expr, &EffectRow::Empty)
            .expect("singleton equality within budget must succeed");
        assert_eq!(eq_ty, Ty::singleton_bool(true));
        assert!(
            u_eq.limits.unify_steps - before_eq >= 300,
            "singleton equality must meter both literals and comparison"
        );

        // 3. Respects MAX_INFER_DEPTH cleanly.
        let mut u_depth = Unifier::new(&meta);
        u_depth.limits.infer_depth = crate::compiler::unify::MAX_INFER_DEPTH;
        let depth_err = u_depth
            .refine_expr_ty_shallow(&str_expr, &EffectRow::Empty)
            .expect_err("refine_expr_ty_shallow at MAX_INFER_DEPTH must fail closed");
        assert!(depth_err.reason().contains("depth"));
    }

    #[test]
    fn w12a_apply_intersection_arrows_meters_and_propagates_budget_errors() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // Build an intersection with a large compound arm and a small scalar arm.
        let inner = Ty::Tuple(vec![Ty::Int; 16]);
        let big_tup = Ty::Tuple(vec![inner.clone(), inner.clone(), inner.clone(), inner]);
        let arms = vec![
            Ty::Function {
                arg: Box::new(big_tup.clone()),
                ret: Box::new(Ty::String),
                effect: EffectRow::Empty,
            },
            Ty::Function {
                arg: Box::new(Ty::singleton_int(0)),
                ret: Box::new(Ty::Bool),
                effect: EffectRow::Empty,
            },
        ];

        // 1. Applying scalar `0` skips the disjoint compound arm in O(1) and returns `Bool`.
        let mut u_fast = Unifier::new(&meta);
        let before_fast = u_fast.limits.unify_steps;
        let ret_fast = u_fast
            .apply_intersection_arrows(
                &arms,
                &Ty::singleton_int(0),
                &EffectRow::Empty,
                &span,
                &span,
            )
            .expect("scalar application against intersection must succeed");
        assert_eq!(ret_fast, Ty::Bool);
        assert!(
            u_fast.limits.unify_steps - before_fast < 40,
            "disjoint compound arm must be skipped without full traversal, got {}",
            u_fast.limits.unify_steps - before_fast
        );

        // 2. Applying the large compound argument meters traversal and propagates
        //    budget exhaustion rather than swallowing it inside speculative Case 1 trails.
        let mut u_big = Unifier::new(&meta);
        let before_big = u_big.limits.unify_steps;
        let ret_big = u_big
            .apply_intersection_arrows(&arms, &big_tup, &EffectRow::Empty, &span, &span)
            .expect("compound application within budget must succeed");
        assert_eq!(ret_big, Ty::String);
        assert!(
            u_big.limits.unify_steps - before_big >= 100,
            "compound arm application must meter argument resolution and subtyping"
        );

        let mut u_near = Unifier::new(&meta);
        u_near.limits.unify_steps = MAX_UNIFY_STEPS - 20;
        let err = u_near
            .apply_intersection_arrows(&arms, &big_tup, &EffectRow::Empty, &span, &span)
            .expect_err("apply_intersection_arrows near MAX_UNIFY_STEPS must propagate budget error");
        assert!(
            err.reason().contains("exceeded"),
            "budget exhaustion must not be swallowed into domain mismatch, got: {}",
            err.reason()
        );
    }

    #[test]
    fn w12a_apply_intersection_arrows_preserves_callable_keyword_precision() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // `((Map[Keyword, Int] -> Option[Int]) -> String) & (Keyword -> Int can IO)`:
        // `:a` (and `Keyword`) is a subtype of `Map[Keyword, Int] -> Option[Int]`
        // via callable-keyword subtyping, so calling this intersection in a pure
        // context must NOT skip the pure function-parameter arm as O(1) disjoint.
        for kw_arg in [Ty::singleton_keyword("a"), Ty::Keyword] {
            let mut u = Unifier::new(&meta);
            let opt_int = u.option_ty(Ty::Int);
            let callable_kw_param = Ty::Function {
                arg: Box::new(Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Int))),
                ret: Box::new(opt_int),
                effect: EffectRow::Empty,
            };
            let io_eff = EffectRow::Extend {
                tag: crate::common::EffectTag::user(100, "IO"),
                tail: Box::new(EffectRow::Empty),
            };
            let arms = vec![
                Ty::Function {
                    arg: Box::new(callable_kw_param),
                    ret: Box::new(Ty::String),
                    effect: EffectRow::Empty,
                },
                Ty::Function {
                    arg: Box::new(Ty::Keyword),
                    ret: Box::new(Ty::Int),
                    effect: io_eff,
                },
            ];
            let ret = u
                .apply_intersection_arrows(&arms, &kw_arg, &EffectRow::Empty, &span, &span)
                .expect("callable keyword arm must satisfy pure intersection call");
            assert!(
                matches!(ret, Ty::Never | Ty::Intersection(_) | Ty::String),
                "unexpected return type for callable keyword intersection: {}",
                ret
            );
        }

        // End-to-end check with prelude `Option`: calling an intersection
        // `((Map[Keyword, Int] -> Option[Int]) -> String) & (Keyword -> Int can IO)`
        // with `:a` in a pure function must select the pure callable-keyword arm.
        let src_kk = Source::source(
            "effect IO\n\
             call-pure :: (((Map[Keyword, Int] -> Option[Int]) -> String) & (Keyword -> Int can IO)) -> String can ()\n\
             call-pure = f -> f :a\n\
             call-pure",
        );
        crate::typecheck_with_prelude(src_kk)
            .expect("pure call to intersection with callable keyword `:a` must typecheck");
    }
}
