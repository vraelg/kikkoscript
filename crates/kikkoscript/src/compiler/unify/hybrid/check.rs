use crate::{
    common::{
        Builtin,
        Lit,
        Span, Spanned,
        EffectRow, FieldRow, RecordConstraint, RowVarId, Scheme, SingletonTy, Ty,
    },
    compat::*,
    compiler::{
        syntax::{Note, Syntax},
        unify::{
            InterBoundKey, IntersectionArmCtx, RowVarState, TypeDef, Unifier,
            MAX_HYBRID_BACKTRACK_DEPTH, MAX_HYBRID_CHECK_DEPTH, MAX_UNIFY_STEPS,
        },
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, Pattern, ScopedLambda, TypeExpr, UnaryOp, SST},
    },
};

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
    RecordDefault(crate::common::SpanKey),
    Eq(crate::common::SpanKey),
}

const MAX_ARM_SIG_RESOLVE_NODES: usize = 256;
const MAX_ARM_SIG_BYTES: usize = 256;

type CommittedFnDictEntry = (Vec<UniqueSymbol>, Vec<InterBoundKey>, usize, Arc<str>);

fn inter_bound_keys(bounds: &[crate::common::TraitBound]) -> Vec<InterBoundKey> {
    bounds
        .iter()
        .map(|b| {
            (
                b.trait_name.clone(),
                b.eq_sig_filter,
                b.ty_vars.len(),
                b.eff_var.is_some(),
            )
        })
        .collect()
}

#[derive(Default)]
struct InterElabConsistency {
    committed_sm_decisions: HashMap<crate::common::SpanKey, (Option<String>, usize, Arc<str>)>,
    committed_site_decisions: HashMap<InterElabSiteKey, (String, String, usize, Arc<str>)>,
    committed_fn_dict_params: HashMap<UniqueSymbol, CommittedFnDictEntry>,
    committed_decimal_kinds: HashMap<crate::common::SpanKey, (bool, usize, Arc<str>)>,
}

impl Unifier {
    fn truncate_arm_sig(mut s: String) -> Arc<str> {
        if s.len() > MAX_ARM_SIG_BYTES {
            let mut end = MAX_ARM_SIG_BYTES;
            while end > 0 && !s.is_char_boundary(end) {
                end -= 1;
            }
            s.truncate(end);
            s.push_str("...");
        }
        Arc::from(s)
    }

    fn format_bounded_arm_sig_ty(&self, ty: &Ty) -> Arc<str> {
        let mut budget = MAX_ARM_SIG_RESOLVE_NODES;
        let resolved = self.resolve_ty_bounded(ty, &mut budget);
        Self::truncate_arm_sig(format!("{}", resolved))
    }

    fn format_bounded_arm_sig_arrow(&self, dom: &Ty, ret: &Ty) -> Arc<str> {
        let mut dom_budget = MAX_ARM_SIG_RESOLVE_NODES / 2;
        let resolved_dom = self.resolve_ty_bounded(dom, &mut dom_budget);
        let mut ret_budget = MAX_ARM_SIG_RESOLVE_NODES / 2;
        let resolved_ret = self.resolve_ty_bounded(ret, &mut ret_budget);
        Self::truncate_arm_sig(format!("{} -> {}", resolved_dom, resolved_ret))
    }
    /// Extracts per-arm source spans from an intersection annotation (peeling
    /// `Constrained` and any factored leading pure function arrows so stacked
    /// curried signatures report the exact violated signature line).
    pub(in crate::compiler::unify) fn extract_inter_arm_spans(
        ty: &TypeExpr,
    ) -> Option<Vec<Span>> {
        let mut cur = ty.peel_constrained();
        loop {
            match cur {
                TypeExpr::Intersection(arm_exprs) => {
                    return Some(arm_exprs.iter().map(|a| a.span.clone()).collect());
                }
                TypeExpr::Function { ret, .. } => {
                    cur = ret.item.peel_constrained();
                }
                _ => return None,
            }
        }
    }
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
                self.check_expr_nominal_record(rec_name, fields, false, &exp, eff, &expr.span)
            }
            (
                SST::Base(Base::NominalRecordDefaults(rec_name, fields)),
                Ty::Record(_) | Ty::Named(_, _),
            ) => self.check_expr_nominal_record(rec_name, fields, true, &exp, eff, &expr.span),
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
                    | Base::NominalRecordDefaults(_, _)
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
    #[allow(clippy::too_many_arguments)]
    fn verify_and_commit_inter_arm_sites(
        &mut self,
        consistency: &mut InterElabConsistency,
        idx: usize,
        arm_sig: &Arc<str>,
        err_span: &Span,
        dec_vars_start: usize,
        sm_trail_start: usize,
        sm_stack_start: usize,
        arm_local_bound_syms: Vec<(UniqueSymbol, Vec<InterBoundKey>)>,
        mut arm_sites: Box<super::super::TraitPlanSitesSnapshot>,
    ) -> Result<(), Syntax> {
        let mut conflict: Option<Syntax> = None;
        let mut arm_param_canon: HashMap<UniqueSymbol, (UniqueSymbol, usize)> = HashMap::new();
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
                consistency.committed_fn_dict_params.get(sym)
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
                            err_span,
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
                    consistency.committed_sm_decisions.get(&k)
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
                                err_span,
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
                let (dk, dd) = self.dict_expr_dispatch_key_canon(dict, &arm_param_canon);
                site_entries.push((
                    InterElabSiteKey::Method(*sk, *sym),
                    format!("method:{}:{}", mname, dk),
                    format!("trait method `{}` ({})", mname, dd),
                ));
            }
            for (sk, (mname, dict)) in &arm_sites.field_method_sites {
                let (dk, dd) = self.dict_expr_dispatch_key_canon(dict, &arm_param_canon);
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
                let mnames: Vec<&str> = info.method_syms.iter().map(|(n, _)| n.as_str()).collect();
                let key = format!("impl:{}:{}", info.param_syms.len(), mnames.join(","));
                site_entries.push((InterElabSiteKey::ImplInfo(*sym), key.clone(), key));
            }
            for (sym, kind) in &arm_sites.contract_defs {
                let key = format!("cdef:{:?}", kind);
                site_entries.push((InterElabSiteKey::ContractDef(*sym), key.clone(), key));
            }
            let fmt_checks = |checks: &[super::super::ContractCheck]| {
                let names: Vec<&str> = checks.iter().map(|c| c.name.as_str()).collect();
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
            for (sk, defaults) in &arm_sites.record_default_sites {
                site_entries.push((
                    InterElabSiteKey::RecordDefault(*sk),
                    format!("rdef:{:?}", defaults),
                    "record default fill".to_string(),
                ));
            }
            for (sk, dict) in &arm_sites.eq_sites {
                let (dk, dd) = self.dict_expr_dispatch_key_canon(dict, &arm_param_canon);
                site_entries.push((
                    InterElabSiteKey::Eq(*sk),
                    format!("eq:{}", dk),
                    format!("equality `==`/`!=` ({})", dd),
                ));
            }
            for (sk, cur_canon, cur_desc) in &site_entries {
                if let Some((prev_canon, prev_desc, prev_idx, prev_sig)) =
                    consistency.committed_site_decisions.get(sk)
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
                                err_span,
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
                    consistency.committed_decimal_kinds.get(&sk)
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
                                err_span,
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
            return Err(err);
        }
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
            for dict in arm_sites.eq_sites.values_mut() {
                self.remap_dict_expr_params(dict, &arm_param_remap, 0);
            }
            for (k, _) in &arm_entries {
                if let Some(mut dict) = self.traits.trait_plan.smartmatch_sites.remove(k) {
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
            consistency.committed_fn_dict_params.entry(sym).or_insert((
                params,
                bounds,
                idx + 1,
                Arc::clone(arm_sig),
            ));
        }
        for (k, is_float) in arm_dec_entries {
            consistency.committed_decimal_kinds.entry(k).or_insert((
                is_float,
                idx + 1,
                Arc::clone(arm_sig),
            ));
        }
        for (k, dec) in arm_entries {
            consistency.committed_sm_decisions.entry(k).or_insert((
                dec,
                idx + 1,
                Arc::clone(arm_sig),
            ));
        }
        for (sk, canon, desc) in site_entries {
            consistency.committed_site_decisions.entry(sk).or_insert((
                canon,
                desc,
                idx + 1,
                Arc::clone(arm_sig),
            ));
        }
        self.merge_trait_plan_sites(arm_sites);
        Ok(())
    }

    fn collect_inter_arm_bound_syms(
        &self,
        env_trail_len: usize,
        nested_arm_bounds: Vec<(UniqueSymbol, Vec<InterBoundKey>)>,
        arm_sites: &super::super::TraitPlanSitesSnapshot,
        err_span: &Span,
    ) -> Result<Vec<(UniqueSymbol, Vec<InterBoundKey>)>, Syntax> {
        let newly_bound = self.scopes.env.newly_inserted_keys_since(env_trail_len);
        let mut out: Vec<(UniqueSymbol, Vec<InterBoundKey>)> = Vec::with_capacity(
            newly_bound
                .len()
                .saturating_add(nested_arm_bounds.len())
                .saturating_add(arm_sites.fn_dict_params.len()),
        );
        let mut idx_by_sym: HashMap<UniqueSymbol, usize> = HashMap::new();
        for k in newly_bound {
            if let Some(sch) = self.scopes.env.get(&k) {
                let pos = out.len();
                out.push((k, inter_bound_keys(&sch.trait_bounds)));
                idx_by_sym.insert(k, pos);
            }
        }
        for (sym, bounds) in nested_arm_bounds {
            if let Some(&pos) = idx_by_sym.get(&sym) {
                if out[pos].1 != bounds {
                    let bname = self
                        .scopes
                        .symbol_names
                        .get(&sym)
                        .map(|s| s.as_str())
                        .unwrap_or("<local>");
                    return Err(Syntax::error(
                        &format!(
                            "Conflicting trait dictionary parameters for local binding `{}` across nested intersection arms: `{:?}` vs `{:?}`",
                            bname, out[pos].1, bounds
                        ),
                        err_span,
                    ));
                }
            } else {
                let pos = out.len();
                out.push((sym, bounds));
                idx_by_sym.insert(sym, pos);
            }
        }
        for &sym in arm_sites.fn_dict_params.keys() {
            if idx_by_sym.contains_key(&sym) {
                continue;
            }
            if let Some(sch) = self.scopes.env.get(&sym) {
                out.push((sym, inter_bound_keys(&sch.trait_bounds)));
            } else {
                let bname = self
                    .scopes
                    .symbol_names
                    .get(&sym)
                    .map(|s| s.as_str())
                    .unwrap_or("<local>");
                return Err(Syntax::error(
                    &format!(
                        "Conflicting trait dictionary parameters for local binding `{}`: missing trait-bound metadata after inner intersection rollback",
                        bname
                    ),
                    err_span,
                ));
            }
        }
        Ok(out)
    }

    fn propagate_inter_bound_syms_to_parent(&mut self, consistency: InterElabConsistency) {
        if let Some(parent_frame) = self.trackers.inter_arm_bound_syms_stack.last_mut() {
            for (sym, (_params, bounds, _, _)) in consistency.committed_fn_dict_params {
                parent_frame.push((sym, bounds));
            }
        }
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
        let mut consistency = InterElabConsistency::default();
        for (idx, arm) in arms.iter().enumerate() {
            let Ty::Function {
                arg: exp_arg,
                ret: exp_ret,
                effect: exp_eff,
            } = self.prune_ty(arm)
            else {
                unreachable!()
            };
            let arm_sig = self.format_bounded_arm_sig_ty(arm);
            let arm_span = arm_spans.as_ref().and_then(|v| v.get(idx)).cloned();
            let active_input = self.box_mono_ty(self.prune_ty(&exp_arg));
            let prev_ctx = self.trackers.intersection_arm_ctx.replace(IntersectionArmCtx {
                arm_index: idx + 1,
                total_arms,
                arm_sig: Arc::clone(&arm_sig),
                arm_span: arm_span.clone(),
                param_name: param_name.clone(),
                active_input: Some(active_input),
                catchall_pat_span: None,
            });
            let dec_vars_start = self.trackers.decimal_lit_vars.len();
            let sm_trail_start = self.traits.smartmatch_sites_trail.len();
            let sm_stack_start = self.traits.smartmatch_stack.last().map_or(0, Vec::len);
            let wanted_start = self.traits.wanted_stack.last().map_or(0, Vec::len);
            let mark = self.begin_trail();
            self.trackers.inter_arm_bound_syms_stack.push(Vec::new());
            let saved_sites = self.take_trait_plan_sites();
            self.push_ann_scope(HashMap::new());
            let arm_res = self.check_expr_lambda_intersection_arm_body(
                arg,
                body,
                &exp_arg,
                &exp_ret,
                &exp_eff,
                sm_stack_start,
                wanted_start,
            );
            let nested_arm_bounds = self
                .trackers
                .inter_arm_bound_syms_stack
                .pop()
                .unwrap_or_default();
            let arm_sites = self.take_trait_plan_sites();
            let arm_bound_res = if arm_res.is_ok() {
                self.collect_inter_arm_bound_syms(
                    mark.env_trail_len,
                    nested_arm_bounds,
                    &arm_sites,
                    &body.span,
                )
            } else {
                Ok(Vec::new())
            };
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
            let arm_res = arm_res.and_then(|()| {
                let arm_local_bound_syms = arm_bound_res?;
                self.verify_and_commit_inter_arm_sites(
                    &mut consistency,
                    idx,
                    &arm_sig,
                    &body.span,
                    dec_vars_start,
                    sm_trail_start,
                    sm_stack_start,
                    arm_local_bound_syms,
                    arm_sites,
                )
            });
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
            self.propagate_inter_bound_syms_to_parent(consistency);
            Ok(())
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_expr_lambda_intersection_arm_body(
        &mut self,
        arg: &Spanned<Pattern<UniqueSymbol>>,
        body: &Spanned<SST>,
        exp_arg: &Ty,
        exp_ret: &Ty,
        exp_eff: &EffectRow,
        sm_stack_start: usize,
        wanted_start: usize,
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
        // Drain deferred tuple indices, smartmatches, and multi-parameter wanted
        // constraints created inside this arm in a `unify_steps`-metered
        // fixed-point loop before inspecting `smartmatch_sites_trail`, so
        // higher-order or helper-deferred `~~` calls record their concrete
        // dispatch inside this arm's trail.
        let mut arm_new_sm: Vec<super::super::traits::DeferredSmartMatch> = self
            .traits
            .smartmatch_stack
            .last_mut()
            .map(|frame| frame.split_off(sm_stack_start.min(frame.len())))
            .unwrap_or_default();
        let mut arm_wanted = Vec::new();
        let drain_res: Result<(), Syntax> = (|| {
            loop {
                let ti_changed = self.drain_active_tuple_indices_progress(&body.span)?;
                let sm_changed = if !arm_new_sm.is_empty() {
                    let (still_pending, changed) = self.drain_resolved_smartmatches_progress(
                        core::mem::take(&mut arm_new_sm),
                        &mut arm_wanted,
                        false,
                    )?;
                    arm_new_sm = still_pending;
                    changed
                } else {
                    false
                };
                let wanted_changed = self.improve_wanted_slice_progress(&arm_wanted)?;
                let mut arm_stack_wanted_changed = false;
                if let Some(top_idx) = self.traits.wanted_stack.len().checked_sub(1) {
                    let start = wanted_start.min(self.traits.wanted_stack[top_idx].len());
                    if start < self.traits.wanted_stack[top_idx].len() {
                        let frame_w = core::mem::take(&mut self.traits.wanted_stack[top_idx]);
                        let imp_res = self.improve_wanted_slice_progress(&frame_w[start..]);
                        let extra =
                            core::mem::replace(&mut self.traits.wanted_stack[top_idx], frame_w);
                        self.traits.wanted_stack[top_idx].extend(extra);
                        if imp_res? {
                            arm_stack_wanted_changed = true;
                        }
                    }
                }
                let any_changed =
                    ti_changed || sm_changed || wanted_changed || arm_stack_wanted_changed;
                if !any_changed {
                    break;
                }
                super::super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    1,
                    "Type inference exceeded unification complexity limit while resolving smartmatches",
                    &body.span,
                )?;
            }
            Ok(())
        })();
        if !arm_wanted.is_empty() {
            if let Some(wframe) = self.traits.wanted_stack.last_mut() {
                wframe.extend(arm_wanted);
            } else {
                self.traits.wanted_stack.push(arm_wanted);
            }
        }
        if let Some(sframe) = self.traits.smartmatch_stack.last_mut() {
            sframe.extend(arm_new_sm);
        }
        drain_res?;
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
        fill_defaults: bool,
        exp: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (expected_fields, _struct_ty, result_ty, checks, is_struct_variant) =
            self.instantiate_record_or_struct_variant(rec_name, span)?;
        if is_struct_variant && !fill_defaults {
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
            fill_defaults,
            is_struct_variant,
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
            false,
            false,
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
        self.trackers.pending_inter_arm_spans = Self::extract_inter_arm_spans(&ty_expr.item);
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
                let eq_dispatch = self.check_eq_binop(&lt, &rt, &expr.span, true)?;
                if !matches!(eq_dispatch, super::super::DictExpr::CanonicalEq) {
                    return Ok(Ty::Bool);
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
        let (payload_cost, has_payload, canon_dep) = match self.lookup_canonical_type_def(adt_name)
        {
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
                    Some(expr) => {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let cost = super::super::cost::portable_type_expr_cost_capped(
                            expr,
                            rem.saturating_add(1),
                        );
                        (cost, true, canon_dep)
                    }
                    None => (0, false, canon_dep),
                }
            }
            _ => return Ok(None),
        };
        if has_payload {
            super::super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                payload_cost,
                "Type inference exceeded unification complexity limit while resolving ADT constructor payload",
                span,
            )?;
        }
        let payload_expr = if has_payload {
            match self.lookup_canonical_type_def(adt_name) {
                Some(TypeDef::Adt(def)) => def.constructors.get(ctor).and_then(Clone::clone),
                _ => None,
            }
        } else {
            None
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

    /// Synthesizes a Castagna function intersection type from a `name :: <&>`
    /// multi-dispatch definition whose clauses were lowered to uniform
    /// `Lambda(__arg0, ... Match(scrutinee, arms))`.
    #[inline(never)]
    pub(in crate::compiler::unify) fn synthesize_infer_intersection_ty(
        &mut self,
        infer_ann: &Spanned<TypeExpr>,
        expr: &Spanned<SST>,
    ) -> Result<Ty, Syntax> {
        let mut param_syms: Vec<UniqueSymbol> = Vec::new();
        let mut cur = expr;
        while let SST::ScopedLambda(sl) = &cur.item {
            let Pattern::Symbol(psym) = sl.arg.item else {
                return Err(Syntax::error(
                    "`<&>` requires one or more pattern-matching function equations",
                    &infer_ann.span,
                ));
            };
            param_syms.push(psym);
            cur = &sl.body;
        }
        let arity = param_syms.len();
        if arity == 0 {
            return Err(Syntax::error(
                "`<&>` requires one or more pattern-matching function equations",
                &infer_ann.span,
            ));
        }
        let SST::Base(Base::Match(scrutinee, arms)) = &cur.item else {
            return Err(Syntax::error(
                "`<&>` requires one or more pattern-matching function equations",
                &infer_ann.span,
            ));
        };
        if arms.is_empty() {
            return Err(Syntax::error(
                "`<&>` requires at least one pattern-matching equation",
                &infer_ann.span,
            ));
        }
        let scrutinee_ok = if arity == 1 {
            matches!(&scrutinee.item, SST::Base(Base::Symbol(s)) if *s == param_syms[0])
        } else {
            matches!(
                &scrutinee.item,
                SST::Base(Base::Tuple(items))
                    if items.len() == arity
                        && items.iter().zip(param_syms.iter()).all(|(it, ps)| {
                            matches!(&it.item, SST::Base(Base::Symbol(s)) if s == ps)
                        })
            )
        };
        if !scrutinee_ok {
            return Err(Syntax::error(
                "`<&>` requires pattern-matching function equations",
                &infer_ann.span,
            ));
        }

        const MAX_SYNTH_INTER_ARMS: usize = 256;
        if arms.len() > MAX_SYNTH_INTER_ARMS {
            return Err(Syntax::error(
                &format!(
                    "Synthesized `<&>` intersection exceeded maximum arm count ({}); simplify the equation domains or write explicit stacked `name :: ...` signatures",
                    MAX_SYNTH_INTER_ARMS
                ),
                &arms[MAX_SYNTH_INTER_ARMS].pattern.span,
            ));
        }

        let outer_level = self.arena.level.saturating_sub(1);
        let mut covered_doms: Vec<Ty> = Vec::with_capacity(arms.len());
        let mut synth_arms: Vec<Ty> = Vec::with_capacity(arms.len());
        let mut consistency = InterElabConsistency::default();

        for (idx, arm) in arms.iter().enumerate() {
            if let Some(ref guard) = arm.guard {
                return Err(Syntax::error(
                    "Pattern guards (`if ...`) are not supported under `<&>` because guards cannot be statically narrowed; use stacked `name :: ...` overload signatures with `match` instead",
                    &guard.span,
                ));
            }
            if !self.scopes.session_dep_capture_stack.is_empty() {
                self.record_session_pattern_deps(&arm.pattern.item);
            }

            let dec_vars_start = self.trackers.decimal_lit_vars.len();
            let sm_trail_start = self.traits.smartmatch_sites_trail.len();
            let sm_stack_start = self.traits.smartmatch_stack.last().map_or(0, Vec::len);
            let wanted_start = self.traits.wanted_stack.last().map_or(0, Vec::len);
            let mark = self.begin_trail();
            self.trackers.inter_arm_bound_syms_stack.push(Vec::new());
            let saved_sites = self.take_trait_plan_sites();
            self.push_ann_scope(HashMap::new());

            let arm_outcome: Result<(Ty, Ty, Ty, EffectRow), Syntax> = (|| {
                let raw_dom = self.derive_infer_inter_pattern_dom(&arm.pattern, 0)?;
                let mut eff_dom = raw_dom.clone();
                for prev_dom in &covered_doms {
                    let (may_overlap, steps) = self.types_may_overlap_metered(&eff_dom, prev_dom);
                    self.limits.unify_steps = self.limits.unify_steps.saturating_add(steps);
                    if self.limits.unify_steps > MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                            &arm.pattern.span,
                        ));
                    }
                    if !may_overlap {
                        continue;
                    }
                    eff_dom = Ty::subtract(&eff_dom, prev_dom);
                    self.charge_ty_nodes(&eff_dom, &arm.pattern.span)?;
                    if matches!(self.prune_ty_ref(&eff_dom), Ty::Never) {
                        break;
                    }
                }
                self.charge_ty_nodes(&eff_dom, &arm.pattern.span)?;
                if matches!(self.prune_ty_ref(&eff_dom), Ty::Never) {
                    return Err(Syntax::error(
                        &format!(
                            "Unreachable equation {} in `<&>`: all inputs in `{}` are already covered by earlier equations",
                            idx + 1,
                            self.resolve_ty(&raw_dom)
                        ),
                        &arm.pattern.span,
                    ));
                }
                if !self.infer_inter_pat_covers_ty(
                    &arm.pattern.item,
                    &eff_dom,
                    &arm.pattern.span,
                    0,
                )? {
                    return Err(Syntax::error(
                        &format!(
                            "Equation {} pattern in `<&>` does not exhaustively cover `{}`; match its variants inside a typed `(x :: T)` equation or use stacked `name :: ...` signatures",
                            idx + 1,
                            self.resolve_ty(&eff_dom)
                        ),
                        &arm.pattern.span,
                    ));
                }
                for (prev_idx, prev_arm) in arms[..idx].iter().enumerate() {
                    if self.erased_pattern_can_match_ty(
                        &prev_arm.pattern.item,
                        &eff_dom,
                        &arm.pattern.span,
                        0,
                    )? {
                        return Err(Syntax::error(
                            &format!(
                                "Equation {} in `<&>` can be intercepted at runtime by earlier equation {} whose erased pattern matches values of `{}`; place runtime-distinguishable patterns first or use stacked `name :: ...` signatures with an explicit runtime check",
                                idx + 1,
                                prev_idx + 1,
                                self.resolve_ty(&eff_dom)
                            ),
                            &arm.pattern.span,
                        )
                        .add_note(Note::new_with_hint(
                            "earlier intercepting pattern is here",
                            &prev_arm.pattern.span,
                        )));
                    }
                }

                let mut bound = Vec::new();
                self.bind_infer_inter_pattern(&arm.pattern, &eff_dom, &mut bound, 0)?;
                self.drain_active_tuple_indices(&arm.pattern.span)?;

                let arm_eff_var = self.fresh_effect_row_var();
                let arm_eff_row = EffectRow::Var(arm_eff_var);
                self.attach_pattern_typed_contracts(&arm.pattern, &bound, &arm_eff_row)?;
                for (bsym, bty) in bound {
                    let boxed = self.box_mono_ty(bty);
                    self.env_insert(bsym, Scheme::mono(boxed));
                }

                let ret_ty = self.with_decl_scope_and_effects_ty_extra(
                    &arm_eff_row,
                    &[&eff_dom],
                    &[],
                    &arm.body.span,
                    |u| {
                        let ret_ty = u.infer_infer_inter_arm_body(&arm.body, &arm_eff_row)?;
                        let mut arm_pending_sm: Vec<super::super::traits::DeferredSmartMatch> = u
                            .traits
                            .smartmatch_stack
                            .last_mut()
                            .map(|frame| frame.split_off(sm_stack_start.min(frame.len())))
                            .unwrap_or_default();
                        let mut arm_wanted = Vec::new();
                        let drain_res: Result<(), Syntax> = (|| {
                            loop {
                                let ti_changed =
                                    u.drain_active_tuple_indices_progress(&arm.body.span)?;
                                let sm_changed = if !arm_pending_sm.is_empty() {
                                    let (still_pending, changed) = u
                                        .drain_resolved_smartmatches_progress(
                                            core::mem::take(&mut arm_pending_sm),
                                            &mut arm_wanted,
                                            false,
                                        )?;
                                    arm_pending_sm = still_pending;
                                    changed
                                } else {
                                    false
                                };
                                let wanted_changed =
                                    u.improve_wanted_slice_progress(&arm_wanted)?;
                                let mut arm_stack_wanted_changed = false;
                                if let Some(top_idx) = u.traits.wanted_stack.len().checked_sub(1) {
                                    let start =
                                        wanted_start.min(u.traits.wanted_stack[top_idx].len());
                                    if start < u.traits.wanted_stack[top_idx].len() {
                                        let frame_w =
                                            core::mem::take(&mut u.traits.wanted_stack[top_idx]);
                                        let imp_res =
                                            u.improve_wanted_slice_progress(&frame_w[start..]);
                                        let extra = core::mem::replace(
                                            &mut u.traits.wanted_stack[top_idx],
                                            frame_w,
                                        );
                                        u.traits.wanted_stack[top_idx].extend(extra);
                                        if imp_res? {
                                            arm_stack_wanted_changed = true;
                                        }
                                    }
                                }
                                let any_changed = ti_changed
                                    || sm_changed
                                    || wanted_changed
                                    || arm_stack_wanted_changed;
                                if !any_changed {
                                    break;
                                }
                                super::super::cost::charge_unify_steps(
                                    &mut u.limits.unify_steps,
                                    1,
                                    "Type inference exceeded unification complexity limit while resolving smartmatches",
                                    &arm.body.span,
                                )?;
                            }
                            Ok(())
                        })();
                        if !arm_wanted.is_empty() {
                            if let Some(wframe) = u.traits.wanted_stack.last_mut() {
                                wframe.extend(arm_wanted);
                            } else {
                                u.traits.wanted_stack.push(arm_wanted);
                            }
                        }
                        if let Some(sframe) = u.traits.smartmatch_stack.last_mut() {
                            sframe.extend(arm_pending_sm);
                        }
                        drain_res?;
                        Ok(ret_ty)
                    },
                )?;
                let (tags, opt_tail) = self.flatten_effect_row(&arm_eff_row);
                let closed_eff = if let Some(tail_var) = opt_tail {
                    let is_local_var = matches!(
                        self.arena.row_vars.get(tail_var.0),
                        Some(RowVarState::UnboundEffect { level }) if *level > outer_level
                    );
                    let tail_referenced = self.infer_inter_row_var_referenced(
                        tail_var,
                        &eff_dom,
                        &ret_ty,
                        wanted_start,
                        sm_stack_start,
                    );
                    if is_local_var && !tail_referenced {
                        self.unify_effect_row(
                            &EffectRow::Var(tail_var),
                            &EffectRow::Empty,
                            &arm.body.span,
                        )?;
                        EffectRow::from_tags(tags, None)
                    } else {
                        EffectRow::from_tags(tags, Some(tail_var))
                    }
                } else {
                    EffectRow::from_tags(tags, None)
                };
                Ok((raw_dom, eff_dom, ret_ty, closed_eff))
            })();

            let nested_arm_bounds = self
                .trackers
                .inter_arm_bound_syms_stack
                .pop()
                .unwrap_or_default();
            let arm_sites = self.take_trait_plan_sites();
            let arm_bound_res = if arm_outcome.is_ok() {
                self.collect_inter_arm_bound_syms(
                    mark.env_trail_len,
                    nested_arm_bounds,
                    &arm_sites,
                    &arm.body.span,
                )
            } else {
                Ok(Vec::new())
            };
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

            let (raw_dom, eff_dom, ret_ty, closed_eff) = match arm_outcome {
                Ok(v) => v,
                Err(err) => {
                    self.rollback_trail(mark);
                    return Err(err);
                }
            };
            let arm_local_bound_syms = match arm_bound_res {
                Ok(v) => v,
                Err(err) => {
                    self.rollback_trail(mark);
                    return Err(err);
                }
            };

            let arm_sig = self.format_bounded_arm_sig_arrow(&eff_dom, &ret_ty);
            if let Err(err) = self.verify_and_commit_inter_arm_sites(
                &mut consistency,
                idx,
                &arm_sig,
                &arm.body.span,
                dec_vars_start,
                sm_trail_start,
                sm_stack_start,
                arm_local_bound_syms,
                arm_sites,
            ) {
                self.rollback_trail(mark);
                return Err(err);
            }
            self.commit_trail(mark);

            covered_doms.push(raw_dom);

            if arity == 1 {
                if synth_arms.len() >= MAX_SYNTH_INTER_ARMS {
                    return Err(Syntax::error(
                        &format!(
                            "Synthesized `<&>` intersection exceeded maximum arm count ({}); simplify the equation domains or write explicit stacked `name :: ...` signatures",
                            MAX_SYNTH_INTER_ARMS
                        ),
                        &arm.pattern.span,
                    ));
                }
                synth_arms.push(Ty::Function {
                    arg: Box::new(eff_dom),
                    ret: Box::new(ret_ty),
                    effect: closed_eff,
                });
            } else {
                let remaining_arms = MAX_SYNTH_INTER_ARMS.saturating_sub(synth_arms.len());
                let mut tuple_slices: Vec<Vec<Ty>> = Vec::new();
                if !Self::extract_infer_inter_tuple_slices(
                    &eff_dom,
                    arity,
                    remaining_arms,
                    &mut tuple_slices,
                ) {
                    return Err(Syntax::error(
                        &format!(
                            "Multi-argument `<&>` domain subtraction exceeded expansion complexity or maximum arm count ({}); simplify the equation domains or write explicit stacked `name :: ...` signatures",
                            MAX_SYNTH_INTER_ARMS
                        ),
                        &arm.pattern.span,
                    ));
                }
                for slots in tuple_slices {
                    if synth_arms.len() >= MAX_SYNTH_INTER_ARMS {
                        return Err(Syntax::error(
                            &format!(
                                "Synthesized `<&>` intersection exceeded maximum arm count ({}); simplify the equation domains or write explicit stacked `name :: ...` signatures",
                                MAX_SYNTH_INTER_ARMS
                            ),
                            &arm.pattern.span,
                        ));
                    }
                    let mut iter = slots.into_iter().rev();
                    let last_arg = iter.next().expect("arity >= 2");
                    let mut arrow = Ty::Function {
                        arg: Box::new(last_arg),
                        ret: Box::new(ret_ty.clone()),
                        effect: closed_eff.clone(),
                    };
                    for outer_arg in iter {
                        arrow = Ty::Function {
                            arg: Box::new(outer_arg),
                            ret: Box::new(arrow),
                            effect: EffectRow::Empty,
                        };
                    }
                    synth_arms.push(arrow);
                }
            }
        }

        let factored = self.factor_synth_ty_arms(synth_arms, &infer_ann.span)?;
        self.propagate_inter_bound_syms_to_parent(consistency);
        Ok(factored)
    }

    fn infer_infer_inter_arm_body(
        &mut self,
        body: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        if let SST::Base(Base::Block(stmts)) = &body.item {
            if stmts.len() > 1 {
                if let Some(lit_ty) = self.pure_literal_singleton_ty(stmts.last().unwrap())? {
                    let _ = self.infer(body, eff)?;
                    return Ok(lit_ty);
                }
            }
        }
        self.refine_expr_ty_shallow(body, eff)
    }

    fn pure_literal_singleton_ty(&mut self, expr: &Spanned<SST>) -> Result<Option<Ty>, Syntax> {
        match &expr.item {
            SST::Base(Base::Lit(Lit::Boolean(b))) => Ok(Some(Ty::singleton_bool(*b))),
            SST::Base(Base::Lit(Lit::Integer(n))) => Ok(Some(Ty::singleton_int(*n))),
            SST::Base(Base::Lit(Lit::String(s))) => {
                self.charge_ty_str_unify_steps(s.as_str(), &expr.span)?;
                Ok(Some(Ty::singleton_str(s.as_str())))
            }
            SST::Base(Base::Lit(Lit::Keyword(k))) => {
                self.charge_ty_str_unify_steps(k.as_str(), &expr.span)?;
                Ok(Some(Ty::singleton_keyword(k.as_str())))
            }
            SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => {
                if let SST::Base(Base::Lit(Lit::Integer(n))) = &inner.item {
                    if let Some(neg) = n.checked_neg() {
                        return Ok(Some(Ty::singleton_int(neg)));
                    }
                }
                Ok(None)
            }
            SST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => {
                if let SST::Base(Base::Lit(Lit::Integer(n))) = &inner.item {
                    return Ok(Some(Ty::singleton_int(*n)));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn infer_inter_row_var_referenced(
        &self,
        target: RowVarId,
        dom: &Ty,
        ret: &Ty,
        wanted_start: usize,
        sm_stack_start: usize,
    ) -> bool {
        let opts = super::super::walk::TyDagWalkOpts::default_depth().with_effect_rows(true);
        let check_ty = |t: &Ty| {
            self.ty_dag_any(t, opts, true, |ev| {
                matches!(ev, super::super::walk::TyDagEvent::EffectRowTail(id, _) if id == target)
            })
        };
        if check_ty(dom) || check_ty(ret) {
            return true;
        }
        if let Some(wframe) = self.traits.wanted_stack.last() {
            for w in &wframe[wanted_start.min(wframe.len())..] {
                if check_ty(&w.ty) {
                    return true;
                }
                if let Some(ref weff) = w.effect {
                    let (_, tail) = self.flatten_effect_row(weff);
                    if tail == Some(target) {
                        return true;
                    }
                }
            }
        }
        if let Some(sframe) = self.traits.smartmatch_stack.last() {
            for sm in &sframe[sm_stack_start.min(sframe.len())..] {
                if check_ty(&sm.lhs_ty) || check_ty(&sm.rhs_ty) {
                    return true;
                }
                let (_, tail) = self.flatten_effect_row(&sm.eff);
                if tail == Some(target) {
                    return true;
                }
            }
        }
        false
    }

    fn extract_infer_inter_tuple_slices(
        ty: &Ty,
        arity: usize,
        max_slices: usize,
        out: &mut Vec<Vec<Ty>>,
    ) -> bool {
        match ty {
            Ty::Never => true,
            Ty::Tuple(ts) if ts.len() == arity => {
                if out.len() >= max_slices {
                    return false;
                }
                out.push(ts.clone());
                true
            }
            Ty::Union(ms) => ms
                .iter()
                .all(|m| Self::extract_infer_inter_tuple_slices(m, arity, max_slices, out)),
            _ => false,
        }
    }

    fn factor_synth_ty_arms(&mut self, arms: Vec<Ty>, span: &Span) -> Result<Ty, Syntax> {
        if arms.len() <= 1 {
            return Ok(arms.into_iter().next().unwrap_or(Ty::Never));
        }
        super::super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            arms.len(),
            "Type inference exceeded unification complexity limit while factoring `<&>`",
            span,
        )?;
        let first_resolved = match &arms[0] {
            Ty::Function {
                arg,
                ret,
                effect: EffectRow::Empty,
            } if matches!(ret.as_ref(), Ty::Function { .. }) => {
                let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                let arg_cost = self.ty_dag_cost_capped(arg, rem.saturating_add(1));
                super::super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    arg_cost,
                    "Type inference exceeded unification complexity limit while factoring `<&>`",
                    span,
                )?;
                Some(self.resolve_ty(arg))
            }
            _ => None,
        };
        let mut can_factor = first_resolved.is_some();
        if let Some(ref a0) = first_resolved {
            for arm in &arms[1..] {
                match arm {
                    Ty::Function {
                        arg,
                        ret,
                        effect: EffectRow::Empty,
                    } if matches!(ret.as_ref(), Ty::Function { .. }) => {
                        let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                        let arg_cost = self.ty_dag_cost_capped(arg, rem.saturating_add(1));
                        super::super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            arg_cost,
                            "Type inference exceeded unification complexity limit while factoring `<&>`",
                            span,
                        )?;
                        if &self.resolve_ty(arg) != a0 {
                            can_factor = false;
                            break;
                        }
                    }
                    _ => {
                        can_factor = false;
                        break;
                    }
                }
            }
        }
        if !can_factor {
            return Ok(Ty::intersection(arms));
        }
        let mut common_arg: Option<Ty> = None;
        let mut inner_rets: Vec<Ty> = Vec::with_capacity(arms.len());
        for arm in arms {
            match arm {
                Ty::Function { arg, ret, .. } => {
                    if common_arg.is_none() {
                        common_arg = Some(*arg);
                    }
                    inner_rets.push(*ret);
                }
                _ => unreachable!("checked by can_factor"),
            }
        }
        let factored_ret = self.factor_synth_ty_arms(inner_rets, span)?;
        Ok(Ty::Function {
            arg: Box::new(common_arg.unwrap()),
            ret: Box::new(factored_ret),
            effect: EffectRow::Empty,
        })
    }

    fn derive_infer_inter_pattern_dom(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        depth: usize,
    ) -> Result<Ty, Syntax> {
        if depth >= MAX_HYBRID_CHECK_DEPTH {
            return Err(Syntax::error(
                "Pattern nesting exceeded maximum depth in `<&>` signature synthesis",
                &pat.span,
            ));
        }
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                &pat.span,
            ));
        }
        match &pat.item {
            Pattern::Wildcard | Pattern::Symbol(_) => Err(Syntax::error(
                "Bare untyped catch-all pattern in `<&>` is not allowed; annotate its domain explicitly (e.g. `(x :: String)` or `(_ :: Int)`) so opaque and function values cannot match unsafely",
                &pat.span,
            )),
            Pattern::Lit(Lit::Unit) => Ok(Ty::Unit),
            Pattern::Lit(Lit::Boolean(b)) => Ok(Ty::singleton_bool(*b)),
            Pattern::Lit(Lit::Integer(n)) => Ok(Ty::singleton_int(*n)),
            Pattern::Lit(Lit::String(s)) => {
                self.charge_ty_str_unify_steps(s.as_str(), &pat.span)?;
                Ok(Ty::singleton_str(s.as_str()))
            }
            Pattern::Lit(Lit::Keyword(k)) => {
                self.charge_ty_str_unify_steps(k.as_str(), &pat.span)?;
                Ok(Ty::singleton_keyword(k.as_str()))
            }
            Pattern::Lit(_) => Err(Syntax::error(
                "This literal cannot form an exact singleton domain in `<&>`; annotate its domain explicitly (e.g. `(x :: Float)` or `(x :: Rat)`)",
                &pat.span,
            )),
            Pattern::Typed(_, ty_expr) => {
                if matches!(ty_expr.item.peel_constrained(), TypeExpr::Wildcard) {
                    return Err(Syntax::error(
                        "Wildcard type `_` cannot be used as a `<&>` domain; write a concrete type annotation",
                        &ty_expr.span,
                    ));
                }
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.is_top_ty(&ann_ty) {
                    return Err(Syntax::error(
                        "Unbounded top type cannot be used as a `<&>` domain; write a concrete type annotation",
                        &ty_expr.span,
                    ));
                }
                Ok(ann_ty)
            }
            Pattern::As(_, inner) => self.derive_infer_inter_pattern_dom(inner, depth + 1),
            Pattern::Or(alts) => {
                let mut doms = Vec::with_capacity(alts.len());
                for alt in alts {
                    doms.push(self.derive_infer_inter_pattern_dom(alt, depth + 1)?);
                }
                let u = Ty::union(doms);
                self.charge_ty_nodes(&u, &pat.span)?;
                Ok(u)
            }
            Pattern::Tuple(elems) => {
                let mut doms = Vec::with_capacity(elems.len());
                for e in elems {
                    doms.push(self.derive_infer_inter_pattern_dom(e, depth + 1)?);
                }
                Ok(Ty::Tuple(doms))
            }
            Pattern::List { .. } => Err(Syntax::error(
                "List patterns cannot be statically narrowed into a `<&>` domain; annotate `(xs :: List[T])` and match inside the body",
                &pat.span,
            )),
            Pattern::Label(tag, inner) => {
                let Some((payload_ty, adt_ty, is_nullary)) =
                    self.instantiate_adt_ctor(tag, &pat.span)?
                else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in `<&>` pattern: declare it with `type Name = | {} ...`",
                            tag, tag
                        ),
                        &pat.span,
                    ));
                };
                if is_nullary && !matches!(inner.item, Pattern::Lit(Lit::Unit)) {
                    return Err(Syntax::error(
                        &format!(
                            "Nullary constructor `{}` takes no payload and cannot match a following pattern",
                            tag
                        ),
                        &pat.span,
                    ));
                }
                if let Ty::Named(ref qname, _) = adt_ty {
                    if let Some(TypeDef::Adt(adt)) = self.lookup_canonical_type_def(qname) {
                        if adt.constructors.len() != 1 {
                            return Err(Syntax::error(
                                &format!(
                                    "Constructor `{}` does not cover all variants of `{}`; match `{}` inside a typed `(x :: {})` equation or use stacked `name :: ...` signatures",
                                    tag, adt.name, adt.name, adt.name
                                ),
                                &pat.span,
                            ));
                        }
                    }
                }
                if !is_nullary {
                    self.refine_infer_inter_dom_under_known_ty(inner, &payload_ty, depth + 1)?;
                }
                Ok(adt_ty)
            }
            Pattern::Record {
                name: Some(rec_name),
                fields,
                ..
            } => {
                let (expected_fields, _struct_ty, rec_ty, _checks, is_struct_variant) =
                    self.instantiate_record_or_struct_variant(rec_name, &pat.span)?;
                if is_struct_variant {
                    if let Ty::Named(ref qname, _) = rec_ty {
                        if let Some(TypeDef::Adt(adt)) = self.lookup_canonical_type_def(qname) {
                            if adt.constructors.len() != 1 {
                                return Err(Syntax::error(
                                    &format!(
                                        "Struct variant `{}` does not cover all variants of `{}`; match `{}` inside a typed `(x :: {})` equation or use stacked `name :: ...` signatures",
                                        rec_name, adt.name, adt.name, adt.name
                                    ),
                                    &pat.span,
                                ));
                            }
                        }
                    }
                }
                for (fname, fpat) in fields {
                    if let Some(ft) = expected_fields.get(fname) {
                        self.refine_infer_inter_dom_under_known_ty(fpat, ft, depth + 1)?;
                    }
                }
                Ok(rec_ty)
            }
            Pattern::Record {
                name: None,
                fields,
                open,
            } => {
                let mut map = BTreeMap::new();
                for (fname, fpat) in fields {
                    let ft = self.derive_infer_inter_pattern_dom(fpat, depth + 1)?;
                    map.insert(fname.clone(), ft);
                }
                let tail = if *open {
                    Some(self.fresh_field_row_var())
                } else {
                    None
                };
                Ok(Ty::Record(FieldRow::from_fields(map, tail)))
            }
        }
    }

    fn refine_infer_inter_dom_under_known_ty(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &Ty,
        depth: usize,
    ) -> Result<(), Syntax> {
        if depth >= MAX_HYBRID_CHECK_DEPTH {
            return Ok(());
        }
        match &pat.item {
            Pattern::Wildcard | Pattern::Symbol(_) => Ok(()),
            Pattern::As(_, inner) => {
                self.refine_infer_inter_dom_under_known_ty(inner, expected, depth + 1)
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&ann_ty) {
                    self.check_subtype(expected, &ann_ty, &ty_expr.span)?;
                } else {
                    self.unify(expected, &ann_ty, &ty_expr.span)?;
                }
                self.refine_infer_inter_dom_under_known_ty(inner, &ann_ty, depth + 1)
            }
            Pattern::Tuple(elems) => {
                if let Ty::Tuple(ts) = self.prune_ty(expected) {
                    if ts.len() == elems.len() {
                        for (e, t) in elems.iter().zip(ts.iter()) {
                            self.refine_infer_inter_dom_under_known_ty(e, t, depth + 1)?;
                        }
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn bind_infer_inter_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &Ty,
        out: &mut Vec<(UniqueSymbol, Ty)>,
        depth: usize,
    ) -> Result<(), Syntax> {
        if depth >= MAX_HYBRID_CHECK_DEPTH {
            return self.bind_pattern(pat, expected, out, true);
        }
        match &pat.item {
            Pattern::Typed(inner, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&ann_ty) {
                    self.check_subtype(expected, &ann_ty, &ty_expr.span)?;
                } else {
                    self.unify(expected, &ann_ty, &ty_expr.span)?;
                }
                // Bind `inner` to the narrowed `expected` domain (e.g. `String & not "a"`)
                // rather than widening back up to `ann_ty` (`String`).
                self.bind_infer_inter_pattern(inner, expected, out, depth + 1)
            }
            Pattern::As(alias, inner) => {
                let stored = self.box_mono_ty(expected.clone());
                out.push((alias.item, stored.clone()));
                self.bind_infer_inter_pattern(inner, &stored, out, depth + 1)
            }
            Pattern::Tuple(elems) => match self.prune_ty(expected) {
                Ty::Tuple(ts) if ts.len() == elems.len() => {
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        self.bind_infer_inter_pattern(e, t, out, depth + 1)?;
                    }
                    Ok(())
                }
                Ty::Union(ms)
                    if !ms.is_empty()
                        && ms.iter().all(|m| {
                            matches!(self.prune_ty_ref(m), Ty::Tuple(ts) if ts.len() == elems.len())
                        }) =>
                {
                    for (col, e) in elems.iter().enumerate() {
                        let col_members: Vec<Ty> = ms
                            .iter()
                            .filter_map(|m| match self.prune_ty_ref(m) {
                                Ty::Tuple(ts) => Some(ts[col].clone()),
                                _ => None,
                            })
                            .collect();
                        let col_ty = Ty::union(col_members);
                        self.bind_infer_inter_pattern(e, &col_ty, out, depth + 1)?;
                    }
                    Ok(())
                }
                Ty::Intersection(ms) => {
                    if let Some(m) = ms.iter().find(|m| {
                        matches!(self.prune_ty_ref(m), Ty::Tuple(ts) if ts.len() == elems.len())
                    }) {
                        let m = m.clone();
                        self.bind_infer_inter_pattern(pat, &m, out, depth + 1)
                    } else {
                        self.bind_pattern(pat, expected, out, true)
                    }
                }
                _ => self.bind_pattern(pat, expected, out, true),
            },
            Pattern::Label(_, _) | Pattern::Record { .. } => match self.prune_ty(expected) {
                Ty::Intersection(ms) => {
                    if let Some(m) = ms
                        .iter()
                        .find(|m| !matches!(self.prune_ty_ref(m), Ty::Neg(_)))
                    {
                        let m = m.clone();
                        self.bind_infer_inter_pattern(pat, &m, out, depth + 1)
                    } else {
                        self.bind_pattern(pat, expected, out, true)
                    }
                }
                _ => self.bind_pattern(pat, expected, out, true),
            },
            _ => self.bind_pattern(pat, expected, out, true),
        }
    }

    fn infer_inter_pat_covers_ty(
        &mut self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
        span: &Span,
        depth: usize,
    ) -> Result<bool, Syntax> {
        if depth >= MAX_HYBRID_CHECK_DEPTH {
            return Ok(false);
        }
        super::super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while synthesizing `<&>`",
            span,
        )?;
        let pruned = self.prune_ty(ty);
        if matches!(pruned, Ty::Never) {
            return Ok(true);
        }
        if let Ty::Union(ms) = pruned {
            for m in &ms {
                if !self.infer_inter_pat_covers_ty(pat, m, span, depth + 1)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if let Ty::Intersection(ms) = pruned {
            for m in &ms {
                if self.infer_inter_pat_covers_ty(pat, m, span, depth + 1)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if let Ty::Named(ref qname, ref args) = pruned {
            let expand_cost = match self.lookup_canonical_type_def(qname) {
                Some(TypeDef::Alias { target, .. } | TypeDef::Contract { base: target, .. }) => {
                    let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                    Some(super::super::cost::portable_type_expr_cost_capped(
                        target,
                        rem.saturating_add(1),
                    ))
                }
                _ => None,
            };
            if let Some(cost) = expand_cost {
                super::super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    cost,
                    "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                    span,
                )?;
                let target = match self.lookup_canonical_type_def(qname) {
                    Some(
                        TypeDef::Alias { target, .. } | TypeDef::Contract { base: target, .. },
                    ) => target.clone(),
                    _ => unreachable!(),
                };
                match self.resolve_portable_type_expr(&target, args, None, span) {
                    Ok(expanded) => {
                        return self.infer_inter_pat_covers_ty(pat, &expanded, span, depth + 1);
                    }
                    Err(err) if err.reason().contains("exceeded") => return Err(err),
                    Err(_) => {}
                }
            }
        }
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.infer_inter_pat_covers_ty(&inner.item, &pruned, span, depth + 1)
            }
            Pattern::Or(alts) => {
                for a in alts {
                    if self.infer_inter_pat_covers_ty(&a.item, &pruned, span, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Pattern::Wildcard | Pattern::Symbol(_) => Ok(true),
            Pattern::Tuple(elems) => match &pruned {
                Ty::Tuple(ts) if ts.len() == elems.len() => {
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        if !self.infer_inter_pat_covers_ty(&e.item, t, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(false),
            },
            Pattern::Label(ctor, inner) => {
                let Ty::Named(ref qname, ref args) = pruned else {
                    return Ok(false);
                };
                let is_single_ctor = matches!(
                    self.lookup_canonical_type_def(qname),
                    Some(TypeDef::Adt(adt))
                        if !(adt.is_opaque && adt.sealed)
                            && adt.constructors.len() == 1
                            && adt.constructors.contains_key(ctor)
                );
                let lexically_matches = self
                    .scopes
                    .ctor_to_adt
                    .get(ctor)
                    .and_then(|adt_name| self.scopes.type_defs.get(adt_name))
                    .is_some_and(|def| match def {
                        TypeDef::Adt(local_adt) => {
                            local_adt.constructors.contains_key(ctor)
                                && self.named_types_match(&local_adt.qualified_name, qname)
                        }
                        _ => false,
                    });
                if !is_single_ctor || !lexically_matches {
                    return Ok(false);
                }
                match self.adt_ctor_payload_ty(qname, args, ctor, span) {
                    Ok(Some(pt)) => {
                        self.infer_inter_pat_covers_ty(&inner.item, &pt, span, depth + 1)
                    }
                    Err(err) if err.reason().contains("exceeded") => Err(err),
                    _ => Ok(false),
                }
            }
            Pattern::Record {
                name: Some(cname),
                fields,
                ..
            } => {
                let Ty::Named(ref qname, ref args) = pruned else {
                    return Ok(false);
                };
                if let Some(TypeDef::Adt(adt)) = self.lookup_canonical_type_def(qname) {
                    let lexically_matches = self
                        .scopes
                        .ctor_to_adt
                        .get(cname)
                        .and_then(|adt_name| self.scopes.type_defs.get(adt_name))
                        .is_some_and(|def| match def {
                            TypeDef::Adt(local_adt) => {
                                local_adt.constructors.contains_key(cname)
                                    && self.named_types_match(&local_adt.qualified_name, qname)
                            }
                            _ => false,
                        });
                    if !self.is_struct_variant_ctor(cname)
                        || (adt.is_opaque && adt.sealed)
                        || adt.constructors.len() != 1
                        || !adt.constructors.contains_key(cname)
                        || !lexically_matches
                    {
                        return Ok(false);
                    }
                    return match self.adt_ctor_payload_ty(qname, args, cname, span) {
                        Ok(Some(Ty::Record(row))) => {
                            let (rec_fields, _) = self.flatten_field_row(&row);
                            for (k, p) in fields {
                                let Some(ft) = rec_fields.get(k) else {
                                    return Ok(false);
                                };
                                if !self.infer_inter_pat_covers_ty(&p.item, ft, span, depth + 1)? {
                                    return Ok(false);
                                }
                            }
                            Ok(true)
                        }
                        Err(err) if err.reason().contains("exceeded") => Err(err),
                        _ => Ok(false),
                    };
                }
                if self.is_struct_variant_ctor(cname)
                    || !self.pat_record_matches_named(Some(cname), qname)
                {
                    return Ok(false);
                }
                match self.resolve_named_record_fields(qname, args, span) {
                    Ok(Some((rec_fields, is_sealed))) => {
                        if is_sealed {
                            return Ok(false);
                        }
                        for (k, p) in fields {
                            let Some(ft) = rec_fields.get(k) else {
                                return Ok(false);
                            };
                            if !self.infer_inter_pat_covers_ty(&p.item, ft, span, depth + 1)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    Err(err) if err.reason().contains("exceeded") => Err(err),
                    _ => Ok(false),
                }
            }
            Pattern::Record {
                name: None, fields, ..
            } => match &pruned {
                Ty::Record(row) => {
                    let (rec_fields, _) = self.flatten_field_row(row);
                    for (k, p) in fields {
                        let Some(ft) = rec_fields.get(k) else {
                            return Ok(false);
                        };
                        if !self.infer_inter_pat_covers_ty(&p.item, ft, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(false),
            },
            _ => Ok(self.is_irrefutable_for_ty(pat, &pruned)),
        }
    }

    fn erased_pattern_can_match_ty(
        &mut self,
        pat: &Pattern<UniqueSymbol>,
        ty: &Ty,
        span: &Span,
        depth: usize,
    ) -> Result<bool, Syntax> {
        if depth >= MAX_HYBRID_CHECK_DEPTH {
            return Ok(true);
        }
        super::super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while synthesizing `<&>`",
            span,
        )?;
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
                self.erased_pattern_can_match_ty(&inner.item, ty, span, depth + 1)
            }
            Pattern::Or(alts) => {
                for a in alts {
                    if self.erased_pattern_can_match_ty(&a.item, ty, span, depth + 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Pattern::Wildcard | Pattern::Symbol(_) => {
                Ok(!matches!(self.prune_ty_ref(ty), Ty::Never))
            }
            Pattern::Lit(lit) => {
                let exact = match lit {
                    Lit::Unit => Some(Ty::Unit),
                    Lit::Boolean(b) => Some(Ty::singleton_bool(*b)),
                    Lit::Integer(n) => Some(Ty::singleton_int(*n)),
                    Lit::String(s) => Some(Ty::singleton_str(s.as_str())),
                    Lit::Keyword(k) => Some(Ty::singleton_keyword(k.as_str())),
                    _ => None,
                };
                match exact {
                    Some(lt) => {
                        let (overlap, steps) = self.types_may_overlap_metered(&lt, ty);
                        super::super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            steps,
                            "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                            span,
                        )?;
                        Ok(overlap)
                    }
                    None => Ok(true),
                }
            }
            Pattern::Tuple(elems) => match self.prune_ty(ty) {
                Ty::Never => Ok(false),
                Ty::Union(ms) => {
                    for m in &ms {
                        if self.erased_pattern_can_match_ty(pat, m, span, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Intersection(ms) => {
                    for m in &ms {
                        if !matches!(self.prune_ty_ref(m), Ty::Neg(_))
                            && !self.erased_pattern_can_match_ty(pat, m, span, depth + 1)?
                        {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Tuple(ts) => {
                    if ts.len() != elems.len() {
                        return Ok(false);
                    }
                    for (e, t) in elems.iter().zip(ts.iter()) {
                        if !self.erased_pattern_can_match_ty(&e.item, t, span, depth + 1)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Named(qname, args) => {
                    let expand_cost = match self.lookup_canonical_type_def(&qname) {
                        Some(TypeDef::Adt(_) | TypeDef::Record(_)) => return Ok(false),
                        Some(
                            TypeDef::Alias { target, .. } | TypeDef::Contract { base: target, .. },
                        ) => {
                            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            super::super::cost::portable_type_expr_cost_capped(
                                target,
                                rem.saturating_add(1),
                            )
                        }
                        None => return Ok(true),
                    };
                    super::super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        expand_cost,
                        "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                        span,
                    )?;
                    let target = match self.lookup_canonical_type_def(&qname) {
                        Some(
                            TypeDef::Alias { target, .. } | TypeDef::Contract { base: target, .. },
                        ) => target.clone(),
                        _ => unreachable!(),
                    };
                    match self.resolve_portable_type_expr(&target, &args, None, span) {
                        Ok(expanded) => {
                            self.erased_pattern_can_match_ty(pat, &expanded, span, depth + 1)
                        }
                        Err(err) if err.reason().contains("exceeded") => Err(err),
                        Err(_) => Ok(true),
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
                | Ty::List(_)
                | Ty::Record(_)
                | Ty::Variant(_)
                | Ty::Function { .. }
                | Ty::Singleton(_) => Ok(false),
                Ty::Var(_) | Ty::Skolem(_, _) | Ty::Neg(_) | _ => Ok(true),
            },
            Pattern::Label(ctor, inner) => match self.prune_ty(ty) {
                Ty::Never => Ok(false),
                Ty::Union(ms) => {
                    for m in &ms {
                        if self.erased_pattern_can_match_ty(pat, m, span, depth + 1)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ty::Intersection(ms) => {
                    for m in &ms {
                        if !matches!(self.prune_ty_ref(m), Ty::Neg(_))
                            && !self.erased_pattern_can_match_ty(pat, m, span, depth + 1)?
                        {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                Ty::Named(qname, args) => {
                    enum LabelNamedAction {
                        AdtCtor,
                        Expand(usize),
                    }
                    let action = match self.lookup_canonical_type_def(&qname) {
                        Some(TypeDef::Adt(adt)) => {
                            if (adt.is_opaque && adt.sealed) || adt.constructors.is_empty() {
                                return Ok(true);
                            }
                            if !adt.constructors.contains_key(ctor) {
                                return Ok(false);
                            }
                            LabelNamedAction::AdtCtor
                        }
                        Some(TypeDef::Record(_)) => return Ok(false),
                        Some(
                            TypeDef::Alias { target, .. } | TypeDef::Contract { base: target, .. },
                        ) => {
                            let rem = MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
                            LabelNamedAction::Expand(
                                super::super::cost::portable_type_expr_cost_capped(
                                    target,
                                    rem.saturating_add(1),
                                ),
                            )
                        }
                        None => return Ok(true),
                    };
                    match action {
                        LabelNamedAction::AdtCtor => {
                            match self.adt_ctor_payload_ty(&qname, &args, ctor, span) {
                                Ok(Some(pt)) => self.erased_pattern_can_match_ty(
                                    &inner.item,
                                    &pt,
                                    span,
                                    depth + 1,
                                ),
                                Err(err) if err.reason().contains("exceeded") => Err(err),
                                _ => Ok(true),
                            }
                        }
                        LabelNamedAction::Expand(expand_cost) => {
                            super::super::cost::charge_unify_steps(
                                &mut self.limits.unify_steps,
                                expand_cost,
                                "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                                span,
                            )?;
                            let target = match self.lookup_canonical_type_def(&qname) {
                                Some(
                                    TypeDef::Alias { target, .. }
                                    | TypeDef::Contract { base: target, .. },
                                ) => target.clone(),
                                _ => unreachable!(),
                            };
                            match self.resolve_portable_type_expr(&target, &args, None, span) {
                                Ok(expanded) => self.erased_pattern_can_match_ty(
                                    pat,
                                    &expanded,
                                    span,
                                    depth + 1,
                                ),
                                Err(err) if err.reason().contains("exceeded") => Err(err),
                                Err(_) => Ok(true),
                            }
                        }
                    }
                }
                Ty::Variant(row) => {
                    let (fields, tail) = self.flatten_field_row(&row);
                    if let Some(pty) = fields.get(ctor) {
                        self.erased_pattern_can_match_ty(&inner.item, pty, span, depth + 1)
                    } else {
                        Ok(tail.is_some())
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
                | Ty::Tuple(_)
                | Ty::List(_)
                | Ty::Record(_)
                | Ty::Singleton(_) => Ok(false),
                // Unapplied ADT constructors have function types at compile time
                // and are represented at runtime as `Data::Label(tag, Data::Unit)`,
                // matching `narrow.rs`'s conservative overlap check.
                Ty::Function { .. } => Ok(true),
                Ty::Var(_) | Ty::Skolem(_, _) | Ty::Neg(_) | _ => Ok(true),
            },
            Pattern::Record { .. } | Pattern::List { .. } => {
                let (hit, steps) = self.pat_can_match_ty_conservative_metered(pat, ty);
                super::super::cost::charge_unify_steps(
                    &mut self.limits.unify_steps,
                    steps,
                    "Type inference exceeded unification complexity limit while synthesizing `<&>`",
                    span,
                )?;
                Ok(hit)
            }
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

    #[test]
    fn w13b_r4_type_def_borrow_first_and_precharge_budget_propagation() {
        use crate::compiler::interface::PortableTypeExpr;
        use crate::compiler::unify::{RecordDef, TypeDef};
        use crate::construct::tree::Pattern;

        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // Build a huge 200-field record (both sealed opaque and non-opaque) and a large alias.
        let fields: Vec<(String, PortableTypeExpr)> = (0..200)
            .map(|i| {
                (
                    format!("field_{:03}", i),
                    PortableTypeExpr::Tuple(vec![
                        PortableTypeExpr::Int,
                        PortableTypeExpr::String,
                        PortableTypeExpr::Bool,
                    ]),
                )
            })
            .collect();
        let make_rec = |name: &str, sealed: bool| {
            TypeDef::Record(RecordDef {
                name: name.to_string(),
                qualified_name: name.to_string(),
                param_count: 0,
                fields: fields.clone(),
                defaults: Arc::new(BTreeMap::new()),
                is_opaque: sealed,
                sealed,
                contract: None,
            })
        };
        let big_alias = TypeDef::Alias {
            name: "BigAlias".to_string(),
            qualified_name: "BigAlias".to_string(),
            param_count: 0,
            target: PortableTypeExpr::Tuple(vec![PortableTypeExpr::Int; 64]),
        };

        let mut u = Unifier::new(&meta);
        for (name, def) in [
            ("BombSealed", make_rec("BombSealed", true)),
            ("BombOpen", make_rec("BombOpen", false)),
            ("BigAlias", big_alias),
        ] {
            u.scopes
                .canonical_type_defs
                .insert(name.to_string(), def.clone());
            u.scopes.type_defs.insert(name.to_string(), def);
        }

        let tup_pat = Pattern::Tuple(vec![
            Spanned::new(Pattern::Wildcard, span.clone()),
            Spanned::new(Pattern::Wildcard, span.clone()),
        ]);
        let lbl_pat = Pattern::Label(
            "Some".to_string(),
            Box::new(Spanned::new(Pattern::Wildcard, span.clone())),
        );
        let sealed_ty = Ty::Named("BombSealed".to_string(), Vec::new());
        let open_ty = Ty::Named("BombOpen".to_string(), Vec::new());
        let alias_ty = Ty::Named("BigAlias".to_string(), Vec::new());

        // 1. Borrowing `&TypeDef` in `erased_pattern_can_match_ty` and `infer_inter_pat_covers_ty`
        //    returns `Ok(false)` in O(1) without cloning the 200-field `RecordDef`.
        let before = u.limits.unify_steps;
        assert!(!u
            .erased_pattern_can_match_ty(&tup_pat, &sealed_ty, &span, 0)
            .expect("tuple pattern vs sealed record must return false"));
        assert!(!u
            .erased_pattern_can_match_ty(&lbl_pat, &sealed_ty, &span, 0)
            .expect("label pattern vs sealed record must return false"));
        assert!(!u
            .infer_inter_pat_covers_ty(&tup_pat, &sealed_ty, &span, 0)
            .expect("tuple pattern coverage vs sealed record must return false"));
        assert!(
            u.limits.unify_steps - before <= 5,
            "borrow-first checks on RecordDef must not pay full TypeDef clone cost, spent {}",
            u.limits.unify_steps - before
        );

        // 2. Sealed opaque `BombSealed` in `solve_constraint` (`Eq`) returns `Ok(None)` in O(1)
        //    without cloning `fields`, while non-opaque `BombOpen` pre-charges `record_fields_cost_capped`
        //    and fails closed with `"exceeded"` near `MAX_UNIFY_STEPS`.
        let before_eq = u.limits.unify_steps;
        assert!(u
            .solve_constraint(
                "Eq",
                &sealed_ty,
                None,
                None,
                crate::common::EqSigFilter::CanonicalOnly,
                &span,
                0,
            )
            .expect("sealed opaque Eq lookup must not fail with budget error")
            .is_none());
        assert!(
            u.limits.unify_steps - before_eq <= 5,
            "sealed opaque Eq rejection must not clone RecordDef, spent {}",
            u.limits.unify_steps - before_eq
        );

        u.limits.unify_steps = MAX_UNIFY_STEPS - 20;
        let open_eq_err = u
            .solve_constraint(
                "Eq",
                &open_ty,
                None,
                None,
                crate::common::EqSigFilter::CanonicalOnly,
                &span,
                0,
            )
            .expect_err("non-opaque 200-field record Eq near MAX_UNIFY_STEPS must fail closed");
        assert!(
            open_eq_err.reason().contains("exceeded"),
            "expected budget exhaustion error for open Bomb record Eq, got: {}",
            open_eq_err.reason()
        );

        // 3. `infer_inter_pat_covers_ty` and `erased_pattern_can_match_ty` pre-charge
        //    `portable_type_expr_cost_capped` for `TypeDef::Alias` and propagate budget errors.
        for (label, res) in [
            (
                "infer_inter_pat_covers_ty",
                {
                    u.limits.unify_steps = MAX_UNIFY_STEPS - 5;
                    u.infer_inter_pat_covers_ty(&tup_pat, &alias_ty, &span, 0)
                },
            ),
            (
                "erased_pattern_can_match_ty tuple",
                {
                    u.limits.unify_steps = MAX_UNIFY_STEPS - 5;
                    u.erased_pattern_can_match_ty(&tup_pat, &alias_ty, &span, 0)
                },
            ),
            (
                "erased_pattern_can_match_ty label",
                {
                    u.limits.unify_steps = MAX_UNIFY_STEPS - 5;
                    u.erased_pattern_can_match_ty(&lbl_pat, &alias_ty, &span, 0)
                },
            ),
        ] {
            let err = res.expect_err(&format!(
                "{} near MAX_UNIFY_STEPS must propagate alias budget error",
                label
            ));
            assert!(
                err.reason().contains("exceeded"),
                "{} must preserve `exceeded` wording, got: {}",
                label,
                err.reason()
            );
        }
    }
}
