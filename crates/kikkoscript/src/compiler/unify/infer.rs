use crate::{
    common::{
        Builtin,
        Lit,
        Span, Spanned,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Scheme, SingletonTy, Ty,
        TyVarId, VarKind,
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, BinOp, Pattern, ScopedLambda, ScopedModule, TypeExpr, UnaryOp, SST},
    },
};

use super::{
    decls::{collect_sst_refs, is_non_expansive, pattern_has_mut, pattern_sym_has_ann},
    infer_effects::single_pattern_sym,
    Unifier,
};

impl Unifier {
    // -------------------------------------------------------------------------
    // Expression & Pattern Type Inference
    // -------------------------------------------------------------------------

    pub(super) fn infer(&mut self, sst: &Spanned<SST>, eff: &EffectRow) -> Result<Ty, Syntax> {
        let span = &sst.span;
        let res = match &sst.item {
            SST::Base(base) => match base {
                Base::Wildcard => Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    span,
                )),

                Base::Lit(lit) => Ok(match lit {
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
                }),

                Base::Symbol(sym) => {
                    let scheme = self.scopes.env.get(sym).cloned().ok_or_else(|| {
                        let name = self
                            .scopes
                            .symbol_names
                            .get(sym)
                            .map(String::as_str)
                            .unwrap_or("symbol");
                        Syntax::error(
                            &format!("Unbound variable `{}` during type inference", name),
                            span,
                        )
                    })?;
                    self.instantiate_at_site(*sym, &scheme, span)
                }

                // In hoisted SST, bound labels (such as `effect Write`) have
                // already been lowered to `Base::Symbol(unique)`, so any
                // remaining `Base::Label(_, name)` must be a declared ADT
                // constructor. (Open condition/warning/restart tags are
                // accepted only via `infer_open_tag_expr`.)
                Base::Label(_, name) => {
                    if let Some((payload_ty, adt_ty, is_nullary)) =
                        self.instantiate_adt_ctor(name, span)?
                    {
                        if is_nullary {
                            return Ok(adt_ty);
                        } else {
                            let fn_eff = self.fresh_effect_row();
                            if let Some(payload_te) = self.adt_ctor_payload_type_expr(name) {
                                let checks =
                                    self.contract_chain_for_portable_type_expr(&payload_te, true);
                                if !checks.is_empty() {
                                    self.add_effect_tag(&fn_eff, EffectTag::condition(), span)?;
                                    self.traits.trait_plan
                                        .contract_ctor_fn_sites
                                        .insert(span.key(), (name.clone(), checks));
                                }
                            }
                            return Ok(Ty::Function {
                                arg: Box::new(payload_ty),
                                ret: Box::new(adt_ty),
                                effect: fn_eff,
                            });
                        }
                    }
                    if name == "True" || name == "False" {
                        let lower = if name == "True" { "true" } else { "false" };
                        return Err(Syntax::error(
                            &format!(
                                "Unknown constructor `{}`: boolean literals are lowercase in KikkoScript (did you mean `{}`?)",
                                name, lower
                            ),
                            span,
                        ));
                    }
                    Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}`: declare it with `type Name = | {} ...`",
                            name, name
                        ),
                        span,
                    ))
                }

                Base::Tuple(elems) => {
                    let mut tys = Vec::with_capacity(elems.len());
                    for elem in elems {
                        tys.push(self.infer(elem, eff)?);
                    }
                    Ok(Ty::Tuple(tys))
                }

                Base::List(items) => {
                    let mut elem_ty = self.fresh_ty_var(VarKind::Any);
                    let mut seen_tys: Vec<(Ty, Span)> = Vec::with_capacity(items.len());
                    for item in items {
                        let item_ty = self.infer(item, eff)?;
                        if seen_tys.is_empty() {
                            elem_ty = item_ty.clone();
                            seen_tys.push((item_ty, item.span.clone()));
                            continue;
                        }
                        let mark = self.begin_trail();
                        if let Ok(joined) = self.join_effect_types(&elem_ty, &item_ty, &item.span) {
                            self.commit_trail(mark);
                            elem_ty = joined;
                            seen_tys.push((item_ty, item.span.clone()));
                        } else {
                            self.rollback_trail(mark);
                            let w_elem = self.widen_set_types_deep(&elem_ty);
                            let w_item = self.widen_set_types_deep(&item_ty);
                            if w_elem != self.prune_ty(&elem_ty) || w_item != self.prune_ty(&item_ty) {
                                let mut widened = w_elem;
                                for (prev_ty, prev_sp) in &seen_tys {
                                    let w_prev = self.widen_set_types_deep(prev_ty);
                                    widened = self.join_effect_types(&widened, &w_prev, prev_sp)?;
                                }
                                widened = self.join_effect_types(&widened, &w_item, &item.span)?;
                                elem_ty = widened;
                                seen_tys.push((item_ty, item.span.clone()));
                            } else {
                                self.unify(&elem_ty, &item_ty, &item.span)?;
                            }
                        }
                    }
                    Ok(Ty::List(Box::new(elem_ty)))
                }

                Base::Record(fields) => {
                    let mut map = BTreeMap::new();
                    for (name, val) in fields {
                        let val_ty = self.infer(val, eff)?;
                        map.insert(name.clone(), val_ty);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(map, None)))
                }

                Base::NominalRecord(rec_name, fields) => {
                    self.infer_nominal_record(rec_name, fields, eff, span)
                }

                Base::RecordUpdate(base, fields) => {
                    let base_ty = self.infer(base, eff)?;
                    let (mut result_fields, tail) =
                        self.extract_structural_record_fields(&base_ty, &base.span)?;

                    let mut updated_vals = Vec::with_capacity(fields.len());
                    for (name, val) in fields {
                        updated_vals.push((name.clone(), self.infer(val, eff)?));
                    }

                    // Leijen Scoped Labels: `{ ..base, k = v }` extends or shadows
                    // `base`'s fields on the outside without requiring `k` to exist
                    // on `base`, preserving all untouched fields in `tail`.
                    for (name, val_ty) in updated_vals {
                        result_fields.insert(name, val_ty);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(result_fields, tail)))
                }

                Base::NominalRecordUpdate(rec_name, base, fields) => {
                    self.infer_nominal_record_update(rec_name, base, fields, eff, span)
                }

                Base::Field(rec, field) => self.infer_field(rec, field, eff, span),

                Base::Block(stmts) => self.infer_block(stmts, eff, span),

                Base::Assign(pat, expr) => {
                    self.infer_assign(pat, expr, eff)?;
                    Ok(Ty::Unit)
                }

                Base::DeclareMut(_, _) | Base::MutAssign(_, _) => {
                    unreachable!("DeclareMut and MutAssign are lowered to Assign during hoisting")
                }

                Base::Effect(sym, name) => {
                    // May already be pre-registered by `infer_block` so `type`
                    // aliases referencing `can Eff` resolve against the exact
                    // same generative `EffectTag`.
                    self.register_effect_decl(*sym, name, span);
                    Ok(Ty::Unit)
                }

                Base::EffectAlias(name, row) => {
                    self.register_effect_alias(name, row, span)?;
                    Ok(Ty::Unit)
                }

                Base::Builtin(Builtin::RecordMerge) => Err(Syntax::error(
                    "`record-merge` must be applied directly to two records (`record-merge override base`)",
                    span,
                )),

                Base::Builtin(b) => Ok(self.infer_builtin(*b)),

                Base::TypeDecl(td) => {
                    self.register_type_decl(td, span)?;
                    self.validate_type_decl(td, span)?;
                    self.infer_contract_decl(td, eff, span)?;
                    Ok(Ty::Unit)
                }

                Base::Trait(decl) => {
                    self.infer_trait(decl)?;
                    Ok(Ty::Unit)
                }

                Base::Impl(impl_decl) => {
                    self.infer_impl(impl_decl, eff, span)?;
                    Ok(Ty::Unit)
                }

                Base::TypeAscribe(expr, ty_expr) => {
                    let ann_ty = self.resolve_type_expr(ty_expr)?;
                    let checks = self.contract_chain_for_type_expr(&ty_expr.item, true);
                    if !checks.is_empty() {
                        self.add_contract_condition_effect(eff, &ty_expr.span)?;
                        self.traits.trait_plan
                            .contract_ascribe_sites
                            .insert(span.key(), checks);
                    }
                    if self.ty_needs_bidirectional(&ann_ty) {
                        self.check_expr(expr, &ann_ty, eff)?;
                    } else {
                        let expr_ty = self.infer(expr, eff)?;
                        if self.ty_needs_bidirectional(&expr_ty) {
                            self.check_subtype(&expr_ty, &ann_ty, &ty_expr.span)?;
                        } else {
                            self.unify(&expr_ty, &ann_ty, &ty_expr.span)?;
                        }
                    }
                    Ok(ann_ty)
                }

                Base::Raise(expr) => {
                    let expr_ty = self.infer(expr, eff)?;
                    for tag in self.infer_signal_tags(expr, &expr_ty, false) {
                        self.add_effect_tag(eff, tag, span)?;
                    }
                    Ok(self.fresh_ty_var(VarKind::Any))
                }

                Base::Warn(expr) => {
                    let expr_ty = self.infer(expr, eff)?;
                    for tag in self.infer_signal_tags(expr, &expr_ty, true) {
                        self.add_effect_tag(eff, tag, span)?;
                    }
                    Ok(Ty::Unit)
                }

                Base::Call(fun, arg) => self.infer_call(fun, arg, eff, span),

                Base::BinOp(op, left, right) => self.infer_binop(*op, left, right, eff, span),

                Base::UnaryOp(op @ (UnaryOp::Neg | UnaryOp::Pos), operand) => {
                    let op_ty = self.infer(operand, eff)?;
                    if matches!(self.prune_ty(&op_ty), Ty::Function { .. }) {
                        let op_str = if matches!(op, UnaryOp::Neg) { "-" } else { "+" };
                        return Err(Syntax::error(
                            &format!(
                                "Unary `{0}` binds tighter than function application, so `{0}f x` parses as `({0}f) x` (cannot apply `{0}` to function `{1}`); parenthesize the call as `{0}(f x)`",
                                op_str,
                                self.resolve_ty(&op_ty)
                            ),
                            span,
                        ));
                    }
                    let num = self.fresh_ty_var(VarKind::Numeric);
                    self.unify(&op_ty, &num, span)?;
                    Ok(num)
                }

                Base::If(cond, then_b, else_b) => {
                    self.infer_if_hybrid(cond, then_b, else_b, None, eff, span)
                }

                Base::Match(scrutinee, arms) => {
                    self.infer_match_with_expected(scrutinee, arms, None, eff, span)
                }

                Base::TypeUse(tu) => self.infer_type_use(&tu.0, &tu.1),

                Base::Module(_, _)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::Handle { .. }
                | Base::Restart { .. }
                | Base::Defer(_) => {
                    unreachable!("Lowered during hoisting before unification")
                }
            },

            SST::ScopedLambda(sl) => self.infer_lambda(sl),
            SST::ScopedModule(sm) => self.infer_module(sm, eff),
            SST::ScopedHandle(sh) => self.infer_handle(sh, eff, span),
            SST::ScopedRestart(sr) => self.infer_restart(sr, eff),
            SST::ScopedDefer(sl) => {
                let _ = self.with_decl_scope(|u| u.infer(&sl.body, eff))?;
                Ok(Ty::Unit)
            }
        };
        if let (Ok(ref ty), Some(ref mut st)) = (&res, &mut self.trackers.side_table) {
            st.expr_types.insert(span.key(), ty.clone());
        }
        res
    }

    #[inline(never)]
    fn infer_nominal_record(
        &mut self,
        rec_name: &str,
        fields: &[(String, Spanned<SST>)],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let (expected_fields, _struct_ty, result_ty, checks, is_struct_variant) =
            self.instantiate_record_or_struct_variant(rec_name, span)?;
        if is_struct_variant {
            self.traits
                .trait_plan
                .struct_variant_ctors
                .insert(span.key());
        }
        let mut seen = HashSet::new();
        for (fname, val) in fields {
            if !seen.insert(fname.as_str()) {
                return Err(Syntax::error(
                    &format!("Duplicate field `{}` in record `{}`", fname, rec_name),
                    &val.span,
                ));
            }
            let Some(expected_fty) = expected_fields.get(fname) else {
                let declared: Vec<&str> = expected_fields.keys().map(|s| s.as_str()).collect();
                return Err(Syntax::error(
                    &format!(
                        "Unknown field `{}` in record `{}` (declared fields: {})",
                        fname,
                        rec_name,
                        declared.join(", ")
                    ),
                    &val.span,
                ));
            };
            if self.ty_needs_bidirectional(expected_fty) {
                self.check_expr(val, expected_fty, eff)?;
            } else {
                let val_ty = self.infer(val, eff)?;
                if self.ty_needs_bidirectional(&val_ty) {
                    self.check_subtype(&val_ty, expected_fty, &val.span)?;
                } else {
                    self.unify(&val_ty, expected_fty, &val.span)?;
                }
            }
        }
        let missing: Vec<&str> = expected_fields
            .keys()
            .filter(|k| !seen.contains(k.as_str()))
            .map(|s| s.as_str())
            .collect();
        if !missing.is_empty() {
            return Err(Syntax::error(
                &format!(
                    "Missing required field(s) `{}` in record `{}`",
                    missing.join("`, `"),
                    rec_name
                ),
                span,
            ));
        }
        if !checks.is_empty() {
            self.add_contract_condition_effect(eff, span)?;
            self.traits.trait_plan
                .contract_ascribe_sites
                .insert(span.key(), checks);
        }
        Ok(result_ty)
    }

    #[inline(never)]
    fn infer_nominal_record_update(
        &mut self,
        rec_name: &str,
        base: &Spanned<SST>,
        fields: &[(String, Spanned<SST>)],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let (expected_fields, _struct_ty, result_ty, checks) =
            self.instantiate_record_def(rec_name, span)?;
        if self.ty_needs_bidirectional(&result_ty) {
            self.check_expr(base, &result_ty, eff)?;
        } else {
            let base_ty = self.infer(base, eff)?;
            if self.ty_needs_bidirectional(&base_ty) {
                self.check_subtype(&base_ty, &result_ty, &base.span)?;
            } else {
                self.unify(&base_ty, &result_ty, &base.span)?;
            }
        }
        let mut seen = HashSet::new();
        for (fname, val) in fields {
            if !seen.insert(fname.as_str()) {
                return Err(Syntax::error(
                    &format!(
                        "Duplicate field `{}` in update of record `{}`",
                        fname, rec_name
                    ),
                    &val.span,
                ));
            }
            let Some(expected_fty) = expected_fields.get(fname) else {
                let declared: Vec<&str> = expected_fields.keys().map(|s| s.as_str()).collect();
                return Err(Syntax::error(
                    &format!(
                        "Unknown field `{}` in record `{}` (declared fields: {})",
                        fname,
                        rec_name,
                        declared.join(", ")
                    ),
                    &val.span,
                ));
            };
            if self.ty_needs_bidirectional(expected_fty) {
                self.check_expr(val, expected_fty, eff)?;
            } else {
                let val_ty = self.infer(val, eff)?;
                if self.ty_needs_bidirectional(&val_ty) {
                    self.check_subtype(&val_ty, expected_fty, &val.span)?;
                } else {
                    self.unify(&val_ty, expected_fty, &val.span)?;
                }
            }
        }
        if !checks.is_empty() {
            self.add_contract_condition_effect(eff, span)?;
            self.traits.trait_plan
                .contract_ascribe_sites
                .insert(span.key(), checks);
        }
        Ok(result_ty)
    }

    #[inline(never)]
    fn infer_field(
        &mut self,
        rec: &Spanned<SST>,
        field: &str,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        // Preserve polymorphic schemes (and trait constraints) when projecting
        // directly from a statically known module (e.g. `m.id 1`, `m.describe 42`).
        if let Some(scheme) = self.lookup_module_field_scheme(rec, field) {
            if let Some(ref mut st) = self.trackers.side_table {
                st.field_resolutions.insert(
                    span.key(),
                    super::RawFieldResolution::ModuleExport {
                        field: field.to_string(),
                        scheme: scheme.clone(),
                    },
                );
            }
            if scheme.trait_bounds.is_empty() {
                return self.instantiate(&scheme, span);
            }
            let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
            for &(id, kind) in &scheme.ty_vars {
                ty_subst.insert(id, self.fresh_ty_var(kind));
            }
            let mut row_subst: HashMap<crate::common::RowVarId, crate::common::RowVarId> =
                HashMap::new();
            for &rv in &scheme.row_vars {
                let fresh = match self.arena.row_vars[rv.0] {
                    super::RowVarState::UnboundField { .. }
                    | super::RowVarState::LinkField(_)
                    | super::RowVarState::SkolemField { .. } => self.fresh_field_row_var(),
                    super::RowVarState::UnboundEffect { .. }
                    | super::RowVarState::LinkEffect(_) => self.fresh_effect_row_var(),
                };
                row_subst.insert(rv, fresh);
            }
            let mut budget = super::MAX_RESOLVE_NODES;
            for (rv, elem_ty) in &scheme.homogeneous_rows {
                if let Some(&fresh_rv) = row_subst.get(rv) {
                    let inst_elem = self
                        .apply_subst(elem_ty, &ty_subst, &row_subst, &mut budget)
                        .map_err(|()| {
                            Syntax::error(
                                "Type inference exceeded complexity limit (instantiated type too large)",
                                span,
                            )
                        })?;
                    if let super::RowVarState::UnboundField { level, lacks, .. } =
                        self.arena.row_vars[fresh_rv.0].clone()
                    {
                        self.set_row_var(
                            fresh_rv,
                            super::RowVarState::UnboundField {
                                level,
                                homogeneous: Some(inst_elem),
                                lacks,
                            },
                        );
                    }
                }
            }
            for (rv, lacks) in &scheme.lacks_rows {
                if let Some(&fresh_rv) = row_subst.get(rv) {
                    if let super::RowVarState::UnboundField {
                        level,
                        homogeneous,
                        lacks: mut existing,
                    } = self.arena.row_vars[fresh_rv.0].clone()
                    {
                        existing.extend(lacks.iter().cloned());
                        self.set_row_var(
                            fresh_rv,
                            super::RowVarState::UnboundField {
                                level,
                                homogeneous,
                                lacks: existing,
                            },
                        );
                    }
                }
            }
            self.instantiate_record_constraints(&scheme, &ty_subst, &row_subst, &mut budget, span)?;
            let inst_ty = self
                .apply_subst(&scheme.ty, &ty_subst, &row_subst, &mut budget)
                .map_err(|()| {
                    Syntax::error(
                        "Type inference exceeded complexity limit (instantiated type too large)",
                        span,
                    )
                })?;
            let is_trait_method = self
                .lookup_module_traits(rec)
                .and_then(|mt| mt.method_to_trait.get(field).cloned());
            let field_key = span.key();
            if let Some((trait_name, method_name)) = is_trait_method {
                let bound = &scheme.trait_bounds[0];
                let inst_bound_ty = super::traits::instantiate_bound_target(bound, &ty_subst);
                let inst_eff = self.instantiated_bound_effect(bound, &row_subst);
                let cid = self.push_wanted_constraint(
                    trait_name,
                    inst_bound_ty,
                    inst_eff,
                    span.clone(),
                    Some(method_name.clone()),
                );
                self.traits.trait_plan
                    .field_method_sites
                    .insert(field_key, (method_name, super::DictExpr::Deferred(cid)));
            } else {
                let mut args = Vec::with_capacity(scheme.trait_bounds.len());
                for bound in &scheme.trait_bounds {
                    let inst_bound_ty = super::traits::instantiate_bound_target(bound, &ty_subst);
                    let inst_eff = self.instantiated_bound_effect(bound, &row_subst);
                    let cid = self.push_wanted_constraint(
                        bound.trait_name.clone(),
                        inst_bound_ty,
                        inst_eff,
                        span.clone(),
                        None,
                    );
                    args.push(super::DictExpr::Deferred(cid));
                }
                self.traits.trait_plan.field_call_sites.insert(field_key, args);
            }
            return Ok(inst_ty);
        }
        if let Ok(tuple_idx) = field.parse::<usize>() {
            let rec_ty = self.infer(rec, eff)?;
            let elem_ty = match self.prune_ty(&rec_ty) {
                Ty::Tuple(elems) => {
                    if let Some(elem) = elems.get(tuple_idx) {
                        elem.clone()
                    } else {
                        return Err(Syntax::error(
                            &format!(
                                "Tuple index `.{}` is out of bounds for {}-element tuple `{}`",
                                tuple_idx,
                                elems.len(),
                                self.resolve_ty(&rec_ty)
                            ),
                            span,
                        ));
                    }
                }
                Ty::Union(members) => {
                    let mut proj_members = Vec::with_capacity(members.len());
                    for m in &members {
                        match self.prune_ty(m) {
                            Ty::Tuple(elems) => {
                                if let Some(elem) = elems.get(tuple_idx) {
                                    proj_members.push(elem.clone());
                                } else {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Tuple index `.{}` is out of bounds for union member `{}`",
                                            tuple_idx,
                                            self.resolve_ty(m)
                                        ),
                                        span,
                                    ));
                                }
                            }
                            _ => {
                                return Err(Syntax::error(
                                    &format!(
                                        "Cannot apply tuple index `.{}` to non-tuple union member `{}`",
                                        tuple_idx,
                                        self.resolve_ty(m)
                                    ),
                                    span,
                                ));
                            }
                        }
                    }
                    Ty::union(proj_members)
                }
                Ty::Var(_) => {
                    return Err(Syntax::error(
                        &format!(
                            "Tuple index `.{0}` requires a known tuple type; annotate the tuple parameter (e.g. `t :: (a, b) -> t.{0}`) or destructure with `(a, b)`",
                            tuple_idx
                        ),
                        span,
                    ));
                }
                _ => {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot apply tuple index `.{}` to non-tuple type `{}`",
                            tuple_idx,
                            self.resolve_ty(&rec_ty)
                        ),
                        span,
                    ));
                }
            };
            if let Some(ref mut st) = self.trackers.side_table {
                st.field_resolutions.insert(
                    span.key(),
                    super::RawFieldResolution::RecordField {
                        field: field.to_string(),
                        ty: elem_ty.clone(),
                    },
                );
            }
            return Ok(elem_ty);
        }
        let rec_ty = self.infer(rec, eff)?;
        let field_ty = self.fresh_ty_var(VarKind::Any);
        let expected = self.fresh_record_var(RecordConstraint::single(
            field.to_string(),
            field_ty.clone(),
        ));
        self.unify(&rec_ty, &expected, span)?;
        self.trackers.field_access_sites
            .push((span.key(), rec_ty, field.to_string()));
        if let Some(ref mut st) = self.trackers.side_table {
            st.field_resolutions.insert(
                span.key(),
                super::RawFieldResolution::RecordField {
                    field: field.to_string(),
                    ty: field_ty.clone(),
                },
            );
        }
        Ok(field_ty)
    }

    pub(super) fn extract_structural_record_fields(
        &mut self,
        ty: &Ty,
        span: &Span,
    ) -> Result<(BTreeMap<String, Ty>, Option<RowVarId>), Syntax> {
        match self.prune_ty(ty) {
            Ty::Named(ref n, ref args) => {
                if let Some((fields, is_sealed)) =
                    self.resolve_named_record_fields(n, args, span)?
                {
                    if is_sealed {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot spread or merge sealed opaque record `{}` outside its defining module",
                                self.resolve_ty(ty)
                            ),
                            span,
                        ));
                    }
                    return Ok((fields, None));
                }
                let open_row = self.fresh_field_row();
                self.unify(ty, &Ty::Record(open_row.clone()), span)?;
                Ok(self.flatten_field_row(&open_row))
            }
            Ty::Record(row) => Ok(self.flatten_field_row(&row)),
            _ => {
                let open_row = self.fresh_field_row();
                self.unify(ty, &Ty::Record(open_row.clone()), span)?;
                Ok(self.flatten_field_row(&open_row))
            }
        }
    }

    fn snapshot_record_constraint_vars(
        &self,
        ty: &Ty,
        explicit_has_vars: &[TyVarId],
    ) -> Vec<(TyVarId, BTreeSet<String>, bool, bool)> {
        let mut out = Vec::new();
        let mut visited = HashSet::new();
        let mut stack = vec![ty.clone()];
        for &v in explicit_has_vars {
            stack.push(Ty::Var(v));
        }
        while let Some(cur) = stack.pop() {
            match self.prune_ty(&cur) {
                Ty::Var(id) => {
                    if !visited.insert(id) {
                        continue;
                    }
                    if let Some(rc) = self.record_constraint_of(id) {
                        let fields: BTreeSet<String> = rc.fields.keys().cloned().collect();
                        out.push((
                            id,
                            fields,
                            rc.homogeneous.is_some(),
                            explicit_has_vars.contains(&id),
                        ));
                        stack.extend(rc.fields.values().cloned());
                        if let Some(ref hom) = rc.homogeneous {
                            stack.push(hom.clone());
                        }
                    }
                }
                Ty::Tuple(xs)
                | Ty::Named(_, xs)
                | Ty::Union(xs)
                | Ty::Intersection(xs) => stack.extend(xs),
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(*e),
                Ty::Map(k, v) => {
                    stack.push(*k);
                    stack.push(*v);
                }
                Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(*arg);
                    stack.push(*ret);
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, _) = self.flatten_field_row(&row);
                    stack.extend(fields.into_values());
                }
                _ => {}
            }
        }
        out
    }

    fn verify_record_constraint_snapshots(
        &self,
        snapshots: &[(TyVarId, BTreeSet<String>, bool, bool)],
        span: &Span,
    ) -> Result<(), Syntax> {
        for (orig_id, declared_fields, had_hom, is_explicit_has) in snapshots {
            match self.prune_ty(&Ty::Var(*orig_id)) {
                Ty::Var(final_id) => {
                    if let Some(final_rc) = self.record_constraint_of(final_id) {
                        for k in final_rc.fields.keys() {
                            if !declared_fields.contains(k) {
                                return Err(Syntax::error(
                                    &format!(
                                        "Binding body requires record field `{}` which is not declared in its type annotation",
                                        k
                                    ),
                                    span,
                                ));
                            }
                        }
                        if !had_hom && final_rc.homogeneous.is_some() {
                            return Err(Syntax::error(
                                "Binding body requires homogeneous record fields which are not declared in its type annotation",
                                span,
                            ));
                        }
                    }
                }
                concrete if *is_explicit_has => {
                    return Err(Syntax::error(
                        &format!(
                            "Annotated record constraint variable was specialized to concrete type `{}` by binding body",
                            self.resolve_ty(&concrete)
                        ),
                        span,
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn infer_type_use(
        &mut self,
        module_expr: &Spanned<SST>,
        imports: &[(String, String)],
    ) -> Result<Ty, Syntax> {
        let mod_path = Self::extract_module_path(&module_expr.item);
        if let Some(mt) = self.lookup_module_traits(module_expr) {
            for (orig_name, local_name) in imports {
                if let Some(tdef) = mt.traits.get(orig_name) {
                    self.insert_scoped_trait_def(local_name.clone(), tdef.clone());
                }
                if let Some(tags) = mt.effect_aliases.get(orig_name) {
                    self.insert_scoped_effect_alias(local_name.clone(), tags.clone());
                }
                if let Some((tdef, ctors)) = mt.types.get(orig_name) {
                    let mut imported_def = tdef.clone();
                    if let (Some((field_name, _kind)), Some((root_sym, ref segs))) =
                        (mt.contracts.get(orig_name), &mod_path)
                    {
                        let acc =
                            super::DictAccess::with_prefix(*root_sym, segs, field_name.clone());
                        match &mut imported_def {
                            super::TypeDef::Contract { check_access, .. } => {
                                *check_access = acc;
                            }
                            super::TypeDef::Record(rec) => {
                                if let Some((ref mut check_access, _)) = rec.contract {
                                    *check_access = acc;
                                }
                            }
                            _ => {}
                        }
                    }
                    self.insert_scoped_canonical_type_def(
                        imported_def.qualified_name().to_string(),
                        imported_def.clone(),
                    );
                    self.insert_scoped_type_def(local_name.clone(), imported_def);
                    for (ctor, _adt) in ctors {
                        self.insert_scoped_ctor_to_adt(ctor.clone(), local_name.clone());
                    }
                }
            }
        }
        Ok(Ty::Unit)
    }

    /// Extracts `(root_sym, path_segments)` from an arbitrary-depth module
    /// projection chain (`m`, `a.b`, `a.b.c`, ...).
    pub(super) fn extract_module_path(expr: &SST) -> Option<(UniqueSymbol, Vec<String>)> {
        let mut rev_segs = Vec::new();
        let mut cur = expr;
        loop {
            match cur {
                SST::Base(Base::Symbol(sym)) => {
                    rev_segs.reverse();
                    return Some((*sym, rev_segs));
                }
                SST::Base(Base::Field(outer, seg)) => {
                    rev_segs.push(seg.clone());
                    cur = &outer.item;
                }
                _ => return None,
            }
        }
    }

    pub(super) fn lookup_module_exports(&self, rec: &Spanned<SST>) -> Option<&super::ModuleExports> {
        let (root_sym, segs) = Self::extract_module_path(&rec.item)?;
        let mut cur = self.scopes.modules.get(&root_sym)?;
        for seg in &segs {
            cur = cur.nested.get(seg)?;
        }
        Some(cur)
    }

    pub(super) fn lookup_module_traits(
        &self,
        rec: &Spanned<SST>,
    ) -> Option<super::ModuleTraitExports> {
        Some(self.lookup_module_exports(rec)?.traits.clone())
    }

    pub(super) fn lookup_module_field_scheme(&self, rec: &Spanned<SST>, field: &str) -> Option<Scheme> {
        self.lookup_module_exports(rec)?.schemes.get(field).cloned()
    }

    pub(super) fn register_effect_decl(&mut self, sym: UniqueSymbol, name: &str, span: &Span) {
        if let Some(existing) = self.scopes.env.get(&sym).cloned() {
            if let Ty::EffectHandle { tag, .. } = &existing.ty {
                self.insert_scoped_effect_tag_by_name(name.to_string(), tag.clone());
            }
            return;
        }
        let tag = self.fresh_effect_tag(name.to_string());
        if let Some(scope) = self.effects.effect_scope_stack.last_mut() {
            scope.push(tag.clone());
        }
        self.insert_scoped_effect_tag_by_name(name.to_string(), tag.clone());
        let is_builtin = span.source().is_builtin_std();
        let is_std_par = name == "Par-Map" && is_builtin;
        if is_std_par {
            // `std.par`'s `Par-Map` is parametrically polymorphic with a strictly
            // pure callback: `forall a b. ((a -> b), [a]) -> [b]`.
            self.arena.level += 1;
            let a = self.fresh_ty_var(VarKind::Any);
            let b = self.fresh_ty_var(VarKind::Any);
            let eff_ty = Ty::EffectHandle {
                tag: tag.clone(),
                arg: Box::new(Ty::Tuple(vec![
                    Ty::Function {
                        arg: Box::new(a.clone()),
                        ret: Box::new(b.clone()),
                        effect: EffectRow::Empty,
                    },
                    Ty::List(Box::new(a)),
                ])),
                ret: Box::new(Ty::List(Box::new(b))),
            };
            self.arena.level -= 1;
            let scheme = self.generalize_unbounded(&eff_ty);
            self.effects.poly_effect_schemes.insert(tag, scheme.clone());
            self.scopes.env.insert(sym, scheme);
            return;
        }
        let arg = self.fresh_ty_var(VarKind::Any);
        let ret = self.fresh_ty_var(VarKind::Any);
        if !is_builtin {
            self.effects.effect_tag_handles
                .insert(tag.clone(), (arg.clone(), ret.clone(), span.clone()));
        }
        let eff_ty = Ty::EffectHandle {
            tag,
            arg: Box::new(arg),
            ret: Box::new(ret),
        };
        self.scopes.env.insert(sym, Scheme::mono(eff_ty));
    }

    pub(super) fn infer_block(
        &mut self,
        stmts: &[Spanned<SST>],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if stmts.is_empty() {
            return Ok(Ty::Unit);
        }
        let is_root = core::mem::replace(&mut self.effects.in_root_block, false);
        let pre_mut_syms: Vec<UniqueSymbol> = if !is_root && !self.scopes.mutable_symbols.is_empty() {
            self.scopes.mutable_symbols
                .iter()
                .filter(|s| self.scopes.env.contains_key(s))
                .copied()
                .collect()
        } else {
            Vec::new()
        };
        if !is_root {
            self.effects.effect_scope_stack.push(Vec::new());
        }
        let res = self.infer_block_inner(stmts, eff);
        let local_tags = if !is_root {
            self.effects.effect_scope_stack.pop().unwrap_or_default()
        } else {
            Vec::new()
        };
        let last_ty = res?;
        if !is_root {
            self.check_no_escaping_local_effects(local_tags, &last_ty, eff, &pre_mut_syms, span)?;
        }
        Ok(last_ty)
    }

    pub(super) fn infer_block_inner(
        &mut self,
        stmts: &[Spanned<SST>],
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        if stmts.is_empty() {
            return Ok(Ty::Unit);
        }

        // Pre-register `effect` declarations in this block BEFORE validating
        // `effect Alias = (...)` and `type` declarations so aliases resolve
        // against the exact same generative `EffectTag`.
        for stmt in stmts {
            if let SST::Base(Base::Effect(sym, name)) = &stmt.item {
                self.register_effect_decl(*sym, name, &stmt.span);
            }
        }
        for stmt in stmts {
            if let SST::Base(Base::EffectAlias(name, row)) = &stmt.item {
                self.register_effect_alias(name, row, &stmt.span)?;
            }
        }

        // Pre-register all `type` declarations in this block so mutually
        // recursive ADTs and forward type references resolve cleanly, while
        // preserving each declaration's exact provenance-qualified name for
        // pass 2 so no declaration ever gets re-numbered or overwrites an
        // outer same-named nominal type.
        let mut block_type_qnames: HashMap<crate::common::SpanKey, String> = HashMap::new();
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                let qname = self.register_type_decl(td, &stmt.span)?;
                block_type_qnames.insert(stmt.span.key(), qname);
            }
        }
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.validate_type_decl(td, &stmt.span)?;
            }
        }

        // Pre-bind any forward-referenced top-level symbols in this block (such
        // as mutually recursive `even`/`odd` functions) at `level + 1` so they
        // can reference each other and still generalize cleanly together.
        let mut defined_at: HashMap<UniqueSymbol, usize> = HashMap::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            if let SST::Base(Base::Assign(pat, _)) = &stmt.item {
                if let Some(sym) = single_pattern_sym(&pat.item) {
                    defined_at.entry(sym).or_insert(idx);
                }
            }
        }

        let mut forward_syms: HashSet<UniqueSymbol> = HashSet::new();
        for (idx, stmt) in stmts.iter().enumerate() {
            let mut refs = HashSet::new();
            collect_sst_refs(stmt, &mut refs);
            for r in refs {
                if let Some(&def_idx) = defined_at.get(&r) {
                    if idx < def_idx {
                        forward_syms.insert(r);
                    }
                }
            }
        }

        let mut forward_group_active = false;
        let mut forward_pending_gen: Vec<(UniqueSymbol, Ty)> = Vec::new();
        let mut forward_pending_syms: HashSet<UniqueSymbol> = HashSet::new();
        let mut forward_clamped_syms: Vec<UniqueSymbol> = Vec::new();
        let mut remaining_forward_defs = forward_syms.len();
        let forward_wanted_len = (
            self.traits.wanted_stack.last().map_or(0, Vec::len),
            self.traits.smartmatch_stack.last().map_or(0, Vec::len),
        );

        if !forward_syms.is_empty() {
            forward_group_active = true;
            self.arena.level += 1;
            for &sym in &forward_syms {
                let placeholder = self.fresh_ty_var(VarKind::Any);
                self.scopes.env.insert(sym, Scheme::mono(placeholder));
            }
        }

        let mut last_ty = Ty::Unit;
        for stmt in stmts {
            if forward_group_active {
                if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                    if let Some(sym) = single_pattern_sym(&pat.item) {
                        if forward_syms.remove(&sym) {
                            let existing = self.scopes.env[&sym].ty.clone();
                            let rhs_ty = if let Pattern::Typed(_, ann) = &pat.item {
                                self.push_ann_scope(HashMap::new());
                                let ann_ty = self.resolve_type_expr(ann);
                                self.pop_ann_scope();
                                let ann_ty = ann_ty?;
                                let ty = if self.ty_needs_bidirectional(&ann_ty) {
                                    self.check_expr(expr, &ann_ty, eff)?;
                                    ann_ty
                                } else {
                                    let inferred = self.infer(expr, eff)?;
                                    if self.ty_needs_bidirectional(&inferred) {
                                        self.check_subtype(&inferred, &ann_ty, &ann.span)?;
                                        ann_ty
                                    } else {
                                        self.unify(&inferred, &ann_ty, &ann.span)?;
                                        ann_ty
                                    }
                                };
                                let checks = self.contract_chain_for_type_expr(&ann.item, true);
                                if !checks.is_empty() {
                                    self.add_contract_condition_effect(eff, &pat.span)?;
                                    self.traits.trait_plan
                                        .contract_assign_sites
                                        .insert(pat.span.key(), checks);
                                }
                                self.attach_fn_type_contracts(expr, &ann.item, &ty, &ann.span)?;
                                ty
                            } else {
                                self.infer(expr, eff)?
                            };
                            self.unify(&existing, &rhs_ty, &stmt.span)?;
                            if pat.span.source().is_builtin_std() {
                                self.register_builtin_std_binding(sym, pat.span.source().path_str());
                            }
                            if is_non_expansive(expr, &self.scopes.mutable_symbols)
                                && !self.scopes.mutable_symbols.contains(&sym)
                            {
                                forward_pending_gen.push((sym, existing));
                                forward_pending_syms.insert(sym);
                            } else {
                                self.clamp_levels(&existing, self.arena.level - 1);
                                forward_clamped_syms.push(sym);
                            }
                            let mut rhs_bound = Vec::new();
                            collect_non_scoped_bound_syms(&expr.item, &mut rhs_bound);
                            for bsym in rhs_bound {
                                if bsym != sym
                                    && !forward_pending_syms.contains(&bsym)
                                    && !forward_syms.contains(&bsym)
                                {
                                    if let Some(sch) = self.scopes.env.get(&bsym).cloned() {
                                        self.clamp_scheme_free_levels(&sch, self.arena.level - 1);
                                    }
                                    forward_clamped_syms.push(bsym);
                                }
                            }
                            remaining_forward_defs -= 1;
                            if remaining_forward_defs == 0 {
                                self.arena.level -= 1;
                                forward_group_active = false;
                                self.clamp_wanted_from(forward_wanted_len);
                                for csym in forward_clamped_syms.drain(..) {
                                    if !forward_pending_syms.contains(&csym) {
                                        if let Some(sch) = self.scopes.env.get(&csym).cloned() {
                                            self.clamp_scheme_free_levels(&sch, self.arena.level);
                                        }
                                    }
                                }
                                for (gsym, gty) in forward_pending_gen.drain(..) {
                                    let scheme = self.generalize_checked(&gty, &stmt.span)?;
                                    self.scopes.env.insert(gsym, scheme);
                                }
                                forward_pending_syms.clear();
                            }
                            last_ty = Ty::Unit;
                            continue;
                        }
                    }
                }
            }

            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                if let Some(qname) = block_type_qnames.get(&stmt.span.key()) {
                    self.register_type_decl_with_qname(td, &stmt.span, qname)?;
                } else {
                    let _ = self.register_type_decl(td, &stmt.span)?;
                }
                self.validate_type_decl(td, &stmt.span)?;
                self.infer_contract_decl(td, eff, &stmt.span)?;
                last_ty = Ty::Unit;
                continue;
            }

            last_ty = self.infer(stmt, eff)?;

            // Any binding introduced while a forward-reference group is active was
            // inferred at `level + 1` and may share placeholder type variables with
            // `forward_syms`. Re-generalize unconstrained non-expansive single-symbol
            // bindings alongside `forward_pending_gen` once the group closes, and clamp
            // every other binding introduced in the enclosing block scope (including
            // compound patterns, RHS blocks, ascriptions, conditions, scrutinees, and
            // arbitrary subexpressions) down to `level` so no unquantified `level + 1`
            // variable can leak and generalize unsoundly across `mut` bindings.
            if forward_group_active {
                let mut promoted_sym: Option<UniqueSymbol> = None;
                if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                    if let Some(sym) = single_pattern_sym(&pat.item) {
                        if let Some(sch) = self.scopes.env.get(&sym).cloned() {
                            if sch.trait_bounds.is_empty()
                                && is_non_expansive(expr, &self.scopes.mutable_symbols)
                                && !self.scopes.mutable_symbols.contains(&sym)
                            {
                                forward_pending_gen.push((sym, sch.ty));
                                forward_pending_syms.insert(sym);
                                promoted_sym = Some(sym);
                            }
                        }
                    }
                }
                let mut stmt_bound = Vec::new();
                collect_non_scoped_bound_syms(&stmt.item, &mut stmt_bound);
                for bsym in stmt_bound {
                    if Some(bsym) == promoted_sym
                        || forward_pending_syms.contains(&bsym)
                        || forward_syms.contains(&bsym)
                    {
                        continue;
                    }
                    if let Some(sch) = self.scopes.env.get(&bsym).cloned() {
                        self.clamp_scheme_free_levels(&sch, self.arena.level - 1);
                    }
                    forward_clamped_syms.push(bsym);
                }
            }
        }

        if forward_group_active {
            self.arena.level -= 1;
            self.clamp_wanted_from(forward_wanted_len);
            for csym in forward_clamped_syms.drain(..) {
                if let Some(sch) = self.scopes.env.get(&csym).cloned() {
                    self.clamp_scheme_free_levels(&sch, self.arena.level);
                }
            }
        }

        Ok(last_ty)
    }

    /// Clamps type and effect variables referenced by wanted trait constraints
    /// and deferred smartmatch sites pushed since `prev_lens` down to
    /// `self.arena.level`.
    ///
    /// Used before generalization on binding forms that cannot attach per-symbol
    /// dictionary parameters (compound pattern destructuring and forward-referenced
    /// mutually recursive groups) so constrained variables remain monomorphic and
    /// unify cleanly at downstream call sites.
    fn clamp_wanted_from(&mut self, prev_lens: (usize, usize)) {
        let (prev_wanted_len, prev_sm_len) = prev_lens;
        let new_constraints: Vec<(Ty, Option<EffectRow>)> = self
            .traits
            .wanted_stack
            .last()
            .map(|w| {
                w.get(prev_wanted_len..)
                    .unwrap_or(&[])
                    .iter()
                    .map(|wc| (wc.ty.clone(), wc.effect.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (wty, weff) in new_constraints {
            self.clamp_levels(&wty, self.arena.level);
            if let Some(er) = weff {
                let (_, tail) = self.flatten_effect_row(&er);
                if let Some(rv) = tail {
                    self.lower_row_var_level(rv, self.arena.level);
                }
            }
        }
        let new_sm: Vec<(Ty, Ty, EffectRow)> = self
            .traits
            .smartmatch_stack
            .last()
            .map(|s| {
                s.get(prev_sm_len..)
                    .unwrap_or(&[])
                    .iter()
                    .map(|sm| (sm.lhs_ty.clone(), sm.rhs_ty.clone(), sm.eff.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (lty, rty, er) in new_sm {
            self.clamp_levels(&lty, self.arena.level);
            self.clamp_levels(&rty, self.arena.level);
            let (_, tail) = self.flatten_effect_row(&er);
            if let Some(rv) = tail {
                self.lower_row_var_level(rv, self.arena.level);
            }
        }
    }

    pub(super) fn infer_assign(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        // Special case: `use m.{a, b}` lowered to `Pattern::Record` over a
        // statically known module preserves each exported symbol's polymorphic
        // `Scheme`
        if let Pattern::Record {
            name: None,
            fields: ref field_pats,
            ..
        } = pat.item
        {
            if let Some(mod_exports) = self.lookup_module_exports(expr).cloned() {
                let mut all_symbol_pats = true;
                for (field, sub_pat) in field_pats {
                    if !matches!(sub_pat.item, Pattern::Symbol(_))
                        || !mod_exports.schemes.contains_key(field)
                    {
                        all_symbol_pats = false;
                        break;
                    }
                }
                if all_symbol_pats {
                    let mod_path = Self::extract_module_path(&expr.item);
                    let mt = &mod_exports.traits;
                    let mut imported_trait_names: HashSet<String> = HashSet::new();
                    for (field, sub_pat) in field_pats {
                        if let Pattern::Symbol(local_sym) = sub_pat.item {
                            let scheme = mod_exports.schemes[field].clone();
                            let bound_trait_names: Vec<String> = scheme
                                .trait_bounds
                                .iter()
                                .map(|b| b.trait_name.clone())
                                .collect();
                            if let Ty::EffectHandle { ref tag, .. } = scheme.ty {
                                let local_eff_name = self
                                    .scopes
                                    .symbol_names
                                    .get(&local_sym)
                                    .cloned()
                                    .unwrap_or_else(|| field.clone());
                                self.insert_scoped_effect_tag_by_name(local_eff_name, tag.clone());
                            }
                            self.scopes.env.insert(local_sym, scheme);
                            if self.is_std_map_module_expr(expr) {
                                match field.as_str() {
                                    "map-get-in" | "get-in" => {
                                        self.scopes.std_map_path_fns.insert(local_sym, 1);
                                    }
                                    "map-assoc-in" | "assoc-in" => {
                                        self.scopes.std_map_path_fns.insert(local_sym, 2);
                                    }
                                    "map-update-in" | "update-in" => {
                                        self.scopes.std_map_path_fns.insert(local_sym, 3);
                                    }
                                    "deep-merge" => {
                                        self.scopes.std_map_path_fns.insert(local_sym, 4);
                                    }
                                    _ => {}
                                }
                            }
                            if let Some(tdef) = mt.traits.get(field) {
                                let local_trait_name = self
                                    .scopes
                                    .symbol_names
                                    .get(&local_sym)
                                    .cloned()
                                    .unwrap_or_else(|| field.clone());
                                self.insert_scoped_trait_def(local_trait_name.clone(), tdef.clone());
                                if tdef.name != local_trait_name {
                                    self.insert_scoped_trait_def(tdef.name.clone(), tdef.clone());
                                }
                                imported_trait_names.insert(tdef.name.clone());
                            }
                            if let Some((tname, mname)) = mt.method_to_trait.get(field) {
                                if let Some(tdef) = mt.traits.get(tname) {
                                    self.insert_scoped_trait_def(tdef.name.clone(), tdef.clone());
                                }
                                self.traits.trait_method_syms
                                    .insert(local_sym, (tname.clone(), mname.clone()));
                                imported_trait_names.insert(tname.clone());
                            }
                            // When importing a constrained function (e.g. `use std.fmt.{ fmt-kv }`
                            // or `use std.pred.{ matches }`), bring the module's impls for its
                            // bound traits into scope so callers can use it without extra boilerplate.
                            for bname in &bound_trait_names {
                                if let Some(tdef) = mt.traits.get(bname) {
                                    self.insert_scoped_trait_def(tdef.name.clone(), tdef.clone());
                                }
                                imported_trait_names.insert(bname.clone());
                            }
                            // Also bring `Accepts` impls exported by the imported module into scope
                            // so `val ~~ pat` works immediately after `use std.pred.{ in-range }`.
                            if mt.impls.iter().any(|i| i.trait_name == "Accepts") {
                                imported_trait_names.insert("Accepts".to_string());
                            }
                            // Propagate arbitrary-depth nested submodule exports if imported.
                            if let Some(sub_mod) = mod_exports.nested.get(field) {
                                self.scopes.modules.insert(local_sym, sub_mod.clone());
                            }
                        }
                    }
                    // Import lexical `impl` dictionaries exported by the module,
                    // deduplicating identical `(ModuleId, dict_field)` diamond origins
                    // while rejecting genuinely overlapping impls from distinct modules
                    // even when the trait name itself was not explicitly imported.
                    let _ = &imported_trait_names;
                    for imp in &mt.impls {
                        let bound_local_sym = field_pats.iter().find_map(|(fname, fpat)| {
                            if fname == &imp.dict_field_name {
                                match fpat.item {
                                    Pattern::Symbol(sym) => Some(sym),
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        });
                        let access = if let Some(local_sym) = bound_local_sym {
                            super::DictAccess::Local(local_sym)
                        } else if let Some((root_sym, ref segs)) = mod_path {
                            super::DictAccess::with_prefix(
                                root_sym,
                                segs,
                                imp.dict_field_name.clone(),
                            )
                        } else {
                            imp.access.clone()
                        };
                        let imported_imp = super::ImplDef {
                            access,
                            ..imp.clone()
                        };
                        let same_origin = self.traits.impl_defs.iter().any(|e| {
                            e.trait_name == imported_imp.trait_name
                                && if imported_imp.origin.0
                                    != crate::compiler::interface::ModuleId::LOCAL
                                {
                                    e.origin == imported_imp.origin
                                } else {
                                    e.origin.0 == crate::compiler::interface::ModuleId::LOCAL
                                        && e.dict_field_name == imported_imp.dict_field_name
                                        && e.target_template == imported_imp.target_template
                                }
                        });
                        if same_origin {
                            if bound_local_sym.is_some() {
                                if let Some(reexp) = self.traits.reexported_impls_stack.last_mut() {
                                    reexp.push(imported_imp);
                                }
                            }
                            continue;
                        }
                        for existing in &self.traits.impl_defs {
                            if existing.trait_name == imported_imp.trait_name
                                && self.impl_targets_overlap(
                                    &existing.target_template,
                                    existing.param_count,
                                    &imported_imp.target_template,
                                    imported_imp.param_count,
                                )
                            {
                                return Err(Syntax::error(
                                    &format!(
                                        "Conflicting `impl` of trait `{}` for `{}` imported from distinct modules",
                                        imported_imp.trait_name,
                                        imported_imp.target_template
                                    ),
                                    &pat.span,
                                ));
                            }
                        }
                        self.traits.impl_defs.push(imported_imp);
                    }
                    // Propagate module-exported boundary contract access paths for
                    // contract checker fields explicitly bound by this import,
                    // matching by qualified provenance (covering renamed imports
                    // like `use a.{ Pos as BigPos }`) and binding `DictAccess::Local`
                    // whenever the checker field was destructured into a fresh local.
                    for (cname, (field_name, _kind)) in &mt.contracts {
                        let bound_local_sym = field_pats.iter().find_map(|(fname, fpat)| {
                            if fname == field_name {
                                match fpat.item {
                                    Pattern::Symbol(sym) => Some(sym),
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        });
                        let Some(access) = bound_local_sym.map(super::DictAccess::Local).or_else(
                            || {
                                if field_pats.iter().any(|(fname, _)| fname == field_name) {
                                    mod_path.as_ref().map(|(root_sym, segs)| {
                                        super::DictAccess::with_prefix(
                                            *root_sym,
                                            segs,
                                            field_name.clone(),
                                        )
                                    })
                                } else {
                                    None
                                }
                            },
                        ) else {
                            continue;
                        };
                        let Some((exported_tdef, _)) = mt.types.get(cname) else {
                            continue;
                        };
                        let matching_locals: Vec<(String, super::TypeDef)> = self
                            .scopes
                            .type_defs
                            .iter()
                            .filter(|(_, cur_tdef)| {
                                cur_tdef.qualified_name() == exported_tdef.qualified_name()
                            })
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        for (local_tname, mut updated) in matching_locals {
                            let changed = match &mut updated {
                                super::TypeDef::Contract { check_access, .. } => {
                                    *check_access = access.clone();
                                    true
                                }
                                super::TypeDef::Record(rec) => {
                                    if let Some((ref mut check_access, _)) = rec.contract {
                                        *check_access = access.clone();
                                        true
                                    } else {
                                        false
                                    }
                                }
                                _ => false,
                            };
                            if changed {
                                self.insert_scoped_type_def(local_tname, updated);
                            }
                        }
                    }
                    return Ok(());
                }
            }
        }

        // Case 1: Single symbol binding (`x = expr`, `x: T = expr`, `mut x = expr`, or `x := expr`).
        let single_sym_and_ann: Option<(UniqueSymbol, Option<&Spanned<TypeExpr>>)> = match &pat.item
        {
            Pattern::Symbol(sym) => Some((*sym, None)),
            Pattern::Typed(inner, ty_ann) => match &inner.item {
                Pattern::Symbol(sym) => Some((*sym, Some(ty_ann))),
                _ => None,
            },
            _ => None,
        };
        if let Some((sym, ty_ann)) = single_sym_and_ann {
            // Re-assignment of an existing `mut` variable (`x := expr`).
            if let Some(existing) = self.scopes.env.get(&sym).cloned() {
                if self.ty_contains_union(&existing.ty) {
                    self.check_expr(expr, &existing.ty, eff)?;
                    if let Some(ann) = ty_ann {
                        let ann_ty = self.resolve_type_expr(ann)?;
                        self.check_subtype(&existing.ty, &ann_ty, &ann.span)?;
                    }
                } else {
                    let rhs_ty = self.infer(expr, eff)?;
                    if let Some(ann) = ty_ann {
                        let ann_ty = self.resolve_type_expr(ann)?;
                        self.unify(&rhs_ty, &ann_ty, &ann.span)?;
                    }
                    if self.ty_needs_bidirectional(&existing.ty)
                        || self.ty_needs_bidirectional(&rhs_ty)
                    {
                        self.check_subtype(&rhs_ty, &existing.ty, &pat.span)?;
                    } else {
                        self.unify(&existing.ty, &rhs_ty, &pat.span)?;
                    }
                }
                let mut checks = self
                    .scopes
                    .mut_sym_contracts
                    .get(&sym)
                    .cloned()
                    .unwrap_or_default();
                if let Some(ann) = ty_ann {
                    for c in self.contract_chain_for_type_expr(&ann.item, true) {
                        if !checks.iter().any(|(n, _)| n == &c.0) {
                            checks.push(c);
                        }
                    }
                }
                if !checks.is_empty() {
                    self.add_contract_condition_effect(eff, &pat.span)?;
                    self.traits.trait_plan
                        .contract_assign_sites
                        .insert(pat.span.key(), checks);
                }
                return Ok(());
            }

            let is_mut = self.scopes.mutable_symbols.contains(&sym);
            // Preserve polymorphic schemes when re-binding a statically known
            // module field (`f = m.id`, synthetic prelude/dep rebinds, or REPL
            // wrapper `assert-eq = __repl_env.assert-eq`).
            if !is_mut && ty_ann.is_none() {
                if let SST::Base(Base::Field(rec, field)) = &expr.item {
                    if let Some(mod_exports) = self.lookup_module_exports(rec).cloned() {
                        if let Some(field_scheme) = mod_exports.schemes.get(field).cloned() {
                            if field_scheme.trait_bounds.is_empty()
                                || pat.span.source().is_builtin_std()
                            {
                                if pat.span.source().is_builtin_std() {
                                    self.register_builtin_std_binding(
                                        sym,
                                        pat.span.source().path_str(),
                                    );
                                }
                                if let Some((tname, mname)) =
                                    mod_exports.traits.method_to_trait.get(field)
                                {
                                    self.traits.trait_method_syms
                                        .insert(sym, (tname.clone(), mname.clone()));
                                }
                                if let Some(sub) = mod_exports.nested.get(field) {
                                    self.scopes.modules.insert(sym, sub.clone());
                                }
                                self.scopes.env.insert(sym, field_scheme);
                                return Ok(());
                            }
                        }
                    }
                }
            }
            let assign_contract_checks = ty_ann
                .map(|ann| self.contract_chain_for_type_expr(&ann.item, true))
                .unwrap_or_default();
            let non_exp = !is_mut
                && assign_contract_checks.is_empty()
                && is_non_expansive(expr, &self.scopes.mutable_symbols);

            // Check for direct self-recursion (`f = pat -> ... f ...`).
            let mut rhs_refs = HashSet::new();
            collect_sst_refs(expr, &mut rhs_refs);
            let is_self_rec = rhs_refs.contains(&sym);

            if non_exp {
                self.arena.level += 1;
            }
            self.push_ann_scope(HashMap::new());
            let (ann_spec, explicit_bounds, ann_record_snapshots) = match ty_ann {
                Some(ann) => {
                    let (t, bounds, explicit_has_vars) =
                        self.resolve_maybe_constrained_type(ann)?;
                    let snaps = self.snapshot_record_constraint_vars(&t, &explicit_has_vars);
                    (Some((t, ann)), bounds, snaps)
                }
                None => (None, Vec::new(), Vec::new()),
            };
            let prev_givens_len = self.traits.given_dicts.len();
            let mut explicit_bounds_with_syms: Vec<(crate::common::TraitBound, UniqueSymbol)> =
                Vec::with_capacity(explicit_bounds.len());
            for bound in &explicit_bounds {
                let p_sym = UniqueSymbol(self.traits.next_synthetic_sym);
                self.traits.next_synthetic_sym += 1;
                let given_eff = if let Some(ev) = bound.eff_var {
                    Some(EffectRow::Var(ev))
                } else if self
                    .traits
                    .trait_defs
                    .get(&bound.trait_name)
                    .is_some_and(|td| td.has_effect_param)
                {
                    Some(EffectRow::Empty)
                } else {
                    None
                };
                explicit_bounds_with_syms.push((bound.clone(), p_sym));
                self.traits.given_dicts.push(super::GivenDict {
                    trait_name: bound.trait_name.clone(),
                    target_ty: bound.target_ty(),
                    effect: given_eff,
                    expr: super::DictExpr::LocalParam(p_sym),
                });
            }
            self.push_wanted_frame();

            let placeholder = if is_self_rec {
                let v = ann_spec
                    .as_ref()
                    .map(|(t, _)| t.clone())
                    .unwrap_or_else(|| self.fresh_ty_var(VarKind::Any));
                self.scopes.env.insert(sym, Scheme::mono(v.clone()));
                Some(v)
            } else {
                None
            };

            let bidirectional_target: Option<(Ty, &Spanned<TypeExpr>)> =
                ann_spec.as_ref().and_then(|(t, ann)| {
                    let needs = self.ty_needs_bidirectional(t)
                        || (matches!(self.prune_ty(t), Ty::Int | Ty::Bool | Ty::String)
                            && matches!(
                                &expr.item,
                                SST::Base(
                                    Base::Block(_)
                                        | Base::If(..)
                                        | Base::Match(..)
                                        | Base::List(_)
                                ) | SST::ScopedHandle(_)
                                    | SST::ScopedRestart(_)
                            ));
                    needs.then(|| (t.clone(), *ann))
                });

            // Track static module polymorphic export schemes and trait exports when `m = mod { ... }`.
            let infer_rhs_res: Result<(Ty, Option<super::ModuleExports>), Syntax> =
                if let Some((target_ann, ann)) = bidirectional_target.as_ref() {
                    let prev_spans = self.trackers.pending_inter_arm_spans.take();
                    if let TypeExpr::Intersection(arm_exprs) = &ann.item {
                        self.trackers.pending_inter_arm_spans =
                            Some(arm_exprs.iter().map(|a| a.span.clone()).collect());
                    }
                    let res = self
                        .check_expr(expr, target_ann, eff)
                        .map(|()| (target_ann.clone(), None));
                    self.trackers.pending_inter_arm_spans = prev_spans;
                    res
                } else {
                    match &expr.item {
                        SST::ScopedModule(sm) => self
                            .infer_module_detailed(sm, eff, true)
                            .map(|(ty, exports)| (ty, Some(exports))),
                        SST::Base(Base::Symbol(_)) | SST::Base(Base::Field(_, _)) => {
                            let existing_mod = self.lookup_module_exports(expr).cloned();
                            self.infer(expr, eff).map(|ty| (ty, existing_mod))
                        }
                        _ => self.infer(expr, eff).map(|ty| (ty, None)),
                    }
                };
            self.pop_ann_scope();

            let (rhs_ty, mod_exports_out) = match infer_rhs_res {
                Ok(v) => v,
                Err(err) => {
                    self.traits.given_dicts.truncate(prev_givens_len);
                    let _ = self.pop_wanted_frame();
                    if non_exp {
                        self.arena.level -= 1;
                    }
                    return Err(err);
                }
            };
            let (mut rhs_wanted, rhs_smartmatches) = self.pop_wanted_frame();

            let unify_res: Result<Ty, Syntax> = (|| {
                let final_ty = if bidirectional_target.is_none() {
                    if let Some((ann, ann_node)) = ann_spec {
                        if self.ty_needs_bidirectional(&rhs_ty) {
                            self.check_subtype(&rhs_ty, &ann, &ann_node.span)?;
                            ann
                        } else {
                            self.unify(&rhs_ty, &ann, &ann_node.span)?;
                            ann
                        }
                    } else {
                        rhs_ty
                    }
                } else {
                    rhs_ty
                };
                if let Some(p) = placeholder {
                    self.unify(&p, &final_ty, &pat.span)?;
                }
                if !ann_record_snapshots.is_empty() {
                    let check_span = ty_ann.map(|a| &a.span).unwrap_or(&pat.span);
                    self.verify_record_constraint_snapshots(&ann_record_snapshots, check_span)?;
                }
                Ok(final_ty)
            })();
            let final_ty = match unify_res {
                Ok(t) => t,
                Err(err) => {
                    self.traits.given_dicts.truncate(prev_givens_len);
                    if non_exp {
                        self.arena.level -= 1;
                    }
                    return Err(err);
                }
            };

            // Enforce boundary contracts on the binding's value or function signature.
            let contract_res: Result<(), Syntax> = (|| {
                if !assign_contract_checks.is_empty() {
                    self.add_contract_condition_effect(eff, &pat.span)?;
                    self.traits.trait_plan
                        .contract_assign_sites
                        .insert(pat.span.key(), assign_contract_checks.clone());
                    if is_mut {
                        self.scopes.mut_sym_contracts.insert(sym, assign_contract_checks);
                    }
                }
                if let Some(ann) = ty_ann {
                    self.attach_fn_type_contracts(expr, &ann.item, &final_ty, &ann.span)?;
                }
                Ok(())
            })();
            if let Err(err) = contract_res {
                self.traits.given_dicts.truncate(prev_givens_len);
                if non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }

            let pending_smartmatches = match self.drain_resolved_smartmatches(
                rhs_smartmatches,
                &mut rhs_wanted,
                true,
            ) {
                Ok(pending) => pending,
                Err(err) => {
                    self.traits.given_dicts.truncate(prev_givens_len);
                    if non_exp {
                        self.arena.level -= 1;
                    }
                    return Err(err);
                }
            };

            if let Err(err) = self.improve_wanted_slice(&rhs_wanted) {
                self.traits.given_dicts.truncate(prev_givens_len);
                if non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }

            if non_exp {
                let outer_level = self.arena.level - 1;
                let pre_gen_sm_res: Result<(), Syntax> = (|| {
                    let mut worklist = pending_smartmatches;
                    let mut bubble_up: Vec<super::traits::DeferredSmartMatch> = Vec::new();
                    loop {
                        let remaining =
                            self.drain_resolved_smartmatches(worklist, &mut rhs_wanted, true)?;
                        if remaining.is_empty() {
                            break;
                        }
                        let mut made_progress = false;
                        let mut next_round: Vec<super::traits::DeferredSmartMatch> = Vec::new();
                        for sm in remaining {
                            let pruned_rhs = self.prune_ty(&sm.rhs_ty);
                            let pruned_lhs = self.prune_ty(&sm.lhs_ty);
                            if !matches!(pruned_rhs, Ty::Var(_)) {
                                // Concrete or compound RHS (e.g., ambiguous `Accepts`):
                                // if an earlier unification in this loop made it concrete,
                                // retry locally; otherwise bubble up clamped to `outer_level`.
                                if !self.resolve_concrete_smartmatch_into_wanted(
                                    &sm,
                                    Some(&mut rhs_wanted),
                                    true,
                                )? {
                                    if ty_ann.is_some()
                                        && matches!(pruned_lhs, Ty::Var(lid) if self.is_ty_var_above_level(lid, outer_level) && self.ty_mentions_var(&final_ty, lid))
                                    {
                                        if let Some((_, has_eff)) =
                                            self.accepts_trait_arity_and_eff()
                                        {
                                            let wanted_eff = has_eff.then(|| sm.eff.clone());
                                            let cid = self.push_wanted_constraint_to(
                                                "Accepts".to_string(),
                                                Ty::Tuple(vec![pruned_rhs, pruned_lhs]),
                                                wanted_eff,
                                                sm.span.clone(),
                                                Some("accepts".to_string()),
                                                Some(&mut rhs_wanted),
                                            );
                                            self.record_smartmatch_site(
                                                sm.span.key(),
                                                super::DictExpr::Deferred(cid),
                                            );
                                            continue;
                                        }
                                    }
                                    bubble_up.push(sm);
                                } else {
                                    made_progress = true;
                                }
                                continue;
                            }
                            let Ty::Var(rhs_id) = pruned_rhs else {
                                unreachable!();
                            };
                            // 1. Always bubble outer-scoped RHS variables upward
                            //    (regardless of explicit type annotations on this inner binding).
                            if !self.is_ty_var_above_level(rhs_id, outer_level) {
                                bubble_up.push(sm);
                                continue;
                            }
                            // 2. Local RHS variable:
                            if let Ty::Var(lhs_id) = pruned_lhs {
                                if lhs_id == rhs_id {
                                    self.clear_smartmatch_site(sm.span.key());
                                    let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                                    let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                                    self.unify(&w_lt, &w_rt, &sm.span)?;
                                    made_progress = true;
                                    continue;
                                }
                                if self.is_ty_var_above_level(lhs_id, outer_level)
                                    && self.ty_mentions_var(&final_ty, rhs_id)
                                    && self.ty_mentions_var(&final_ty, lhs_id)
                                {
                                    if let Some((_, has_eff)) = self.accepts_trait_arity_and_eff()
                                    {
                                        // Emit `Accepts (rhs, lhs)` uniformly for both
                                        // unannotated and explicitly annotated bindings:
                                        // - Unannotated bindings generalize `Accepts b a => ...`
                                        // - Explicit `Accepts b a => ...` satisfies via `given_dicts`
                                        // - Explicit annotations omitting `Accepts` are rejected
                                        //   uniformly by `resolve_wanted_for_scope`.
                                        let wanted_eff = has_eff.then(|| sm.eff.clone());
                                        let cid = self.push_wanted_constraint_to(
                                            "Accepts".to_string(),
                                            Ty::Tuple(vec![Ty::Var(rhs_id), Ty::Var(lhs_id)]),
                                            wanted_eff,
                                            sm.span.clone(),
                                            Some("accepts".to_string()),
                                            Some(&mut rhs_wanted),
                                        );
                                        self.record_smartmatch_site(
                                            sm.span.key(),
                                            super::DictExpr::Deferred(cid),
                                        );
                                    } else {
                                        self.clear_smartmatch_site(sm.span.key());
                                        let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                                        let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                                        self.unify(&w_lt, &w_rt, &sm.span)?;
                                        made_progress = true;
                                    }
                                    continue;
                                }
                            }
                            // 3. Local RHS with concrete or outer-scope LHS (`p -> 42 ~~ p`):
                            //    - Under an explicit type annotation mentioning `rhs_id`
                            //      (e.g. `f :: a -> Bool; f = p -> 42 ~~ p` or
                            //      `f :: Accepts a Int => a -> Bool`), do NOT silently clamp
                            //      `rhs_id` to monomorphic outer level; emit `Accepts` (when
                            //      in scope) or equality so explicit signatures are respected.
                            //    - Without an explicit annotation, keep pending to bubble
                            //      clamped to `outer_level` so call sites constrain `rhs_id`.
                            if ty_ann.is_some() && self.ty_mentions_var(&final_ty, rhs_id) {
                                if let Some((_, has_eff)) = self.accepts_trait_arity_and_eff() {
                                    let wanted_eff = has_eff.then(|| sm.eff.clone());
                                    let cid = self.push_wanted_constraint_to(
                                        "Accepts".to_string(),
                                        Ty::Tuple(vec![Ty::Var(rhs_id), pruned_lhs]),
                                        wanted_eff,
                                        sm.span.clone(),
                                        Some("accepts".to_string()),
                                        Some(&mut rhs_wanted),
                                    );
                                    self.record_smartmatch_site(
                                        sm.span.key(),
                                        super::DictExpr::Deferred(cid),
                                    );
                                } else {
                                    self.clear_smartmatch_site(sm.span.key());
                                    let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                                    let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                                    self.unify(&w_lt, &w_rt, &sm.span)?;
                                    made_progress = true;
                                }
                                continue;
                            }
                            next_round.push(sm);
                        }
                        if made_progress && !next_round.is_empty() {
                            worklist = next_round;
                            continue;
                        }
                        bubble_up.extend(next_round);
                        break;
                    }
                    // Final drain on bubble-up items in case an in-loop unification
                    // resolved any of them locally.
                    let to_bubble =
                        self.drain_resolved_smartmatches(bubble_up, &mut rhs_wanted, true)?;
                    for sm in to_bubble {
                        self.clamp_levels(&sm.lhs_ty, outer_level);
                        self.clamp_levels(&sm.rhs_ty, outer_level);
                        let (_, tail) = self.flatten_effect_row(&sm.eff);
                        if let Some(rv) = tail {
                            self.lower_row_var_level(rv, outer_level);
                        }
                        self.push_deferred_smartmatch(sm);
                    }
                    Ok(())
                })();
                if let Err(err) = pre_gen_sm_res {
                    self.traits.given_dicts.truncate(prev_givens_len);
                    self.arena.level -= 1;
                    return Err(err);
                }

                self.arena.level -= 1;
                let mut scheme = match self.generalize_checked(&final_ty, &pat.span) {
                    Ok(s) => s,
                    Err(err) => {
                        self.traits.given_dicts.truncate(prev_givens_len);
                        return Err(err);
                    }
                };
                let explicit_opt = if ty_ann.is_some() {
                    Some(explicit_bounds_with_syms.as_slice())
                } else {
                    None
                };
                let abstracted = self.resolve_wanted_for_scope(
                    rhs_wanted,
                    Some(sym),
                    &scheme.ty_vars,
                    &scheme.row_vars,
                    explicit_opt,
                    false,
                );
                self.traits.given_dicts.truncate(prev_givens_len);
                scheme.trait_bounds = abstracted?;
                self.scopes.env.insert(sym, scheme);
            } else {
                let stored_ty = if is_mut && ty_ann.is_none() {
                    self.open_covariant_closed_effects(&final_ty)
                } else {
                    final_ty
                };
                self.clamp_levels(&stored_ty, self.arena.level);
                for sm in pending_smartmatches {
                    self.clamp_levels(&sm.lhs_ty, self.arena.level);
                    self.clamp_levels(&sm.rhs_ty, self.arena.level);
                    let (_, tail) = self.flatten_effect_row(&sm.eff);
                    if let Some(rv) = tail {
                        self.lower_row_var_level(rv, self.arena.level);
                    }
                    self.push_deferred_smartmatch(sm);
                }
                let res = self.resolve_wanted_for_scope(rhs_wanted, None, &[], &[], None, false);
                self.traits.given_dicts.truncate(prev_givens_len);
                let _ = res?;
                self.scopes.env.insert(sym, Scheme::mono(stored_ty));
            }

            if pat.span.source().is_builtin_std() {
                self.register_builtin_std_binding(sym, pat.span.source().path_str());
            }
            if self.is_std_map_module_expr(expr) {
                self.scopes.std_map_mod_syms.insert(sym);
            }
            if let Some(exports) = mod_exports_out {
                self.rebind_module_contracts_recursive(sym, &[], &exports);
                self.scopes.modules.insert(sym, exports);
            }
            return Ok(());
        }

        // Case 2: Compound pattern destructuring (`(a, b) = expr`, `(a, b): T = expr`,
        // `(a: Int | String, b) = expr`, `[h, ..t] = xs`, etc.).
        let non_exp = is_non_expansive(expr, &self.scopes.mutable_symbols)
            && !pattern_has_mut(&pat.item, &self.scopes.mutable_symbols);
        let prev_wanted_len = (
            self.traits.wanted_stack.last().map_or(0, Vec::len),
            self.traits.smartmatch_stack.last().map_or(0, Vec::len),
        );
        if non_exp {
            self.arena.level += 1;
        }
        self.push_ann_scope(HashMap::new());
        let bind_outcome: Result<Vec<(UniqueSymbol, Ty)>, Syntax> = (|| {
            let union_hint = self.pattern_union_hint(pat)?;
            let rhs_ty = if let Some(hint_ty) = union_hint {
                self.check_expr(expr, &hint_ty, eff)?;
                hint_ty
            } else {
                self.infer(expr, eff)?
            };
            let mut bound = Vec::new();
            self.bind_pattern(pat, &rhs_ty, &mut bound, false)?;
            self.attach_pattern_typed_contracts(pat, eff)?;
            Ok(bound)
        })();
        self.pop_ann_scope();
        let bound = match bind_outcome {
            Ok(b) => b,
            Err(err) => {
                if non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }
        };
        if non_exp {
            self.arena.level -= 1;
            self.clamp_wanted_from(prev_wanted_len);
            for (sym, ty) in bound {
                let scheme = self.generalize_checked(&ty, &pat.span)?;
                self.scopes.env.insert(sym, scheme);
            }
        } else {
            for (sym, ty) in bound {
                self.clamp_levels(&ty, self.arena.level);
                if let Some(existing) = self.scopes.env.get(&sym).cloned() {
                    if self.ty_needs_bidirectional(&existing.ty) || self.ty_needs_bidirectional(&ty) {
                        self.check_subtype(&ty, &existing.ty, &pat.span)?;
                    } else {
                        self.unify(&existing.ty, &ty, &pat.span)?;
                    }
                    if let Some(checks) = self.scopes.mut_sym_contracts.get(&sym).cloned() {
                        if !checks.is_empty() {
                            self.add_contract_condition_effect(eff, &pat.span)?;
                            self.push_param_contract_checks(sym, &checks);
                        }
                    }
                } else {
                    let stored = if self.scopes.mutable_symbols.contains(&sym)
                        && !pattern_sym_has_ann(&pat.item, sym)
                    {
                        self.open_covariant_closed_effects(&ty)
                    } else {
                        ty
                    };
                    self.scopes.env.insert(sym, Scheme::mono(stored));
                }
            }
        }
        Ok(())
    }

    pub(super) fn infer_lambda(&mut self, sl: &ScopedLambda<Spanned<SST>>) -> Result<Ty, Syntax> {
        self.push_ann_scope(HashMap::new());
        let arg_ty = self.fresh_ty_var(VarKind::Any);
        let mut bound = Vec::new();
        let bind_res = self.bind_pattern(&sl.arg, &arg_ty, &mut bound, false);
        if let Err(err) = bind_res {
            self.pop_ann_scope();
            return Err(err);
        }
        for (sym, ty) in bound {
            self.scopes.env.insert(sym, Scheme::mono(ty));
        }

        let body_eff = self.fresh_effect_row();
        if let Err(err) = self.attach_pattern_typed_contracts(&sl.arg, &body_eff) {
            self.pop_ann_scope();
            return Err(err);
        }
        let prev_root = core::mem::replace(&mut self.effects.in_root_block, false);
        let ret_ty = self.with_decl_scope(|u| u.infer(&sl.body, &body_eff));
        self.effects.in_root_block = prev_root;
        self.pop_ann_scope();
        let ret_ty = ret_ty?;

        Ok(Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            effect: body_eff,
        })
    }



    fn rebind_module_contracts_recursive(
        &mut self,
        root_sym: UniqueSymbol,
        prefix: &[String],
        exports: &super::ModuleExports,
    ) {
        for (cname, (field_name, _kind)) in &exports.traits.contracts {
            let Some((exported_tdef, _)) = exports.traits.types.get(cname) else {
                continue;
            };
            let target_tdef = match self.scopes.type_defs.get(cname) {
                Some(cur_tdef) if cur_tdef.qualified_name() == exported_tdef.qualified_name() => {
                    cur_tdef.clone()
                }
                Some(_) => continue,
                None if exports.expose_types_to_outer => exported_tdef.clone(),
                None => continue,
            };
            let access = super::DictAccess::with_prefix(root_sym, prefix, field_name.clone());
            let mut updated = target_tdef;
            let changed = match &mut updated {
                super::TypeDef::Contract { check_access, .. } => {
                    *check_access = access;
                    true
                }
                super::TypeDef::Record(rec) => {
                    if let Some((ref mut check_access, _)) = rec.contract {
                        *check_access = access;
                        true
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if changed {
                self.insert_scoped_type_def(cname.clone(), updated);
            }
        }
        for (sub_name, sub_exports) in &exports.nested {
            let mut sub_prefix = prefix.to_vec();
            sub_prefix.push(sub_name.clone());
            self.rebind_module_contracts_recursive(root_sym, &sub_prefix, sub_exports);
        }
    }

    pub(super) fn infer_module(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let (ty, _) = self.infer_module_detailed(sm, eff, true)?;
        Ok(ty)
    }

    #[inline(never)]
    pub(super) fn infer_module_detailed(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
        build_record_ty: bool,
    ) -> Result<(Ty, super::ModuleExports), Syntax> {
        let is_builtin_std = sm.body.span.source().is_builtin_std();
        let prev_traits = self.traits.trait_defs.clone();
        let prev_impls_len = self.traits.impl_defs.len();
        let prev_type_defs = self.scopes.type_defs.clone();
        let prev_canonical_type_defs = self.scopes.canonical_type_defs.clone();
        let prev_ctor_to_adt = self.scopes.ctor_to_adt.clone();
        let prev_effect_tags = self.effects.effect_tags_by_name.clone();
        let prev_effect_aliases = self.effects.effect_aliases.clone();
        let prev_provenance = if self.scopes.module_provenance_prefix.is_empty() {
            None
        } else {
            let idx = self.scopes.next_local_mod_id;
            self.scopes.next_local_mod_id += 1;
            let next_prov = format!("{}.m{}", self.scopes.module_provenance_prefix, idx);
            Some(core::mem::replace(
                &mut self.scopes.module_provenance_prefix,
                next_prov,
            ))
        };
        let ty_vars_before = self.arena.ty_vars.len();
        self.scopes.local_declared_types_stack.push(HashSet::new());
        self.scopes.local_declared_traits_stack.push(HashSet::new());
        self.traits.reexported_impls_stack.push(Vec::new());
        self.push_wanted_frame();
        let prev_root = core::mem::replace(&mut self.effects.in_root_block, true);
        let prev_decl_depth = core::mem::replace(&mut self.scopes.decl_scope_depth, 0);
        let prev_decl_scope_id = core::mem::replace(&mut self.scopes.decl_scope_id, 0);
        let body_res = self.infer(&sm.body, eff);
        self.scopes.decl_scope_id = prev_decl_scope_id;
        self.scopes.decl_scope_depth = prev_decl_depth;
        self.effects.in_root_block = prev_root;
        if let Some(prev) = prev_provenance {
            self.scopes.module_provenance_prefix = prev;
        }
        let (mut mod_wanted, mod_smartmatches) = self.pop_wanted_frame();
        let local_declared_types = self.scopes.local_declared_types_stack.pop().unwrap_or_default();
        let local_declared_traits = self
            .scopes
            .local_declared_traits_stack
            .pop()
            .unwrap_or_default();
        let reexported_impls = self
            .traits
            .reexported_impls_stack
            .pop()
            .unwrap_or_default();
        if let Err(err) = body_res {
            self.traits.trait_defs = prev_traits;
            self.traits.impl_defs.truncate(prev_impls_len);
            self.scopes.type_defs = prev_type_defs;
            self.scopes.canonical_type_defs = prev_canonical_type_defs;
            self.scopes.ctor_to_adt = prev_ctor_to_adt;
            self.effects.effect_tags_by_name = prev_effect_tags;
            self.effects.effect_aliases = prev_effect_aliases;
            return Err(err);
        }
        let mod_sm_res: Result<(), Syntax> = (|| {
            let pending = self.drain_resolved_smartmatches(mod_smartmatches, &mut mod_wanted, false)?;
            for sm in pending {
                let references_outer = self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before)
                    || self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before);
                if references_outer && !self.traits.smartmatch_stack.is_empty() {
                    self.push_deferred_smartmatch(sm);
                } else {
                    self.clear_smartmatch_site(sm.span.key());
                    let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                    let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                    self.unify(&w_lt, &w_rt, &sm.span)?;
                }
            }
            Ok(())
        })();
        if let Err(err) = mod_sm_res {
            self.traits.trait_defs = prev_traits;
            self.traits.impl_defs.truncate(prev_impls_len);
            self.scopes.type_defs = prev_type_defs;
            self.scopes.canonical_type_defs = prev_canonical_type_defs;
            self.scopes.ctor_to_adt = prev_ctor_to_adt;
            self.effects.effect_tags_by_name = prev_effect_tags;
            self.effects.effect_aliases = prev_effect_aliases;
            return Err(err);
        }
        if let Err(err) = self.resolve_wanted_for_scope(mod_wanted, None, &[], &[], None, false) {
            self.traits.trait_defs = prev_traits;
            self.traits.impl_defs.truncate(prev_impls_len);
            self.scopes.type_defs = prev_type_defs;
            self.scopes.canonical_type_defs = prev_canonical_type_defs;
            self.scopes.ctor_to_adt = prev_ctor_to_adt;
            self.effects.effect_tags_by_name = prev_effect_tags;
            self.effects.effect_aliases = prev_effect_aliases;
            return Err(err);
        }

        // Snapshot module-local trait and effect tables BEFORE restoring outer
        // scopes so shadowed/renamed `@pub` traits and effect aliases resolve
        // against this module's declarations rather than the restored parent.
        let mod_trait_defs = core::mem::replace(&mut self.traits.trait_defs, prev_traits.clone());
        let mod_effect_aliases =
            core::mem::replace(&mut self.effects.effect_aliases, prev_effect_aliases.clone());
        if !is_builtin_std {
            self.effects.effect_tags_by_name = prev_effect_tags;
        }

        let mut mod_traits = super::ModuleTraitExports::default();
        for tname in &local_declared_traits {
            if let Some(tdef) = mod_trait_defs.get(tname) {
                mod_traits.traits.insert(tname.clone(), tdef.clone());
            }
        }
        for (tname, tdef) in &mod_trait_defs {
            if !prev_traits.contains_key(tname) {
                mod_traits
                    .traits
                    .entry(tname.clone())
                    .or_insert_with(|| tdef.clone());
            }
        }
        let exported_name_set: HashSet<&str> = sm.exports.iter().map(|(n, _)| n.as_str()).collect();
        let exported_sym_to_name: HashMap<UniqueSymbol, &str> = sm
            .exports
            .iter()
            .map(|(n, sym)| (*sym, n.as_str()))
            .collect();
        let mut seen_export_impl_syms: HashSet<UniqueSymbol> = HashSet::new();
        mod_traits.impls = self
            .traits
            .impl_defs
            .split_off(prev_impls_len)
            .into_iter()
            .chain(reexported_impls)
            .filter_map(|mut imp| match imp.access {
                super::DictAccess::Local(sym) => {
                    let export_name = exported_sym_to_name.get(&sym)?;
                    if !seen_export_impl_syms.insert(sym) {
                        return None;
                    }
                    imp.dict_field_name = (*export_name).to_string();
                    Some(imp)
                }
                super::DictAccess::ModulePath(..) => None,
            })
            .collect();

        // Seal EVERY `opaque type` declared inside this module (including names
        // shadowing prelude or outer-scope types like `Option` / `Result`), and
        // export boundary contract checker field names for external callers.
        for tname in &local_declared_types {
            let Some(tdef) = self.scopes.type_defs.get_mut(tname) else {
                continue;
            };
            match tdef {
                super::TypeDef::Adt(adt) => {
                    if adt.is_opaque {
                        adt.sealed = true;
                    }
                }
                super::TypeDef::Alias {
                    is_opaque, sealed, ..
                } => {
                    if *is_opaque {
                        *sealed = true;
                    }
                }
                super::TypeDef::Contract {
                    is_opaque,
                    sealed,
                    check_field_name,
                    kind,
                    ..
                } => {
                    if *is_opaque {
                        *sealed = true;
                    }
                    mod_traits
                        .contracts
                        .insert(tname.clone(), (check_field_name.clone(), *kind));
                }
                super::TypeDef::Record(rec) => {
                    if rec.is_opaque {
                        rec.sealed = true;
                    }
                    if let Some((_, ref check_field_name)) = rec.contract {
                        mod_traits.contracts.insert(
                            tname.clone(),
                            (check_field_name.clone(), super::ContractKind::Fn),
                        );
                    }
                }
            }
            let sealed_snapshot = tdef.clone();
            self.insert_scoped_canonical_type_def(
                sealed_snapshot.qualified_name().to_string(),
                sealed_snapshot,
            );
        }

        let mut record_fields = BTreeMap::new();
        let mut export_schemes = HashMap::new();
        let mut nested_modules = HashMap::new();

        for (name, unique) in &sm.exports {
            let scheme = self
                .scopes
                .env
                .get(unique)
                .cloned()
                .unwrap_or_else(|| Scheme::mono(self.fresh_ty_var(VarKind::Any)));
            if build_record_ty {
                let field_ty = self.instantiate(&scheme, &sm.body.span)?;
                record_fields.insert(name.clone(), field_ty);
            }
            export_schemes.insert(name.clone(), scheme);
            if let Some((tname, mname)) = self.traits.trait_method_syms.get(unique) {
                mod_traits
                    .method_to_trait
                    .insert(name.clone(), (tname.clone(), mname.clone()));
            }
            if let Some(sub) = self.scopes.modules.get(unique) {
                nested_modules.insert(name.clone(), sub.clone());
            }
        }

        if let Some(ref type_exports) = sm.type_exports {
            // Filter exported traits to those explicitly exported via `@pub`
            // (either by trait name or via an exported trait method).
            let exported_method_traits: HashSet<String> = mod_traits
                .method_to_trait
                .values()
                .map(|(t, _)| t.clone())
                .collect();
            mod_traits.traits.retain(|tname, _| {
                exported_name_set.contains(tname.as_str()) || exported_method_traits.contains(tname)
            });

            // Collect `@pub`-exported traits (including shadowed/renamed ones),
            // effect aliases, nominal types, records, opaque types, and contracts.
            // Resolve each exported contract's exact disambiguated runtime field
            // name via `UniqueSymbol` lookup in `exported_sym_to_name`.
            mod_traits.contracts.clear();
            for (exported_name, local_name) in type_exports.iter() {
                if let Some(tdef) = mod_trait_defs.get(local_name).cloned() {
                    mod_traits.traits.insert(exported_name.clone(), tdef);
                }
                if let Some(tags) = mod_effect_aliases.get(local_name).cloned() {
                    if is_builtin_std {
                        self.effects
                            .effect_aliases
                            .insert(exported_name.clone(), tags.clone());
                    }
                    mod_traits
                        .effect_aliases
                        .insert(exported_name.clone(), tags);
                }
                if let Some(mut tdef) = self.scopes.type_defs.get(local_name).cloned() {
                    let ctors: Vec<(String, String)> = match &tdef {
                        super::TypeDef::Adt(adt) if !adt.sealed => adt
                            .constructors
                            .keys()
                            .map(|c| (c.clone(), exported_name.clone()))
                            .collect(),
                        _ => Vec::new(),
                    };
                    match &mut tdef {
                        super::TypeDef::Contract {
                            check_access: super::DictAccess::Local(sym),
                            check_field_name,
                            kind,
                            ..
                        } => {
                            if let Some(&export_field) = exported_sym_to_name.get(sym) {
                                *check_field_name = export_field.to_string();
                                mod_traits.contracts.insert(
                                    exported_name.clone(),
                                    (export_field.to_string(), *kind),
                                );
                            }
                        }
                        super::TypeDef::Record(rec) => {
                            if let Some((
                                super::DictAccess::Local(sym),
                                ref mut check_field_name,
                            )) = rec.contract
                            {
                                if let Some(&export_field) = exported_sym_to_name.get(&sym) {
                                    *check_field_name = export_field.to_string();
                                    mod_traits.contracts.insert(
                                        exported_name.clone(),
                                        (export_field.to_string(), super::ContractKind::Fn),
                                    );
                                }
                            }
                        }
                        _ => {}
                    }
                    mod_traits
                        .types
                        .insert(exported_name.clone(), (tdef, ctors));
                }
            }

            // Restore outer-scope `type_defs` / `ctor_to_adt` completely for
            // every `@pub`-encapsulated or file module so neither local types
            // nor `use`-imported dependency types leak into the outer scope
            // without an explicit `use <mod>.{ Type }` (matching separate
            // `ModuleCache` compilation identically).
            self.scopes.type_defs = prev_type_defs;
            self.scopes.ctor_to_adt = prev_ctor_to_adt;
        } else {
            // Inline `mod do ... end` without `@pub`: export all locally declared
            // types and new effect aliases while restoring outer-scope bindings
            // and never leaking `use`-imported dependency types outward.
            for (aname, tags) in &mod_effect_aliases {
                if !prev_effect_aliases.contains_key(aname) {
                    mod_traits.effect_aliases.insert(aname.clone(), tags.clone());
                    if is_builtin_std {
                        self.effects.effect_aliases.insert(aname.clone(), tags.clone());
                    }
                }
            }
            let mod_type_defs = core::mem::replace(&mut self.scopes.type_defs, prev_type_defs);
            self.scopes.ctor_to_adt = prev_ctor_to_adt;
            for tname in &local_declared_types {
                if let Some(tdef) = mod_type_defs.get(tname) {
                    let ctors: Vec<(String, String)> = match tdef {
                        super::TypeDef::Adt(adt) if !adt.sealed => adt
                            .constructors
                            .keys()
                            .map(|c| (c.clone(), tname.clone()))
                            .collect(),
                        _ => Vec::new(),
                    };
                    mod_traits
                        .types
                        .insert(tname.clone(), (tdef.clone(), ctors.clone()));
                    // Never expose un-rebound `DictAccess::Local` contracts into
                    // outer `type_defs` here; `rebind_module_contracts_recursive`
                    // inserts them with `DictAccess::ModulePath(m, ...)` upon
                    // assignment (`m = mod do ... end`) through `insert_scoped_type_def`.
                    let has_local_contract = matches!(
                        tdef,
                        super::TypeDef::Contract { .. }
                            | super::TypeDef::Record(super::RecordDef {
                                contract: Some(_),
                                ..
                            })
                    );
                    if !has_local_contract && !self.scopes.type_defs.contains_key(tname) {
                        self.insert_scoped_type_def(tname.clone(), tdef.clone());
                        if let super::TypeDef::Adt(adt) = tdef {
                            for ctor in adt.constructors.keys() {
                                if !self.scopes.ctor_to_adt.contains_key(ctor) {
                                    self.insert_scoped_ctor_to_adt(ctor.clone(), tname.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        let is_pure_init = super::decls::is_non_expansive(&sm.body, &self.scopes.mutable_symbols)
            && nested_modules.values().all(|sub| sub.is_pure_init);

        let mod_ty = if build_record_ty {
            Ty::Record(FieldRow::from_fields(record_fields, None))
        } else {
            Ty::Unit
        };
        Ok((
            mod_ty,
            super::ModuleExports {
                schemes: export_schemes,
                traits: mod_traits,
                nested: nested_modules,
                is_pure_init,
                expose_types_to_outer: sm.type_exports.is_none(),
            },
        ))
    }

    fn register_builtin_std_binding(&mut self, sym: UniqueSymbol, source_path: &str) {
        let Some(name) = self.scopes.symbol_names.get(&sym).map(|s| s.as_str()) else {
            return;
        };
        match name {
            "not" => self.scopes.prelude_not_sym = Some(sym),
            "std" => self.scopes.std_root_sym = Some(sym),
            "get-in" | "map-get-in" if source_path == "<prelude>" => {
                self.scopes.std_map_path_fns.insert(sym, 1);
            }
            "assoc-in" | "map-assoc-in" if source_path == "<prelude>" => {
                self.scopes.std_map_path_fns.insert(sym, 2);
            }
            "update-in" | "map-update-in" if source_path == "<prelude>" => {
                self.scopes.std_map_path_fns.insert(sym, 3);
            }
            "deep-merge" if source_path == "<prelude>" => {
                self.scopes.std_map_path_fns.insert(sym, 4);
            }
            _ => {}
        }
    }

    fn is_std_map_module_expr(&self, expr: &Spanned<SST>) -> bool {
        match &expr.item {
            SST::Base(Base::Field(outer, seg)) if seg == "map" => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.scopes.std_root_sym == Some(*sym)
                } else {
                    false
                }
            }
            SST::Base(Base::Symbol(sym)) => self.scopes.std_map_mod_syms.contains(sym),
            _ => false,
        }
    }

    fn classify_std_map_path_callee(&self, expr: &Spanned<SST>) -> Option<u8> {
        match &expr.item {
            SST::Base(Base::Builtin(Builtin::MapGetIn)) => Some(1),
            SST::Base(Base::Builtin(Builtin::MapAssocIn)) => Some(2),
            SST::Base(Base::Builtin(Builtin::MapDeepMerge)) => Some(4),
            SST::Base(Base::Symbol(sym)) => self.scopes.std_map_path_fns.get(sym).copied(),
            SST::Base(Base::Field(outer, field)) if self.is_std_map_module_expr(outer) => {
                match field.as_str() {
                    "map-get-in" | "get-in" => Some(1),
                    "map-assoc-in" | "assoc-in" => Some(2),
                    "map-update-in" | "update-in" => Some(3),
                    "deep-merge" => Some(4),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn extract_map_members(&self, ty: &Ty) -> Vec<(Ty, Ty)> {
        let resolved = self.resolve_ty(ty);
        match resolved {
            Ty::Map(k, v) => vec![(*k, *v)],
            Ty::Union(members) => {
                let mut out = Vec::new();
                for m in members {
                    if let Ty::Map(k, v) = self.resolve_ty(&m) {
                        out.push((*k, *v));
                    }
                }
                out
            }
            _ => Vec::new(),
        }
    }

    fn collect_reachable_map_values(&self, ty: &Ty, depth: usize, out: &mut Vec<Ty>) {
        if depth > 16 {
            return;
        }
        let resolved = self.resolve_ty(ty);
        match resolved {
            Ty::Map(_, v) => {
                out.push(self.resolve_ty(&v));
                self.collect_reachable_map_values(&v, depth + 1, out);
            }
            Ty::Union(members) => {
                for m in members {
                    let rm = self.resolve_ty(&m);
                    out.push(rm.clone());
                    if matches!(rm, Ty::Map(_, _)) {
                        self.collect_reachable_map_values(&rm, depth + 1, out);
                    }
                }
            }
            other => {
                out.push(other);
            }
        }
    }

    #[inline(never)]
    fn peel_nested_map_value(
        &mut self,
        map_ty: &Ty,
        path_len: Option<usize>,
        span: &Span,
    ) -> Result<(Ty, Ty), Syntax> {
        let k0 = self.fresh_ty_var(VarKind::Any);
        let v0 = self.fresh_ty_var(VarKind::Any);
        self.unify(map_ty, &Ty::Map(Box::new(k0.clone()), Box::new(v0.clone())), span)?;
        let mut key_ty = self.resolve_ty(&k0);
        let mut cur = self.resolve_ty(&v0);
        match path_len {
            Some(0) => Ok((key_ty, self.resolve_ty(map_ty))),
            Some(n) => {
                for _ in 1..n {
                    let maps = self.extract_map_members(&cur);
                    if !maps.is_empty() {
                        let mut next_vals = Vec::with_capacity(maps.len());
                        for (ki, vi) in maps {
                            self.unify(&key_ty, &ki, span)?;
                            key_ty = self.resolve_ty(&key_ty);
                            next_vals.push(self.resolve_ty(&vi));
                        }
                        cur = if next_vals.len() == 1 {
                            next_vals.into_iter().next().unwrap()
                        } else {
                            Ty::union(next_vals)
                        };
                    } else if matches!(self.resolve_ty(&cur), Ty::Var(_)) {
                        let next_v = self.fresh_ty_var(VarKind::Any);
                        self.unify(
                            &cur,
                            &Ty::Map(Box::new(key_ty.clone()), Box::new(next_v.clone())),
                            span,
                        )?;
                        cur = next_v;
                    } else {
                        // Path traverses past leaf values; runtime `map-get-in` returns `None`.
                        cur = self.fresh_ty_var(VarKind::Any);
                        break;
                    }
                }
                Ok((key_ty, self.resolve_ty(&cur)))
            }
            None => {
                let mut reachable = Vec::new();
                self.collect_reachable_map_values(&cur, 0, &mut reachable);
                let leaf = if reachable.is_empty() {
                    cur
                } else if reachable.len() == 1 {
                    reachable.into_iter().next().unwrap()
                } else {
                    Ty::union(reachable)
                };
                Ok((key_ty, leaf))
            }
        }
    }

    fn widen_ty_with(&self, existing: Ty, added: Ty) -> Ty {
        let e = self.resolve_ty(&existing);
        let a = self.resolve_ty(&added);
        if e == a {
            return e;
        }
        if let Ty::Union(ref members) = e {
            if members.iter().any(|m| self.resolve_ty(m) == a) {
                return e;
            }
        }
        Ty::union(vec![e, a])
    }

    fn widen_nested_map_ty(
        &self,
        map_ty: &Ty,
        depth: Option<usize>,
        key_ty: &Ty,
        val_ty: &Ty,
    ) -> Ty {
        let resolved = self.resolve_ty(map_ty);
        let Ty::Map(k, v) = resolved else {
            return resolved;
        };
        let k = self.resolve_ty(&k);
        let v = self.resolve_ty(&v);
        match depth {
            Some(0) => Ty::Map(Box::new(k), Box::new(v)),
            Some(1) => Ty::Map(Box::new(k), Box::new(self.widen_ty_with(v, val_ty.clone()))),
            Some(n) => {
                let next_v = match v {
                    Ty::Map(_, _) => {
                        self.widen_nested_map_ty(&v, Some(n - 1), key_ty, val_ty)
                    }
                    Ty::Union(members) => {
                        let mut found_map = false;
                        let mut out_members = Vec::with_capacity(members.len() + 1);
                        for m in members {
                            let rm = self.resolve_ty(&m);
                            if matches!(rm, Ty::Map(_, _)) {
                                found_map = true;
                                out_members.push(self.widen_nested_map_ty(
                                    &rm,
                                    Some(n - 1),
                                    key_ty,
                                    val_ty,
                                ));
                            } else {
                                out_members.push(rm);
                            }
                        }
                        if !found_map {
                            let mut nested = self.resolve_ty(val_ty);
                            for _ in 1..n {
                                nested = Ty::Map(Box::new(self.resolve_ty(key_ty)), Box::new(nested));
                            }
                            out_members.push(nested);
                        }
                        Ty::union(out_members)
                    }
                    other => {
                        let mut nested = self.resolve_ty(val_ty);
                        for _ in 1..n {
                            nested = Ty::Map(Box::new(self.resolve_ty(key_ty)), Box::new(nested));
                        }
                        self.widen_ty_with(other, nested)
                    }
                };
                Ty::Map(Box::new(k), Box::new(next_v))
            }
            None => {
                // Dynamic path may update at level 1 or any nested map level.
                let nested_val = Ty::Map(
                    Box::new(self.resolve_ty(key_ty)),
                    Box::new(self.resolve_ty(val_ty)),
                );
                let widened = self.widen_ty_with(v, val_ty.clone());
                Ty::Map(Box::new(k), Box::new(self.widen_ty_with(widened, nested_val)))
            }
        }
    }

    fn portable_ty_contains_map_or_var(
        &self,
        pte: &crate::compiler::interface::PortableTypeExpr,
        args: &[Ty],
        depth: usize,
    ) -> (bool, bool) {
        use crate::compiler::interface::PortableTypeExpr;
        if depth > 32 {
            return (true, true);
        }
        match pte {
            PortableTypeExpr::Var(idx) => match args.get(*idx as usize) {
                Some(arg) => self.ty_contains_map_or_var(arg, depth + 1),
                None => (false, true),
            },
            PortableTypeExpr::Wildcard | PortableTypeExpr::Neg(_) => (false, true),
            PortableTypeExpr::Union(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in ms {
                    let (hm, hv) = self.portable_ty_contains_map_or_var(m, args, depth + 1);
                    any_map |= hm;
                    any_var |= hv;
                }
                (any_map, any_var)
            }
            PortableTypeExpr::Intersection(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in ms {
                    let (hm, hv) = self.portable_ty_contains_map_or_var(m, args, depth + 1);
                    any_map |= hm;
                    any_var |= hv;
                }
                (any_map, any_var || any_map)
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_contains_map_or_var(ty, args, depth + 1)
            }
            PortableTypeExpr::Named(n, sub_args) => {
                if n == "Map" {
                    let has_var = sub_args
                        .get(1)
                        .map(|v| self.portable_ty_contains_map_or_var(v, args, depth + 1).1)
                        .unwrap_or(true);
                    return (true, has_var);
                }
                match self.lookup_canonical_type_def(n) {
                    Some(super::TypeDef::Alias { target, .. }) => {
                        let (hm, hv) =
                            self.portable_ty_contains_map_or_var(target, &[], depth + 1);
                        (hm, hv || hm || !sub_args.is_empty())
                    }
                    Some(super::TypeDef::Contract { base, .. }) => {
                        let (hm, hv) = self.portable_ty_contains_map_or_var(base, &[], depth + 1);
                        (hm, hv || hm || !sub_args.is_empty())
                    }
                    _ => (false, false),
                }
            }
            _ => (false, false),
        }
    }

    pub(super) fn ty_contains_map_or_var(&self, ty: &Ty, depth: usize) -> (bool, bool) {
        if depth > 32 {
            return (true, true);
        }
        match self.resolve_ty(ty) {
            Ty::Map(_, v) => {
                let (_, has_var) = self.ty_contains_map_or_var(&v, depth + 1);
                (true, has_var)
            }
            Ty::Var(_) | Ty::Skolem(_, _) | Ty::Neg(_) => (false, true),
            Ty::Union(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in &ms {
                    let (hm, hv) = self.ty_contains_map_or_var(m, depth + 1);
                    any_map |= hm;
                    any_var |= hv;
                }
                (any_map, any_var)
            }
            Ty::Intersection(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in &ms {
                    let (hm, hv) = self.ty_contains_map_or_var(m, depth + 1);
                    any_map |= hm;
                    any_var |= hv;
                }
                (any_map, any_var || any_map)
            }
            Ty::Named(ref n, ref args) => match self.lookup_canonical_type_def(n) {
                Some(super::TypeDef::Alias { target, .. }) => {
                    let (hm, hv) = self.portable_ty_contains_map_or_var(target, args, depth + 1);
                    (hm, hv || hm)
                }
                Some(super::TypeDef::Contract { base, .. }) => {
                    let (hm, hv) = self.portable_ty_contains_map_or_var(base, args, depth + 1);
                    (hm, hv || hm)
                }
                _ => (false, false),
            },
            _ => (false, false),
        }
    }

    fn deep_merge_val_ty(
        &self,
        base_v: &Ty,
        ov_v: &Ty,
        depth: usize,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let b = self.resolve_ty(base_v);
        let o = self.resolve_ty(ov_v);
        let (b_has_map, _) = self.ty_contains_map_or_var(&b, 0);
        let (o_has_map, _) = self.ty_contains_map_or_var(&o, 0);
        if !b_has_map && !o_has_map {
            return Ok(self.widen_ty_with(b, o));
        }
        let split_maps = |t: Ty| -> (Vec<(Ty, Ty)>, Vec<Ty>) {
            let mut maps = Vec::new();
            let mut others = Vec::new();
            match t {
                Ty::Map(k, v) => maps.push((self.resolve_ty(&k), self.resolve_ty(&v))),
                Ty::Union(ms) => {
                    for m in ms {
                        match self.resolve_ty(&m) {
                            Ty::Map(k, v) => maps.push((self.resolve_ty(&k), self.resolve_ty(&v))),
                            other => others.push(other),
                        }
                    }
                }
                other => others.push(other),
            }
            (maps, others)
        };
        let (b_maps, b_others) = split_maps(b.clone());
        let (o_maps, o_others) = split_maps(o.clone());
        if b_maps.is_empty() || o_maps.is_empty() {
            return Ok(self.widen_ty_with(b, o));
        }
        if depth >= 32 {
            return Err(Syntax::error(
                "Nested map type depth in `deep-merge` exceeded static depth limit (32)",
                span,
            ));
        }
        let mut members: Vec<Ty> = Vec::new();
        for (bk, bv) in &b_maps {
            for (ok, ov) in &o_maps {
                let mk = self.widen_ty_with(bk.clone(), ok.clone());
                let mv = self.deep_merge_val_ty(bv, ov, depth + 1, span)?;
                members.push(Ty::Map(Box::new(mk), Box::new(mv)));
            }
        }
        for (bk, bv) in b_maps {
            members.push(Ty::Map(Box::new(bk), Box::new(bv)));
        }
        for (ok, ov) in o_maps {
            members.push(Ty::Map(Box::new(ok), Box::new(ov)));
        }
        members.extend(b_others);
        members.extend(o_others);
        let mut collapsed_maps: Vec<(Ty, Vec<Ty>)> = Vec::new();
        let mut non_maps: Vec<Ty> = Vec::new();
        for m in members {
            match m {
                Ty::Map(k, v) => {
                    if let Some((_, vs)) = collapsed_maps.iter_mut().find(|(ek, _)| ek == &*k) {
                        vs.push(*v);
                    } else {
                        collapsed_maps.push((*k, vec![*v]));
                    }
                }
                other => non_maps.push(other),
            }
        }
        let mut out: Vec<Ty> = Vec::with_capacity(collapsed_maps.len() + non_maps.len());
        for (k, vs) in collapsed_maps {
            out.push(Ty::Map(Box::new(k), Box::new(Ty::union(vs))));
        }
        out.extend(non_maps);
        Ok(Ty::union(out))
    }

    #[inline(never)]
    fn try_infer_std_map_path_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        // 1. `map-get-in` / `get-in` path coll
        if let SST::Base(Base::Call(callee, path_expr)) = &fun.item {
            if self.classify_std_map_path_callee(callee) == Some(1) {
                let path_ty = self.infer(path_expr, eff)?;
                let key_elem = self.fresh_ty_var(VarKind::Any);
                self.unify(
                    &path_ty,
                    &Ty::List(Box::new(key_elem.clone())),
                    &path_expr.span,
                )?;
                let coll_ty = self.infer(arg, eff)?;
                let path_len = match &path_expr.item {
                    SST::Base(Base::List(xs)) => Some(xs.len()),
                    _ => None,
                };
                let (map_key, leaf_ty) = self.peel_nested_map_value(&coll_ty, path_len, &arg.span)?;
                self.unify(&key_elem, &map_key, &path_expr.span)?;
                return Ok(Some(self.option_ty(leaf_ty)));
            }

            // 4. `deep-merge override base`
            if self.classify_std_map_path_callee(callee) == Some(4) {
                let ov_ty = self.infer(path_expr, eff)?;
                let base_ty = self.infer(arg, eff)?;
                let k_ov = self.fresh_ty_var(VarKind::Any);
                let v_ov = self.fresh_ty_var(VarKind::Any);
                self.unify(
                    &ov_ty,
                    &Ty::Map(Box::new(k_ov.clone()), Box::new(v_ov.clone())),
                    &path_expr.span,
                )?;
                let k_base = self.fresh_ty_var(VarKind::Any);
                let v_base = self.fresh_ty_var(VarKind::Any);
                self.unify(
                    &base_ty,
                    &Ty::Map(Box::new(k_base.clone()), Box::new(v_base.clone())),
                    &arg.span,
                )?;
                self.unify(&k_ov, &k_base, span)?;
                let key_ty = self.resolve_ty(&k_base);
                let is_map_empty = |e: &SST| {
                    matches!(
                        e,
                        SST::Base(Base::Call(f, _))
                            if matches!(f.item, SST::Base(Base::Builtin(Builtin::MapEmpty)))
                    )
                };
                let merged_val = if is_map_empty(&arg.item) {
                    self.resolve_ty(&v_ov)
                } else if is_map_empty(&path_expr.item) {
                    self.resolve_ty(&v_base)
                } else {
                    let (_, b_has_var) = self.ty_contains_map_or_var(&v_base, 0);
                    let (_, o_has_var) = self.ty_contains_map_or_var(&v_ov, 0);
                    if b_has_var || o_has_var {
                        let closed_v = self.fresh_ty_var(VarKind::DeepMergeClosed);
                        self.unify(&v_base, &closed_v, &arg.span)?;
                        self.unify(&v_ov, &closed_v, &path_expr.span)?;
                        self.resolve_ty(&closed_v)
                    } else {
                        self.deep_merge_val_ty(&v_base, &v_ov, 0, span)?
                    }
                };
                return Ok(Some(Ty::Map(Box::new(key_ty), Box::new(merged_val))));
            }
        }

        // 2. `map-assoc-in path val coll`
        if let SST::Base(Base::Call(f1, val_expr)) = &fun.item {
            if let SST::Base(Base::Call(callee, path_expr)) = &f1.item {
                if self.classify_std_map_path_callee(callee) == Some(2) {
                    let path_ty = self.infer(path_expr, eff)?;
                    let key_elem = self.fresh_ty_var(VarKind::Any);
                    self.unify(
                        &path_ty,
                        &Ty::List(Box::new(key_elem.clone())),
                        &path_expr.span,
                    )?;
                    let val_ty = self.infer(val_expr, eff)?;
                    let coll_ty = self.infer(arg, eff)?;
                    let map_k = self.fresh_ty_var(VarKind::Any);
                    let map_v = self.fresh_ty_var(VarKind::Any);
                    self.unify(
                        &coll_ty,
                        &Ty::Map(Box::new(map_k.clone()), Box::new(map_v)),
                        &arg.span,
                    )?;
                    self.unify(&key_elem, &map_k, &path_expr.span)?;
                    let path_len = match &path_expr.item {
                        SST::Base(Base::List(xs)) => Some(xs.len()),
                        _ => None,
                    };
                    return Ok(Some(self.widen_nested_map_ty(
                        &coll_ty,
                        path_len,
                        &key_elem,
                        &val_ty,
                    )));
                }
            }
        }

        // 3. `map-update-in path fallback transform coll`
        if let SST::Base(Base::Call(f2, transform_expr)) = &fun.item {
            if let SST::Base(Base::Call(f1, fallback_expr)) = &f2.item {
                if let SST::Base(Base::Call(callee, path_expr)) = &f1.item {
                    if self.classify_std_map_path_callee(callee) == Some(3) {
                        let path_ty = self.infer(path_expr, eff)?;
                        let key_elem = self.fresh_ty_var(VarKind::Any);
                        self.unify(
                            &path_ty,
                            &Ty::List(Box::new(key_elem.clone())),
                            &path_expr.span,
                        )?;
                        let fallback_ty = self.infer(fallback_expr, eff)?;
                        let coll_ty = self.infer(arg, eff)?;
                        let path_len = match &path_expr.item {
                            SST::Base(Base::List(xs)) => Some(xs.len()),
                            _ => None,
                        };
                        let (map_key, leaf_ty) =
                            self.peel_nested_map_value(&coll_ty, path_len, &arg.span)?;
                        self.unify(&key_elem, &map_key, &path_expr.span)?;
                        let resolved_leaf = self.resolve_ty(&leaf_ty);
                        let resolved_fb = self.resolve_ty(&fallback_ty);
                        let in_ty = if matches!(resolved_leaf, Ty::Union(_))
                            || matches!(resolved_fb, Ty::Union(_))
                        {
                            self.widen_ty_with(resolved_leaf, resolved_fb)
                        } else {
                            self.unify(&resolved_fb, &resolved_leaf, &fallback_expr.span)?;
                            self.resolve_ty(&resolved_leaf)
                        };
                        let (out_leaf, fn_eff) = if matches!(in_ty, Ty::Union(_)) {
                            let fn_eff = self.fresh_effect_row();
                            let expected_fn = Ty::Function {
                                arg: Box::new(in_ty.clone()),
                                ret: Box::new(in_ty.clone()),
                                effect: fn_eff.clone(),
                            };
                            self.check_expr(transform_expr, &expected_fn, eff)?;
                            (in_ty, fn_eff)
                        } else {
                            let transform_ty = self.infer(transform_expr, eff)?;
                            let out_leaf = self.fresh_ty_var(VarKind::Any);
                            let fn_eff = self.fresh_effect_row();
                            self.unify(
                                &transform_ty,
                                &Ty::Function {
                                    arg: Box::new(in_ty),
                                    ret: Box::new(out_leaf.clone()),
                                    effect: fn_eff.clone(),
                                },
                                &transform_expr.span,
                            )?;
                            (out_leaf, fn_eff)
                        };
                        self.check_effect_subtype(&fn_eff, eff, span)?;
                        return Ok(Some(self.widen_nested_map_ty(
                            &coll_ty,
                            path_len,
                            &key_elem,
                            &out_leaf,
                        )));
                    }
                }
            }
        }

        Ok(None)
    }

    pub(super) fn infer_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        // Soundness check for `record-to-map` calls:
        if let SST::Base(Base::Builtin(Builtin::RecordToMap)) = &fun.item {
            let arg_ty = self.infer(arg, eff)?;
            let val_ty = self.fresh_ty_var(VarKind::Any);
            let req = self.fresh_record_var(RecordConstraint::homogeneous(val_ty.clone()));
            self.unify(&arg_ty, &req, &arg.span)?;
            return Ok(Ty::Map(Box::new(Ty::String), Box::new(val_ty)));
        }

        // Static Leijen Scoped Labels record merge (`record-merge override base`,
        // data-last matching `map-merge` so `base |> record-merge override` works):
        if let SST::Base(Base::Call(inner_fun, override_arg)) = &fun.item {
            if let SST::Base(Base::Builtin(Builtin::RecordMerge)) = &inner_fun.item {
                let override_ty = self.infer(override_arg, eff)?;
                let (override_fields, override_tail) =
                    self.extract_structural_record_fields(&override_ty, &override_arg.span)?;
                if override_tail.is_some() {
                    return Err(Syntax::error(
                        "Cannot merge an open polymorphic record as the override mixin in `record-merge override base` (bind or annotate the override record concretely)",
                        &override_arg.span,
                    ));
                }

                let base_ty = self.infer(arg, eff)?;
                let (mut merged, base_tail) =
                    self.extract_structural_record_fields(&base_ty, &arg.span)?;
                for (k, v_ty) in override_fields {
                    merged.insert(k, v_ty);
                }
                return Ok(Ty::Record(FieldRow::from_fields(merged, base_tail)));
            }
        }

        // Sound nested-map path typing for `std.map.{ map-get-in, map-assoc-in, map-update-in }`:
        if let Some(ty) = self.try_infer_std_map_path_call(fun, arg, eff, span)? {
            return Ok(ty);
        }

        // Direct declared ADT constructor application: `Leaf 42`, `Some 42`, `Ok 1`
        if let SST::Base(Base::Label(_, tag)) = &fun.item {
            if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag, span)? {
                if !is_nullary {
                    if let Some(payload_te) = self.adt_ctor_payload_type_expr(tag) {
                        let checks =
                            self.contract_chain_for_portable_type_expr(&payload_te, true);
                        if !checks.is_empty() {
                            self.add_contract_condition_effect(eff, &arg.span)?;
                            self.traits.trait_plan
                                .contract_ctor_arg_sites
                                .insert(span.key(), checks);
                        }
                    }
                }
                if is_nullary {
                    let arg_ty = self.infer(arg, eff)?;
                    self.unify(&arg_ty, &Ty::Unit, &arg.span)?;
                } else if self.ty_contains_union(&payload_ty) {
                    self.check_expr(arg, &payload_ty, eff)?;
                } else {
                    let arg_ty = self.infer(arg, eff)?;
                    self.unify(&arg_ty, &payload_ty, &arg.span)?;
                }
                return Ok(adt_ty);
            }
            if tag == "True" || tag == "False" {
                let lower = if tag == "True" { "true" } else { "false" };
                return Err(Syntax::error(
                    &format!(
                        "Unknown constructor `{}`: boolean literals are lowercase in KikkoScript (did you mean `{}`?)",
                        tag, lower
                    ),
                    &fun.span,
                ));
            }
            return Err(Syntax::error(
                &format!(
                    "Unknown constructor `{}`: declare it with `type Name = | {} ...`",
                    tag, tag
                ),
                &fun.span,
            ));
        }

        let ty_vars_before = self.arena.ty_vars.len();
        let row_vars_before = self.arena.row_vars.len();
        let fun_ty = self.infer(fun, eff)?;
        self.infer_call_applied_with_floor(
            fun_ty,
            arg,
            eff,
            span,
            Some((ty_vars_before, row_vars_before)),
        )
    }

    pub(super) fn infer_call_applied(
        &mut self,
        fun_ty: Ty,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        self.infer_call_applied_with_floor(fun_ty, arg, eff, span, None)
    }

    fn infer_call_applied_with_floor(
        &mut self,
        fun_ty: Ty,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
        vars_before: Option<(usize, usize)>,
    ) -> Result<Ty, Syntax> {

        // Castagna function intersection dispatch: `(A1 -> B1) & (A2 -> B2) & ...`
        if let Ty::Intersection(arms) = self.prune_ty(&fun_ty) {
            if arms
                .iter()
                .all(|a| matches!(self.prune_ty(a), Ty::Function { .. }))
            {
                let arg_ty = self.refine_expr_ty_shallow(arg, eff)?;
                return self.apply_intersection_arrows(&arms, &arg_ty, eff, span, &arg.span);
            }
        }

        // Bidirectional argument checking: if the callee expects a type
        // containing an explicit union (e.g. `norm : (String | [String]) -> [String]`),
        // check the argument against the expected union directly.
        if let Ty::Function {
            arg: fn_arg,
            ret: fn_ret,
            effect: fn_eff,
        } = self.prune_ty(&fun_ty)
        {
            if self.ty_needs_bidirectional(&fn_arg) {
                self.check_expr(arg, &fn_arg, eff)?;
                self.check_effect_subtype(&fn_eff, eff, span)?;
                return Ok(*fn_ret);
            }
        }

        let arg_ty = self.infer(arg, eff)?;
        self.infer_call_applied_with_arg(fun_ty, arg_ty, &arg.span, eff, span, vars_before)
    }

    fn infer_call_applied_with_arg(
        &mut self,
        fun_ty: Ty,
        arg_ty: Ty,
        arg_span: &Span,
        eff: &EffectRow,
        span: &Span,
        vars_before: Option<(usize, usize)>,
    ) -> Result<Ty, Syntax> {
        // Direct algebraic effect invocation: `Ask x`
        if let Ty::EffectHandle {
            tag,
            arg: eff_arg,
            ret: eff_ret,
        } = self.prune_ty(&fun_ty)
        {
            self.unify(&arg_ty, &eff_arg, arg_span)?;
            self.add_effect_tag(eff, tag, span)?;
            return Ok(*eff_ret);
        }

        // First-class callable keyword lookup: `:key map -> Option v`
        if matches!(
            self.prune_ty(&fun_ty),
            Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_))
        ) {
            let val_ty = self.fresh_ty_var(VarKind::Any);
            let map_ty = Ty::Map(Box::new(Ty::Keyword), Box::new(val_ty.clone()));
            self.unify(&arg_ty, &map_ty, arg_span)?;
            return Ok(self.option_ty(val_ty));
        }

        // First-class callable set membership predicate: `set elem -> Bool`
        if let Ty::Set(elem_ty) = self.prune_ty(&fun_ty) {
            if self.ty_needs_bidirectional(&arg_ty) || self.ty_needs_bidirectional(&elem_ty) {
                let mark = self.begin_trail();
                if self.check_subtype(&arg_ty, &elem_ty, arg_span).is_ok() {
                    self.commit_trail(mark);
                } else {
                    self.rollback_trail(mark);
                    let widened = self.widen_set_types_deep(&arg_ty);
                    if widened != arg_ty {
                        self.check_subtype(&widened, &elem_ty, arg_span)?;
                    } else {
                        self.check_subtype(&arg_ty, &elem_ty, arg_span)?;
                    }
                }
            } else {
                self.unify(&arg_ty, &elem_ty, arg_span)?;
            }
            return Ok(Ty::Bool);
        }

        // First-class callable regex predicate: `/pat/ str -> Bool`
        if matches!(self.prune_ty(&fun_ty), Ty::Regex) {
            let w_arg = self.widen_singleton_or_refinement(&arg_ty);
            self.unify(&w_arg, &Ty::String, arg_span)?;
            return Ok(Ty::Bool);
        }

        // Known function call: apply covariant effect-row checking so pure `/ {}`
        // and exact `/ <Eff>` functions compose cleanly inside wider effect rows.
        if let Ty::Function {
            arg: fn_arg,
            ret: fn_ret,
            effect: fn_eff,
        } = self.prune_ty(&fun_ty)
        {
            if self.ty_needs_bidirectional(&arg_ty) || self.ty_needs_bidirectional(&fn_arg) {
                let prev_cands = vars_before.map(|(_, min_rv)| {
                    self.effects.closed_eff_candidates.replace((min_rv, Vec::new()))
                });
                let mark = self.begin_trail();
                let sub_res = if self.check_subtype(&arg_ty, &fn_arg, arg_span).is_ok() {
                    self.commit_trail(mark);
                    Ok(())
                } else {
                    self.rollback_trail(mark);
                    if let Some((_, ref mut cands)) = self.effects.closed_eff_candidates {
                        cands.clear();
                    }
                    // Sound subsumption fallback: `arg_ty <: widen_set_types_deep(arg_ty)`
                    // lets singleton-typed values pass cleanly to polymorphic HM callees
                    // like `assert-eq t-str True` without losing precision on exact calls.
                    let widened = self.widen_set_types_deep(&arg_ty);
                    if widened != arg_ty {
                        self.check_subtype(&widened, &fn_arg, arg_span)
                    } else {
                        self.check_subtype(&arg_ty, &fn_arg, arg_span)
                    }
                };
                let collected = if let Some(prev) = prev_cands {
                    let cur = core::mem::replace(&mut self.effects.closed_eff_candidates, prev);
                    cur.map(|(_, cands)| cands).unwrap_or_default()
                } else {
                    Vec::new()
                };
                sub_res?;
                if let (Some((ty_vars_before, row_vars_before)), false) =
                    (vars_before, collected.is_empty())
                {
                    self.close_covariant_closed_effect_candidates(
                        &collected,
                        ty_vars_before,
                        row_vars_before,
                        &fn_ret,
                        &fn_eff,
                        &arg_ty,
                        eff,
                    );
                }
            } else {
                self.unify(&arg_ty, &fn_arg, arg_span)?;
            }
            self.check_effect_subtype(&fn_eff, eff, span)?;
            return Ok(*fn_ret);
        }

        if matches!(self.prune_ty(&fun_ty), Ty::Int | Ty::Float | Ty::Rat)
            && matches!(self.prune_ty(&arg_ty), Ty::Regex)
        {
            return Err(Syntax::error(
                &format!(
                    "Cannot call numeric value `{}` with a `Regex` argument (if you intended division `/`, add spaces around `/` like `a / b` so `/.../` is not lexed as a regex literal)",
                    self.resolve_ty(&fun_ty)
                ),
                span,
            ));
        }

        let ret_ty = self.fresh_ty_var(VarKind::Any);
        let expected_fn = Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty.clone()),
            effect: eff.clone(),
        };
        self.unify(&fun_ty, &expected_fn, span)?;
        Ok(ret_ty)
    }

    /// Closes freshly instantiated effect-row tails collected while checking a
    /// closed-effect argument (`arg_ty <: fn_arg`) whenever the tail remains
    /// unbound, has not escaped into any pre-existing type/row variable,
    /// `arg_ty`, `eff`, or pending trait constraints, and occurs strictly
    /// covariantly in `(fn_ret, fn_eff)`.
    #[allow(clippy::too_many_arguments)]
    fn close_covariant_closed_effect_candidates(
        &mut self,
        candidates: &[crate::common::RowVarId],
        ty_vars_before: usize,
        row_vars_before: usize,
        fn_ret: &Ty,
        fn_eff: &EffectRow,
        arg_ty: &Ty,
        ambient_eff: &EffectRow,
    ) {
        fn ty_contains_eff_rv(
            u: &Unifier,
            ty: &Ty,
            target: crate::common::RowVarId,
            depth: usize,
        ) -> bool {
            if depth > 64 {
                return true;
            }
            match u.prune_ty(ty) {
                Ty::Var(id) => u.record_constraint_of(id).is_some_and(|rc| {
                    rc.fields
                        .values()
                        .any(|ft| ty_contains_eff_rv(u, ft, target, depth + 1))
                        || rc
                            .homogeneous
                            .as_ref()
                            .is_some_and(|h| ty_contains_eff_rv(u, h, target, depth + 1))
                }),
                Ty::Function { arg, ret, effect } => {
                    u.flatten_effect_row(&effect).1 == Some(target)
                        || ty_contains_eff_rv(u, &arg, target, depth + 1)
                        || ty_contains_eff_rv(u, &ret, target, depth + 1)
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                    xs.iter().any(|x| ty_contains_eff_rv(u, x, target, depth + 1))
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => {
                    ty_contains_eff_rv(u, &e, target, depth + 1)
                }
                Ty::Map(k, v)
                | Ty::EffectHandle {
                    arg: k, ret: v, ..
                } => {
                    ty_contains_eff_rv(u, &k, target, depth + 1)
                        || ty_contains_eff_rv(u, &v, target, depth + 1)
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, _) = u.flatten_field_row(&row);
                    fields
                        .values()
                        .any(|ft| ty_contains_eff_rv(u, ft, target, depth + 1))
                }
                _ => false,
            }
        }

        fn scan_polarity(
            u: &Unifier,
            ty: &Ty,
            target: crate::common::RowVarId,
            covariant: bool,
            depth: usize,
            pos: &mut bool,
            non_cov: &mut bool,
        ) {
            if *non_cov {
                return;
            }
            if depth > 64 {
                *non_cov = true;
                return;
            }
            match u.prune_ty(ty) {
                Ty::Function { arg, ret, effect } => {
                    if u.flatten_effect_row(&effect).1 == Some(target) {
                        if covariant {
                            *pos = true;
                        } else {
                            *non_cov = true;
                            return;
                        }
                    }
                    scan_polarity(u, &arg, target, !covariant, depth + 1, pos, non_cov);
                    scan_polarity(u, &ret, target, covariant, depth + 1, pos, non_cov);
                }
                Ty::Neg(inner) => {
                    scan_polarity(u, &inner, target, !covariant, depth + 1, pos, non_cov);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    for x in &xs {
                        scan_polarity(u, x, target, covariant, depth + 1, pos, non_cov);
                    }
                }
                Ty::List(e) | Ty::Set(e) => {
                    scan_polarity(u, &e, target, covariant, depth + 1, pos, non_cov);
                }
                Ty::Map(k, v) => {
                    if ty_contains_eff_rv(u, &k, target, depth + 1) {
                        *non_cov = true;
                        return;
                    }
                    scan_polarity(u, &v, target, covariant, depth + 1, pos, non_cov);
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, _) = u.flatten_field_row(&row);
                    for ft in fields.values() {
                        scan_polarity(u, ft, target, covariant, depth + 1, pos, non_cov);
                    }
                }
                Ty::Named(ref name, ref args) => {
                    let variances = u.adt_param_variances(name);
                    if variances.len() == args.len() {
                        for (arg, var) in args.iter().zip(variances) {
                            match var {
                                super::hybrid::Variance::Bivariant => {}
                                super::hybrid::Variance::Covariant => {
                                    scan_polarity(u, arg, target, covariant, depth + 1, pos, non_cov);
                                }
                                super::hybrid::Variance::Contravariant => {
                                    scan_polarity(u, arg, target, !covariant, depth + 1, pos, non_cov);
                                }
                                super::hybrid::Variance::Invariant => {
                                    if ty_contains_eff_rv(u, arg, target, depth + 1) {
                                        *non_cov = true;
                                    }
                                }
                            }
                        }
                    } else if args
                        .iter()
                        .any(|a| ty_contains_eff_rv(u, a, target, depth + 1))
                    {
                        *non_cov = true;
                    }
                }
                Ty::EffectHandle { arg, ret, .. }
                    if ty_contains_eff_rv(u, &arg, target, depth + 1)
                        || ty_contains_eff_rv(u, &ret, target, depth + 1) =>
                {
                    *non_cov = true;
                }
                _ => {}
            }
        }

        let mut seen = HashSet::new();
        for &rv in candidates {
            if !seen.insert(rv) {
                continue;
            }
            if !matches!(
                self.arena.row_vars.get(rv.0),
                Some(super::RowVarState::UnboundEffect { .. })
            ) {
                continue;
            }
            if self.flatten_effect_row(ambient_eff).1 == Some(rv) {
                continue;
            }
            if ty_contains_eff_rv(self, arg_ty, rv, 0) {
                continue;
            }
            let escaped_ty = (0..ty_vars_before.min(self.arena.ty_vars.len())).any(|i| {
                match self.arena.ty_vars.get(i) {
                    Some(super::TyVarState::Link(t)) => ty_contains_eff_rv(self, t, rv, 0),
                    Some(super::TyVarState::Unbound {
                        record: Some(rc), ..
                    }) => {
                        rc.fields
                            .values()
                            .any(|ft| ty_contains_eff_rv(self, ft, rv, 0))
                            || rc
                                .homogeneous
                                .as_ref()
                                .is_some_and(|h| ty_contains_eff_rv(self, h, rv, 0))
                    }
                    _ => false,
                }
            });
            if escaped_ty {
                continue;
            }
            let escaped_row = (0..row_vars_before.min(self.arena.row_vars.len())).any(|i| {
                match self.arena.row_vars.get(i) {
                    Some(super::RowVarState::LinkEffect(er)) => {
                        self.flatten_effect_row(er).1 == Some(rv)
                    }
                    Some(super::RowVarState::LinkField(fr)) => {
                        let (fields, _) = self.flatten_field_row(fr);
                        fields
                            .values()
                            .any(|ft| ty_contains_eff_rv(self, ft, rv, 0))
                    }
                    _ => false,
                }
            });
            if escaped_row {
                continue;
            }
            let in_wanted = self.traits.wanted_stack.iter().any(|frame| {
                frame.iter().any(|wc| {
                    wc.effect
                        .as_ref()
                        .is_some_and(|e| self.flatten_effect_row(e).1 == Some(rv))
                        || ty_contains_eff_rv(self, &wc.ty, rv, 0)
                })
            }) || self.traits.smartmatch_stack.iter().any(|frame| {
                frame.iter().any(|sm| {
                    self.flatten_effect_row(&sm.eff).1 == Some(rv)
                        || ty_contains_eff_rv(self, &sm.lhs_ty, rv, 0)
                        || ty_contains_eff_rv(self, &sm.rhs_ty, rv, 0)
                })
            });
            if in_wanted {
                continue;
            }
            let mut pos = self.flatten_effect_row(fn_eff).1 == Some(rv);
            let mut non_cov = false;
            scan_polarity(self, fn_ret, rv, true, 0, &mut pos, &mut non_cov);
            if pos && !non_cov {
                self.set_row_var(rv, super::RowVarState::LinkEffect(EffectRow::Empty));
            }
        }
    }

    pub(super) fn infer_binop(
        &mut self,
        op: BinOp,
        left: &Spanned<SST>,
        right: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let lt = self.infer(left, eff)?;
        let rt = self.infer(right, eff)?;

        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow => {
                if matches!(self.prune_ty(&lt), Ty::Regex)
                    || matches!(self.prune_ty(&rt), Ty::Regex)
                {
                    return Err(Syntax::error(
                        "Type `Regex` does not support numeric operations (if you intended division `/`, add spaces around `/` like `a / b` so `/.../` is not lexed as a regex literal)",
                        span,
                    ));
                }
                let numeric = self.fresh_ty_var(VarKind::Numeric);
                self.unify(&lt, &numeric, &left.span)?;
                self.unify(&rt, &numeric, &right.span)?;
                Ok(numeric)
            }
            BinOp::Concat => {
                let w_lt = self.widen_singleton_or_refinement(&lt);
                let w_rt = self.widen_singleton_or_refinement(&rt);
                self.unify(&w_lt, &Ty::String, &left.span)?;
                self.unify(&w_rt, &Ty::String, &right.span)?;
                Ok(Ty::String)
            }
            BinOp::SeqConcat => {
                let seq = self.fresh_ty_var(VarKind::Seq);
                self.unify(&lt, &seq, &left.span)?;
                self.unify(&rt, &seq, &right.span)?;
                Ok(seq)
            }
            BinOp::Less | BinOp::LessEqual | BinOp::Greater | BinOp::GreaterEqual => {
                if matches!(self.prune_ty(&lt), Ty::String)
                    || matches!(self.prune_ty(&rt), Ty::String)
                {
                    return Err(Syntax::error(
                        "Ordering operators `<`, `<=`, `>`, `>=` only accept numeric types (`Int`, `Float`, `Rat`); for `String` ordering use `str-compare` or `std.ord` (e.g. `str-compare a b < 0` or `std.ord.sort-with std.ord.compare-str xs`)",
                        span,
                    ));
                }
                let numeric = self.fresh_ty_var(VarKind::Numeric);
                self.unify(&lt, &numeric, &left.span)?;
                self.unify(&rt, &numeric, &right.span)?;
                Ok(Ty::Bool)
            }
            BinOp::Equal | BinOp::NotEqual => {
                let w_lt = self.widen_singleton_or_refinement(&lt);
                let w_rt = self.widen_singleton_or_refinement(&rt);
                self.unify(&w_lt, &w_rt, span)?;
                Ok(Ty::Bool)
            }
            BinOp::SmartMatch => {
                let sm = super::DeferredSmartMatch {
                    lhs_ty: lt,
                    rhs_ty: rt,
                    eff: eff.clone(),
                    lhs_span: left.span.clone(),
                    rhs_span: right.span.clone(),
                    span: span.clone(),
                };
                if matches!(self.prune_ty(&sm.rhs_ty), Ty::Var(_))
                    || !self.resolve_concrete_smartmatch_into_wanted(&sm, None, true)?
                {
                    self.push_deferred_smartmatch(sm);
                }
                Ok(Ty::Bool)
            }
        }
    }
}

fn collect_pattern_syms(pat: &Pattern<UniqueSymbol>, out: &mut Vec<UniqueSymbol>) {
    match pat {
        Pattern::Wildcard | Pattern::Lit(_) => {}
        Pattern::Symbol(sym) => out.push(*sym),
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pattern_syms(&inner.item, out);
        }
        Pattern::Tuple(elems) => {
            for e in elems {
                collect_pattern_syms(&e.item, out);
            }
        }
        Pattern::List { head, rest } => {
            for e in head {
                collect_pattern_syms(&e.item, out);
            }
            if let Some(r) = rest {
                collect_pattern_syms(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, fpat) in fields {
                collect_pattern_syms(&fpat.item, out);
            }
        }
        Pattern::As(alias, inner) => {
            out.push(alias.item);
            collect_pattern_syms(&inner.item, out);
        }
    }
}

/// Exhaustively collects every symbol bound in the enclosing lexical scope
/// within `sst`, recursing through all non-scoped subexpressions (`Base::*`)
/// and stopping only at child lexical scopes (`ScopedLambda`, `ScopedModule`,
/// `ScopedHandle`, `ScopedRestart`, `ScopedDefer`) and arm-scoped branches.
fn collect_non_scoped_bound_syms(sst: &SST, out: &mut Vec<UniqueSymbol>) {
    match sst {
        SST::ScopedLambda(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_)
        | SST::ScopedDefer(_) => {}
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Builtin(_)
            | Base::EffectAlias(_, _)
            | Base::Pub(_)
            | Base::Use(_) => {}
            Base::Effect(sym, _) => out.push(*sym),
            Base::Trait(td) => {
                out.push(td.sym.item);
                for m in &td.methods {
                    out.push(m.sym.item);
                }
            }
            Base::Impl(imp) => {
                out.push(imp.dict_sym);
                for (_, _, body) in &imp.methods {
                    collect_non_scoped_bound_syms(&body.item, out);
                }
            }
            Base::TypeDecl(td) => match &td.body {
                crate::construct::tree::TypeDeclBody::Adt(_)
                | crate::construct::tree::TypeDeclBody::Alias(_) => {}
                crate::construct::tree::TypeDeclBody::Contract {
                    predicate,
                    check_sym,
                    ..
                } => {
                    out.push(*check_sym);
                    collect_non_scoped_bound_syms(&predicate.item, out);
                }
                crate::construct::tree::TypeDeclBody::Record { contract, .. } => {
                    if let Some(c) = contract {
                        out.push(c.check_sym);
                        collect_non_scoped_bound_syms(&c.predicate.item, out);
                    }
                }
            },
            Base::Assign(pat, expr)
            | Base::DeclareMut(pat, expr)
            | Base::MutAssign(pat, expr) => {
                collect_pattern_syms(&pat.item, out);
                collect_non_scoped_bound_syms(&expr.item, out);
            }
            Base::Block(stmts) | Base::Tuple(stmts) | Base::List(stmts) => {
                for s in stmts {
                    collect_non_scoped_bound_syms(&s.item, out);
                }
            }
            Base::Record(fields) | Base::NominalRecord(_, fields) => {
                for (_, val) in fields {
                    collect_non_scoped_bound_syms(&val.item, out);
                }
            }
            Base::RecordUpdate(base_expr, fields)
            | Base::NominalRecordUpdate(_, base_expr, fields) => {
                collect_non_scoped_bound_syms(&base_expr.item, out);
                for (_, val) in fields {
                    collect_non_scoped_bound_syms(&val.item, out);
                }
            }
            Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Module(e, _) => {
                collect_non_scoped_bound_syms(&e.item, out);
            }
            Base::TypeUse(tu) => {
                collect_non_scoped_bound_syms(&tu.0.item, out);
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_non_scoped_bound_syms(&a.item, out);
                collect_non_scoped_bound_syms(&b.item, out);
            }
            // `If` branches and `Match` arms enter arm-local scopes in `hoist.rs`,
            // while `cond` and `scrutinee` evaluate in the enclosing lexical scope.
            Base::If(cond, _, _) => {
                collect_non_scoped_bound_syms(&cond.item, out);
            }
            Base::Match(scrutinee, _) => {
                collect_non_scoped_bound_syms(&scrutinee.item, out);
            }
            Base::Restart { body, .. } | Base::Handle { body, .. } => {
                collect_non_scoped_bound_syms(&body.item, out);
            }
        },
    }
}
