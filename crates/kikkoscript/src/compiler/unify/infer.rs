use crate::{
    common::{
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
        ty::{EffectRow, EffectTag, FieldRow, Scheme, SingletonTy, Ty, TyVarId, VarKind},
    },
    compat::*,
    compiler::{exhaust, syntax::Syntax},
    construct::{
        symbol::UniqueSymbol,
        tree::{
            Base, BinOp, HandleArmMatch, MatchArm, Pattern, ScopedHandle, ScopedLambda,
            ScopedModule, ScopedRestart, TypeExpr, UnaryOp, SST,
        },
    },
};

use super::{
    decls::{collect_sst_refs, is_non_expansive, pattern_has_mut},
    Unifier,
};

impl Unifier {
    // -------------------------------------------------------------------------
    // Expression & Pattern Type Inference
    // -------------------------------------------------------------------------

    pub(super) fn infer(&mut self, sst: &Spanned<SST>, eff: &EffectRow) -> Result<Ty, Syntax> {
        let span = &sst.span;
        match &sst.item {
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
                            self.decimal_lit_vars.push((span.key(), id));
                        }
                        ty
                    }
                    Lit::Boolean(_) => Ty::Bool,
                    Lit::String(_) => Ty::String,
                    Lit::Keyword(_) => Ty::Keyword,
                }),

                Base::Symbol(sym) => {
                    let scheme = self.env.get(sym).cloned().ok_or_else(|| {
                        let name = self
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
                                let checks = self.contract_chain_for_type_expr(&payload_te.item, true);
                                if !checks.is_empty() {
                                    self.add_effect_tag(&fn_eff, EffectTag::condition(), span)?;
                                    self.trait_plan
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
                        let mark = self.begin_trail();
                        if self.unify(&elem_ty, &item_ty, &item.span).is_ok() {
                            self.commit_trail(mark);
                            seen_tys.push((item_ty, item.span.clone()));
                        } else {
                            self.rollback_trail(mark);
                            let w_elem = self.widen_set_types_deep(&elem_ty);
                            let w_item = self.widen_set_types_deep(&item_ty);
                            if w_elem != self.prune_ty(&elem_ty) || w_item != self.prune_ty(&item_ty) {
                                let widened_var = self.fresh_ty_var(VarKind::Any);
                                for (prev_ty, prev_sp) in &seen_tys {
                                    let w_prev = self.widen_set_types_deep(prev_ty);
                                    self.unify(&widened_var, &w_prev, prev_sp)?;
                                }
                                self.unify(&widened_var, &w_item, &item.span)?;
                                elem_ty = widened_var;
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
                    let (expected_fields, _struct_ty, result_ty, checks) =
                        self.instantiate_record_def(rec_name, span)?;
                    let mut seen = HashSet::new();
                    for (fname, val) in fields {
                        if !seen.insert(fname.as_str()) {
                            return Err(Syntax::error(
                                &format!("Duplicate field `{}` in record `{}`", fname, rec_name),
                                &val.span,
                            ));
                        }
                        let Some(expected_fty) = expected_fields.get(fname) else {
                            let declared: Vec<&str> =
                                expected_fields.keys().map(|s| s.as_str()).collect();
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
                        self.add_effect_tag(eff, EffectTag::condition(), span)?;
                        self.trait_plan
                            .contract_ascribe_sites
                            .insert(span.key(), checks);
                    }
                    Ok(result_ty)
                }

                Base::RecordUpdate(base, fields) => {
                    let base_ty = self.infer(base, eff)?;
                    let open_row = self.fresh_field_row();
                    self.unify(&base_ty, &Ty::Record(open_row.clone()), &base.span)?;

                    let mut updated_vals = Vec::with_capacity(fields.len());
                    for (name, val) in fields {
                        updated_vals.push((name.clone(), self.infer(val, eff)?));
                    }

                    // Leijen Scoped Labels: `{ ..base, k: v }` extends or shadows
                    // `base`'s row on the outside without requiring `k` to exist
                    // on `base`, preserving all untouched fields in `tail`.
                    // Always flatten `open_row` (not `prune_ty(&base_ty)`) so in-module
                    // `opaque type` aliases unsealed during unification never fall back
                    // to an unconstrained bogus row variable.
                    let (mut result_fields, tail) = self.flatten_field_row(&open_row);
                    for (name, val_ty) in updated_vals {
                        result_fields.insert(name, val_ty);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(result_fields, tail)))
                }

                Base::NominalRecordUpdate(rec_name, base, fields) => {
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
                            let declared: Vec<&str> =
                                expected_fields.keys().map(|s| s.as_str()).collect();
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
                        self.add_effect_tag(eff, EffectTag::condition(), span)?;
                        self.trait_plan
                            .contract_ascribe_sites
                            .insert(span.key(), checks);
                    }
                    Ok(result_ty)
                }

                Base::Field(rec, field) => {
                    // Preserve polymorphic schemes (and trait constraints) when projecting
                    // directly from a statically known module (e.g. `m.id 1`, `m.describe 42`).
                    if let Some(scheme) = self.lookup_module_field_scheme(rec, field) {
                        if scheme.trait_bounds.is_empty() {
                            return self.instantiate(&scheme, span);
                        }
                        let mut ty_subst: HashMap<TyVarId, Ty> = HashMap::new();
                        for &(id, kind) in &scheme.ty_vars {
                            ty_subst.insert(id, self.fresh_ty_var(kind));
                        }
                        let mut row_subst: HashMap<crate::common::ty::RowVarId, crate::common::ty::RowVarId> =
                            HashMap::new();
                        for &rv in &scheme.row_vars {
                            let fresh = match self.row_vars[rv.0] {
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
                                    self.row_vars[fresh_rv.0].clone()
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
                                } = self.row_vars[fresh_rv.0].clone()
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
                            let inst_bound_ty =
                                super::traits::instantiate_bound_target(bound, &ty_subst);
                            let inst_eff = self.instantiated_bound_effect(bound, &row_subst);
                            let cid = self.push_wanted_constraint(
                                trait_name,
                                inst_bound_ty,
                                inst_eff,
                                span.clone(),
                                Some(method_name.clone()),
                            );
                            self.trait_plan.field_method_sites.insert(
                                field_key,
                                (method_name, super::DictExpr::Deferred(cid)),
                            );
                        } else {
                            let mut args = Vec::with_capacity(scheme.trait_bounds.len());
                            for bound in &scheme.trait_bounds {
                                let inst_bound_ty =
                                    super::traits::instantiate_bound_target(bound, &ty_subst);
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
                            self.trait_plan.field_call_sites.insert(field_key, args);
                        }
                        return Ok(inst_ty);
                    }
                    let rec_ty = self.infer(rec, eff)?;
                    let field_ty = self.fresh_ty_var(VarKind::Any);
                    let tail = self.fresh_field_row();
                    let expected = Ty::Record(FieldRow::Extend {
                        label: field.clone(),
                        ty: Box::new(field_ty.clone()),
                        tail: Box::new(tail),
                    });
                    self.unify(&rec_ty, &expected, span)?;
                    Ok(field_ty)
                }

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
                    "`record-merge` must be applied directly to two records (or use `{ ..base, ..mixin }`)",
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
                        self.add_effect_tag(eff, EffectTag::condition(), &ty_expr.span)?;
                        self.trait_plan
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

                Base::UnaryOp(UnaryOp::Neg, operand) => {
                    let op_ty = self.infer(operand, eff)?;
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
                let _ = self.infer(&sl.body, eff)?;
                Ok(Ty::Unit)
            }
        }
    }

    #[inline(never)]
    fn infer_type_use(
        &mut self,
        module_expr: &Spanned<SST>,
        imports: &[(String, String)],
    ) -> Result<Ty, Syntax> {
        if let Some(mt) = self.lookup_module_traits(module_expr) {
            for (orig_name, local_name) in imports {
                if let Some((tdef, ctors)) = mt.types.get(orig_name) {
                    let mut imported_def = tdef.clone();
                    if let Some((field_name, _kind)) = mt.contracts.get(orig_name) {
                        let access = match &module_expr.item {
                            SST::Base(Base::Symbol(mod_sym)) => Some(super::DictAccess::ModuleField(
                                *mod_sym,
                                field_name.clone(),
                            )),
                            SST::Base(Base::Field(outer, seg)) => {
                                if let SST::Base(Base::Symbol(outer_sym)) = &outer.item {
                                    Some(super::DictAccess::NestedModuleField(
                                        *outer_sym,
                                        seg.clone(),
                                        field_name.clone(),
                                    ))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(acc) = access {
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
                    }
                    self.type_defs.insert(local_name.clone(), imported_def);
                    for (ctor, adt) in ctors {
                        self.ctor_to_adt.insert(ctor.clone(), adt.clone());
                    }
                }
            }
        }
        Ok(Ty::Unit)
    }

    pub(super) fn lookup_module_traits(
        &self,
        rec: &Spanned<SST>,
    ) -> Option<super::ModuleTraitExports> {
        match &rec.item {
            SST::Base(Base::Symbol(sym)) => self.module_traits.get(sym).cloned(),
            SST::Base(Base::Field(outer, seg)) => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.nested_module_traits
                        .get(sym)?
                        .get(seg)
                        .cloned()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn lookup_module_field_scheme(&self, rec: &Spanned<SST>, field: &str) -> Option<Scheme> {
        match &rec.item {
            SST::Base(Base::Symbol(sym)) => {
                self.module_schemes.get(sym)?.get(field).cloned()
            }
            SST::Base(Base::Field(outer, seg)) => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.nested_module_schemes
                        .get(sym)?
                        .get(seg)?
                        .get(field)
                        .cloned()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(super) fn register_effect_decl(&mut self, sym: UniqueSymbol, name: &str, span: &Span) {
        if let Some(existing) = self.env.get(&sym) {
            if let Ty::EffectHandle { tag, .. } = &existing.ty {
                self.effect_tags_by_name.insert(name.to_string(), tag.clone());
            }
            return;
        }
        let tag = self.fresh_effect_tag(name.to_string());
        if let Some(scope) = self.effect_scope_stack.last_mut() {
            scope.push(tag.clone());
        }
        self.effect_tags_by_name
            .entry(name.to_string())
            .or_insert_with(|| tag.clone());
        let is_builtin = span.source().is_builtin_std();
        let is_std_par = name == "Par-Map" && is_builtin;
        if is_std_par {
            // `std.par`'s `Par-Map` is parametrically polymorphic with a strictly
            // pure callback: `forall a b. ((a -> b), [a]) -> [b]`.
            self.level += 1;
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
            self.level -= 1;
            let scheme = self.generalize_unbounded(&eff_ty);
            self.poly_effect_schemes.insert(tag, scheme.clone());
            self.env.insert(sym, scheme);
            return;
        }
        let arg = self.fresh_ty_var(VarKind::Any);
        let ret = self.fresh_ty_var(VarKind::Any);
        if !is_builtin {
            self.effect_tag_handles
                .insert(tag.clone(), (arg.clone(), ret.clone(), span.clone()));
        }
        let eff_ty = Ty::EffectHandle {
            tag,
            arg: Box::new(arg),
            ret: Box::new(ret),
        };
        self.env.insert(sym, Scheme::mono(eff_ty));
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
        let is_root = core::mem::replace(&mut self.in_root_block, false);
        let pre_mut_syms: Vec<UniqueSymbol> = if !is_root && !self.mutable_symbols.is_empty() {
            self.mutable_symbols
                .iter()
                .filter(|s| self.env.contains_key(s))
                .copied()
                .collect()
        } else {
            Vec::new()
        };
        if !is_root {
            self.effect_scope_stack.push(Vec::new());
        }
        let res = self.infer_block_inner(stmts, eff);
        let local_tags = if !is_root {
            self.effect_scope_stack.pop().unwrap_or_default()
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
        // recursive ADTs and forward type references resolve cleanly.
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.register_type_decl(td, &stmt.span)?;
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
        let mut remaining_forward_defs = forward_syms.len();

        if !forward_syms.is_empty() {
            forward_group_active = true;
            self.level += 1;
            for &sym in &forward_syms {
                let placeholder = self.fresh_ty_var(VarKind::Any);
                self.env.insert(sym, Scheme::mono(placeholder));
            }
        }

        let mut last_ty = Ty::Unit;
        for stmt in stmts {
            if forward_group_active {
                if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                    if let Some(sym) = single_pattern_sym(&pat.item) {
                        if forward_syms.remove(&sym) {
                            let existing = self.env[&sym].ty.clone();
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
                                    self.add_effect_tag(eff, EffectTag::condition(), &pat.span)?;
                                    self.trait_plan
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
                                if let Some(name) = self.symbol_names.get(&sym).map(|s| s.as_str())
                                {
                                    if name == "not" {
                                        self.prelude_not_sym = Some(sym);
                                    } else if name == "std" {
                                        self.std_root_sym = Some(sym);
                                    }
                                }
                            }
                            if is_non_expansive(expr, &self.mutable_symbols)
                                && !self.mutable_symbols.contains(&sym)
                            {
                                forward_pending_gen.push((sym, existing));
                            } else {
                                self.clamp_levels(&existing, self.level - 1);
                            }
                            remaining_forward_defs -= 1;
                            if remaining_forward_defs == 0 {
                                self.level -= 1;
                                forward_group_active = false;
                                for (gsym, gty) in forward_pending_gen.drain(..) {
                                    let scheme = self.generalize_checked(&gty, &stmt.span)?;
                                    self.env.insert(gsym, scheme);
                                }
                            }
                            last_ty = Ty::Unit;
                            continue;
                        }
                    }
                }
            }

            last_ty = self.infer(stmt, eff)?;
        }

        if forward_group_active {
            self.level -= 1;
        }

        Ok(last_ty)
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
        } = pat.item
        {
            let mod_map = match &expr.item {
                SST::Base(Base::Symbol(sym)) => self.module_schemes.get(sym).cloned(),
                SST::Base(Base::Field(outer, seg)) => {
                    if let SST::Base(Base::Symbol(sym)) = &outer.item {
                        self.nested_module_schemes
                            .get(sym)
                            .and_then(|m| m.get(seg))
                            .cloned()
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(schemes) = mod_map {
                let mut all_symbol_pats = true;
                for (field, sub_pat) in field_pats {
                    if !matches!(sub_pat.item, Pattern::Symbol(_)) || !schemes.contains_key(field) {
                        all_symbol_pats = false;
                        break;
                    }
                }
                if all_symbol_pats {
                    let mod_traits_opt = self.lookup_module_traits(expr);
                    let mut imported_trait_names: HashSet<String> = HashSet::new();
                    for (field, sub_pat) in field_pats {
                        if let Pattern::Symbol(local_sym) = sub_pat.item {
                            let scheme = schemes[field].clone();
                            let bound_trait_names: Vec<String> = scheme
                                .trait_bounds
                                .iter()
                                .map(|b| b.trait_name.clone())
                                .collect();
                            self.env.insert(local_sym, scheme);
                            if self.is_std_map_module_expr(expr) {
                                match field.as_str() {
                                    "map-get-in" => {
                                        self.std_map_path_fns.insert(local_sym, 1);
                                    }
                                    "map-assoc-in" => {
                                        self.std_map_path_fns.insert(local_sym, 2);
                                    }
                                    "map-update-in" => {
                                        self.std_map_path_fns.insert(local_sym, 3);
                                    }
                                    _ => {}
                                }
                            }
                            if let Some(ref mt) = mod_traits_opt {
                                if let Some(tdef) = mt.traits.get(field) {
                                    self.trait_defs.insert(tdef.name.clone(), tdef.clone());
                                    imported_trait_names.insert(tdef.name.clone());
                                }
                                if let Some((tname, mname)) = mt.method_to_trait.get(field) {
                                    if let Some(tdef) = mt.traits.get(tname) {
                                        self.trait_defs.insert(tdef.name.clone(), tdef.clone());
                                    }
                                    self.trait_method_syms
                                        .insert(local_sym, (tname.clone(), mname.clone()));
                                    imported_trait_names.insert(tname.clone());
                                }
                                // When importing a constrained function (e.g. `use std.fmt.{ fmt-kv }`
                                // or `use std.pred.{ matches }`), bring the module's impls for its
                                // bound traits into scope so callers can use it without extra boilerplate.
                                for bname in &bound_trait_names {
                                    if let Some(tdef) = mt.traits.get(bname) {
                                        self.trait_defs.insert(tdef.name.clone(), tdef.clone());
                                    }
                                    imported_trait_names.insert(bname.clone());
                                }
                                // Also bring `Accepts` impls exported by the imported module into scope
                                // so `val ~~ pat` works immediately after `use std.pred.{ in-range }`.
                                if mt.impls.iter().any(|i| i.trait_name == "Accepts") {
                                    imported_trait_names.insert("Accepts".to_string());
                                }
                            }
                            // Also propagate nested submodule exports if imported.
                            if let SST::Base(Base::Symbol(parent_sym)) = &expr.item {
                                if let Some(sub_mod) = self
                                    .nested_module_schemes
                                    .get(parent_sym)
                                    .and_then(|m| m.get(field))
                                    .cloned()
                                {
                                    self.module_schemes.insert(local_sym, sub_mod);
                                }
                                if let Some(sub_tr) = self
                                    .nested_module_traits
                                    .get(parent_sym)
                                    .and_then(|m| m.get(field))
                                    .cloned()
                                {
                                    self.module_traits.insert(local_sym, sub_tr);
                                }
                            }
                        }
                    }
                    // Import lexical `impl` dictionaries exported by the module.
                    if let Some(mt) = mod_traits_opt {
                        for imp in mt.impls {
                            if imported_trait_names.contains(&imp.trait_name)
                                || self.trait_defs.contains_key(&imp.trait_name)
                            {
                                let access = match &expr.item {
                                    SST::Base(Base::Symbol(mod_sym)) => {
                                        super::DictAccess::ModuleField(
                                            *mod_sym,
                                            imp.dict_field_name.clone(),
                                        )
                                    }
                                    SST::Base(Base::Field(outer, seg)) => {
                                        if let SST::Base(Base::Symbol(outer_sym)) = &outer.item {
                                            super::DictAccess::NestedModuleField(
                                                *outer_sym,
                                                seg.clone(),
                                                imp.dict_field_name.clone(),
                                            )
                                        } else {
                                            imp.access.clone()
                                        }
                                    }
                                    _ => imp.access.clone(),
                                };
                                let imported_imp = super::ImplDef {
                                    access,
                                    ..imp
                                };
                                let already = self.impl_defs.iter().any(|e| {
                                    e.trait_name == imported_imp.trait_name
                                        && e.dict_field_name == imported_imp.dict_field_name
                                });
                                if !already {
                                    self.impl_defs.push(imported_imp);
                                }
                            }
                        }
                        // Also propagate module-exported boundary contract access paths.
                        for (cname, (field_name, _kind)) in &mt.contracts {
                            let access = match &expr.item {
                                SST::Base(Base::Symbol(mod_sym)) => {
                                    super::DictAccess::ModuleField(*mod_sym, field_name.clone())
                                }
                                SST::Base(Base::Field(outer, seg)) => {
                                    if let SST::Base(Base::Symbol(outer_sym)) = &outer.item {
                                        super::DictAccess::NestedModuleField(
                                            *outer_sym,
                                            seg.clone(),
                                            field_name.clone(),
                                        )
                                    } else {
                                        continue;
                                    }
                                }
                                _ => continue,
                            };
                            match self.type_defs.get_mut(cname) {
                                Some(super::TypeDef::Contract { check_access, .. }) => {
                                    *check_access = access;
                                }
                                Some(super::TypeDef::Record(rec)) => {
                                    if let Some((ref mut check_access, _)) = rec.contract {
                                        *check_access = access;
                                    }
                                }
                                _ => {}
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
            if let Some(existing) = self.env.get(&sym).cloned() {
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
                    self.unify(&existing.ty, &rhs_ty, &pat.span)?;
                }
                let mut checks = self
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
                    self.add_effect_tag(eff, EffectTag::condition(), &pat.span)?;
                    self.trait_plan
                        .contract_assign_sites
                        .insert(pat.span.key(), checks);
                }
                return Ok(());
            }

            let is_mut = self.mutable_symbols.contains(&sym);
            // Preserve polymorphic schemes when re-binding a statically known
            // module field (`f = m.id`, or REPL wrapper `assert-eq = __repl_env.assert-eq`).
            if !is_mut && ty_ann.is_none() {
                if let SST::Base(Base::Field(rec, field)) = &expr.item {
                    if let Some(field_scheme) = self.lookup_module_field_scheme(rec, field) {
                        if field_scheme.trait_bounds.is_empty() {
                            self.env.insert(sym, field_scheme);
                            return Ok(());
                        }
                    }
                }
            }
            let assign_contract_checks = ty_ann
                .map(|ann| self.contract_chain_for_type_expr(&ann.item, true))
                .unwrap_or_default();
            let non_exp = !is_mut
                && assign_contract_checks.is_empty()
                && is_non_expansive(expr, &self.mutable_symbols);

            // Check for direct self-recursion (`f = pat -> ... f ...`).
            let mut rhs_refs = HashSet::new();
            collect_sst_refs(expr, &mut rhs_refs);
            let is_self_rec = rhs_refs.contains(&sym);

            if non_exp {
                self.level += 1;
            }
            self.push_ann_scope(HashMap::new());
            let (ann_ty, explicit_bounds) = match ty_ann {
                Some(ann) => {
                    let (t, bounds) = self.resolve_maybe_constrained_type(ann)?;
                    (Some(t), bounds)
                }
                None => (None, Vec::new()),
            };
            let prev_givens_len = self.given_dicts.len();
            let mut explicit_bounds_with_syms: Vec<(crate::common::ty::TraitBound, UniqueSymbol)> =
                Vec::with_capacity(explicit_bounds.len());
            for bound in &explicit_bounds {
                let p_sym = UniqueSymbol(self.next_synthetic_sym);
                self.next_synthetic_sym += 1;
                let given_eff = if let Some(ev) = bound.eff_var {
                    Some(EffectRow::Var(ev))
                } else if self
                    .trait_defs
                    .get(&bound.trait_name)
                    .is_some_and(|td| td.effect_param.is_some())
                {
                    Some(EffectRow::Empty)
                } else {
                    None
                };
                explicit_bounds_with_syms.push((bound.clone(), p_sym));
                self.given_dicts.push(super::GivenDict {
                    trait_name: bound.trait_name.clone(),
                    target_ty: bound.target_ty(),
                    effect: given_eff,
                    expr: super::DictExpr::LocalParam(p_sym),
                });
            }
            self.wanted_stack.push(Vec::new());

            let placeholder = if is_self_rec {
                let v = ann_ty
                    .clone()
                    .unwrap_or_else(|| self.fresh_ty_var(VarKind::Any));
                self.env.insert(sym, Scheme::mono(v.clone()));
                Some(v)
            } else {
                None
            };

            let bidirectional_union = ann_ty.as_ref().is_some_and(|t| {
                self.ty_needs_bidirectional(t)
                    || (matches!(self.prune_ty(t), Ty::Int | Ty::Bool | Ty::String)
                        && matches!(
                            &expr.item,
                            SST::Base(
                                Base::Block(_) | Base::If(..) | Base::Match(..) | Base::List(_)
                            ) | SST::ScopedHandle(_)
                                | SST::ScopedRestart(_)
                        ))
            });

            // Track static module polymorphic export schemes and trait exports when `m = mod { ... }`.
            let infer_rhs_res: Result<_, Syntax> = if bidirectional_union {
                let target_ann = ann_ty.clone().unwrap();
                let prev_spans = self.pending_inter_arm_spans.take();
                if let Some(ann) = ty_ann {
                    if let TypeExpr::Intersection(arm_exprs) = &ann.item {
                        self.pending_inter_arm_spans =
                            Some(arm_exprs.iter().map(|a| a.span.clone()).collect());
                    }
                }
                let res = self
                    .check_expr(expr, &target_ann, eff)
                    .map(|()| (target_ann, None, None, None, None));
                self.pending_inter_arm_spans = prev_spans;
                res
            } else {
                match &expr.item {
                    SST::ScopedModule(sm) => self
                        .infer_module_detailed(sm, eff)
                        .map(|(ty, exports, nested, mod_tr, nested_tr)| {
                            (ty, Some(exports), Some(nested), Some(mod_tr), Some(nested_tr))
                        }),
                    SST::Base(Base::Symbol(other)) => self.infer(expr, eff).map(|ty| {
                        let ex = self.module_schemes.get(other).cloned();
                        let nx = self.nested_module_schemes.get(other).cloned();
                        let mt = self.module_traits.get(other).cloned();
                        let nt = self.nested_module_traits.get(other).cloned();
                        (ty, ex, nx, mt, nt)
                    }),
                    SST::Base(Base::Field(outer, seg)) => self.infer(expr, eff).map(|ty| {
                        if let SST::Base(Base::Symbol(other)) = &outer.item {
                            let ex = self
                                .nested_module_schemes
                                .get(other)
                                .and_then(|m| m.get(seg))
                                .cloned();
                            let mt = self
                                .nested_module_traits
                                .get(other)
                                .and_then(|m| m.get(seg))
                                .cloned();
                            (ty, ex, None, mt, None)
                        } else {
                            (ty, None, None, None, None)
                        }
                    }),
                    _ => self.infer(expr, eff).map(|ty| (ty, None, None, None, None)),
                }
            };
            self.pop_ann_scope();

            let (rhs_ty, mod_exports, nested_exports, mod_traits_out, nested_traits_out) =
                match infer_rhs_res {
                    Ok(v) => v,
                    Err(err) => {
                        self.given_dicts.truncate(prev_givens_len);
                        self.wanted_stack.pop();
                        if non_exp {
                            self.level -= 1;
                        }
                        return Err(err);
                    }
                };
            let rhs_wanted = self.wanted_stack.pop().unwrap_or_default();

            let unify_res: Result<Ty, Syntax> = (|| {
                let final_ty = if !bidirectional_union {
                    if let Some(ann) = ann_ty {
                        if self.ty_needs_bidirectional(&rhs_ty) {
                            self.check_subtype(&rhs_ty, &ann, &ty_ann.unwrap().span)?;
                            ann
                        } else {
                            self.unify(&rhs_ty, &ann, &ty_ann.unwrap().span)?;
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
                Ok(final_ty)
            })();
            let final_ty = match unify_res {
                Ok(t) => t,
                Err(err) => {
                    self.given_dicts.truncate(prev_givens_len);
                    if non_exp {
                        self.level -= 1;
                    }
                    return Err(err);
                }
            };

            // Enforce boundary contracts on the binding's value or function signature.
            let contract_res: Result<(), Syntax> = (|| {
                if !assign_contract_checks.is_empty() {
                    self.add_effect_tag(eff, EffectTag::condition(), &pat.span)?;
                    self.trait_plan
                        .contract_assign_sites
                        .insert(pat.span.key(), assign_contract_checks.clone());
                    if is_mut {
                        self.mut_sym_contracts.insert(sym, assign_contract_checks);
                    }
                }
                if let Some(ann) = ty_ann {
                    self.attach_fn_type_contracts(expr, &ann.item, &final_ty, &ann.span)?;
                }
                Ok(())
            })();
            if let Err(err) = contract_res {
                self.given_dicts.truncate(prev_givens_len);
                if non_exp {
                    self.level -= 1;
                }
                return Err(err);
            }

            if non_exp {
                self.level -= 1;
                let mut scheme = match self.generalize_checked(&final_ty, &pat.span) {
                    Ok(s) => s,
                    Err(err) => {
                        self.given_dicts.truncate(prev_givens_len);
                        return Err(err);
                    }
                };
                let explicit_opt = if explicit_bounds_with_syms.is_empty() {
                    None
                } else {
                    Some(explicit_bounds_with_syms.as_slice())
                };
                let abstracted = self.resolve_wanted_for_scope(
                    rhs_wanted,
                    Some(sym),
                    &scheme.ty_vars,
                    &scheme.row_vars,
                    explicit_opt,
                    false,
                );
                self.given_dicts.truncate(prev_givens_len);
                scheme.trait_bounds = abstracted?;
                self.env.insert(sym, scheme);
            } else {
                self.clamp_levels(&final_ty, self.level);
                let res = self.resolve_wanted_for_scope(rhs_wanted, None, &[], &[], None, false);
                self.given_dicts.truncate(prev_givens_len);
                let _ = res?;
                self.env.insert(sym, Scheme::mono(final_ty));
            }

            if pat.span.source().is_builtin_std() {
                if let Some(name) = self.symbol_names.get(&sym).map(|s| s.as_str()) {
                    if name == "not" {
                        self.prelude_not_sym = Some(sym);
                    } else if name == "std" {
                        self.std_root_sym = Some(sym);
                    }
                }
            }
            if self.is_std_map_module_expr(expr) {
                self.std_map_mod_syms.insert(sym);
            }
            if let Some(exports) = mod_exports {
                self.module_schemes.insert(sym, exports);
            }
            if let Some(nested) = nested_exports {
                if !nested.is_empty() {
                    self.nested_module_schemes.insert(sym, nested);
                }
            }
            if let Some(mt) = mod_traits_out {
                for (cname, (field_name, _kind)) in &mt.contracts {
                    let access = super::DictAccess::ModuleField(sym, field_name.clone());
                    match self.type_defs.get_mut(cname) {
                        Some(super::TypeDef::Contract { check_access, .. }) => {
                            *check_access = access;
                        }
                        Some(super::TypeDef::Record(rec)) => {
                            if let Some((ref mut check_access, _)) = rec.contract {
                                *check_access = access;
                            }
                        }
                        _ => {}
                    }
                }
                self.module_traits.insert(sym, mt);
            }
            if let Some(nt) = nested_traits_out {
                for (sub_name, sub_mt) in &nt {
                    for (cname, (field_name, _kind)) in &sub_mt.contracts {
                        let access = super::DictAccess::NestedModuleField(
                            sym,
                            sub_name.clone(),
                            field_name.clone(),
                        );
                        match self.type_defs.get_mut(cname) {
                            Some(super::TypeDef::Contract { check_access, .. }) => {
                                *check_access = access;
                            }
                            Some(super::TypeDef::Record(rec)) => {
                                if let Some((ref mut check_access, _)) = rec.contract {
                                    *check_access = access;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !nt.is_empty() {
                    self.nested_module_traits.insert(sym, nt);
                }
            }
            return Ok(());
        }

        // Case 2: Compound pattern destructuring (`(a, b) = expr`, `(a, b): T = expr`,
        // `(a: Int | String, b) = expr`, `[h, ..t] = xs`, etc.).
        let non_exp = is_non_expansive(expr, &self.mutable_symbols)
            && !pattern_has_mut(&pat.item, &self.mutable_symbols);
        if non_exp {
            self.level += 1;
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
                    self.level -= 1;
                }
                return Err(err);
            }
        };
        if non_exp {
            self.level -= 1;
            for (sym, ty) in bound {
                let scheme = self.generalize_checked(&ty, &pat.span)?;
                self.env.insert(sym, scheme);
            }
        } else {
            for (sym, ty) in bound {
                self.clamp_levels(&ty, self.level);
                if let Some(existing) = self.env.get(&sym).cloned() {
                    if self.ty_needs_bidirectional(&existing.ty) || self.ty_needs_bidirectional(&ty) {
                        self.check_subtype(&ty, &existing.ty, &pat.span)?;
                    } else {
                        self.unify(&existing.ty, &ty, &pat.span)?;
                    }
                    if let Some(checks) = self.mut_sym_contracts.get(&sym).cloned() {
                        if !checks.is_empty() {
                            self.add_effect_tag(eff, EffectTag::condition(), &pat.span)?;
                            self.push_param_contract_checks(sym, &checks);
                        }
                    }
                } else {
                    self.env.insert(sym, Scheme::mono(ty));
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
            self.env.insert(sym, Scheme::mono(ty));
        }

        let body_eff = self.fresh_effect_row();
        if let Err(err) = self.attach_pattern_typed_contracts(&sl.arg, &body_eff) {
            self.pop_ann_scope();
            return Err(err);
        }
        let prev_root = core::mem::replace(&mut self.in_root_block, false);
        let ret_ty = self.infer(&sl.body, &body_eff);
        self.in_root_block = prev_root;
        self.pop_ann_scope();
        let ret_ty = ret_ty?;

        Ok(Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            effect: body_eff,
        })
    }


    /// Instantiates a fresh polymorphic curried function type for a built-in
    /// VM primitive. Multi-argument primitives take operation/config parameters
    /// first and the data subject last, with any `Condition` effect attached to
    /// the final arrow so partial application remains pure.
    pub(super) fn infer_builtin(&mut self, builtin: Builtin) -> Ty {
        let pure_fn = |u: &mut Self, arg: Ty, ret: Ty| Ty::Function {
            arg: Box::new(arg),
            ret: Box::new(ret),
            effect: u.fresh_effect_row(),
        };
        let curried_fn = |u: &mut Self, args: Vec<Ty>, ret: Ty, final_eff: Option<EffectRow>| {
            let mut result = ret;
            let mut eff = final_eff;
            for arg in args.into_iter().rev() {
                let effect = eff.take().unwrap_or_else(|| u.fresh_effect_row());
                result = Ty::Function {
                    arg: Box::new(arg),
                    ret: Box::new(result),
                    effect,
                };
            }
            result
        };
        match builtin {
            Builtin::MapEmpty => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapFrom => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let arg = Ty::List(Box::new(Ty::Tuple(vec![k.clone(), v.clone()])));
                pure_fn(self, arg, Ty::Map(Box::new(k), Box::new(v)))
            }
            Builtin::MapGet => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let opt = self.option_ty(v.clone());
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty], opt, None)
            }
            Builtin::MapGetIn => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let r = self.fresh_ty_var(VarKind::Any);
                let opt = self.option_ty(r);
                let path_ty = Ty::List(Box::new(k.clone()));
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                curried_fn(self, vec![path_ty, map_ty], opt, None)
            }
            Builtin::MapAssoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v.clone()));
                curried_fn(self, vec![k, v, map_ty.clone()], map_ty, None)
            }
            Builtin::MapAssocIn => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v_in = self.fresh_ty_var(VarKind::Any);
                let v_val = self.fresh_ty_var(VarKind::Any);
                let v_out = self.fresh_ty_var(VarKind::Any);
                let path_ty = Ty::List(Box::new(k.clone()));
                let in_map = Ty::Map(Box::new(k.clone()), Box::new(v_in));
                let out_map = Ty::Map(Box::new(k), Box::new(v_out));
                curried_fn(self, vec![path_ty, v_val, in_map], out_map, None)
            }
            Builtin::MapDissoc => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty.clone()], map_ty, None)
            }
            Builtin::MapMerge => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k), Box::new(v));
                curried_fn(self, vec![map_ty.clone(), map_ty.clone()], map_ty, None)
            }
            Builtin::MapHas => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                let map_ty = Ty::Map(Box::new(k.clone()), Box::new(v));
                curried_fn(self, vec![k, map_ty], Ty::Bool, None)
            }
            Builtin::MapCount => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Map(Box::new(k), Box::new(v)), Ty::Int)
            }
            Builtin::MapKeys => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v)),
                    Ty::List(Box::new(k)),
                )
            }
            Builtin::MapVals => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k), Box::new(v.clone())),
                    Ty::List(Box::new(v)),
                )
            }
            Builtin::MapEntries => {
                let k = self.fresh_ty_var(VarKind::Any);
                let v = self.fresh_ty_var(VarKind::Any);
                pure_fn(
                    self,
                    Ty::Map(Box::new(k.clone()), Box::new(v.clone())),
                    Ty::List(Box::new(Ty::Tuple(vec![k, v]))),
                )
            }
            Builtin::SetEmpty => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Unit, Ty::Set(Box::new(a)))
            }
            Builtin::SetFrom => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::List(Box::new(a.clone())), Ty::Set(Box::new(a)))
            }
            Builtin::SetConj | Builtin::SetDisj => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                curried_fn(self, vec![a, set_ty.clone()], set_ty, None)
            }
            Builtin::SetHas => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a.clone()));
                curried_fn(self, vec![a, set_ty], Ty::Bool, None)
            }
            Builtin::SetCount => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a)), Ty::Int)
            }
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDiff => {
                let a = self.fresh_ty_var(VarKind::Any);
                let set_ty = Ty::Set(Box::new(a));
                curried_fn(self, vec![set_ty.clone(), set_ty.clone()], set_ty, None)
            }
            Builtin::SetToList => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Set(Box::new(a.clone())), Ty::List(Box::new(a)))
            }
            Builtin::StrLen
            | Builtin::StrByteLen
            | Builtin::StrGraphemeLen
            | Builtin::StrDisplayWidth => pure_fn(self, Ty::String, Ty::Int),
            Builtin::StrSplit => curried_fn(
                self,
                vec![Ty::String, Ty::String],
                Ty::List(Box::new(Ty::String)),
                None,
            ),
            Builtin::StrJoin => curried_fn(
                self,
                vec![Ty::String, Ty::List(Box::new(Ty::String))],
                Ty::String,
                None,
            ),
            Builtin::StrTrim
            | Builtin::StrTrimStart
            | Builtin::StrTrimEnd
            | Builtin::StrUpper
            | Builtin::StrLower
            | Builtin::StrFoldCase
            | Builtin::StrScrubAnsi => pure_fn(self, Ty::String, Ty::String),
            Builtin::StrContains | Builtin::StrStartsWith | Builtin::StrEndsWith => {
                curried_fn(self, vec![Ty::String, Ty::String], Ty::Bool, None)
            }
            Builtin::StrCompare => curried_fn(self, vec![Ty::String, Ty::String], Ty::Int, None),
            Builtin::StrIndexOf => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::String, Ty::String], opt, None)
            }
            Builtin::StrGraphemeAt => {
                let opt = self.option_ty(Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::String], opt, None)
            }
            Builtin::StrReplace => curried_fn(
                self,
                vec![Ty::String, Ty::String, Ty::String],
                Ty::String,
                None,
            ),
            Builtin::StrChars
            | Builtin::StrScalars
            | Builtin::StrGraphemes
            | Builtin::StrWords => pure_fn(self, Ty::String, Ty::List(Box::new(Ty::String))),
            Builtin::StrBytes | Builtin::StrCodepoints => {
                pure_fn(self, Ty::String, Ty::List(Box::new(Ty::Int)))
            }
            Builtin::StrFromCodepoints => {
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, Ty::List(Box::new(Ty::Int)), res)
            }
            Builtin::StrSlice | Builtin::StrByteSlice | Builtin::StrGraphemeSlice => {
                curried_fn(self, vec![Ty::Int, Ty::Int, Ty::String], Ty::String, None)
            }
            Builtin::StrRepeat => curried_fn(self, vec![Ty::Int, Ty::String], Ty::String, None),
            Builtin::IntToHex => pure_fn(self, Ty::Int, Ty::String),
            Builtin::ParseIntRadix => {
                let res = self.result_ty(Ty::Int, Ty::String);
                curried_fn(self, vec![Ty::Int, Ty::String], res, None)
            }
            Builtin::StrConcat => {
                pure_fn(self, Ty::List(Box::new(Ty::String)), Ty::String)
            }
            Builtin::SmartMatch => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::Tuple(vec![a.clone(), a]), Ty::Bool)
            }
            Builtin::ToString => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, a, Ty::String)
            }
            Builtin::Abs => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                pure_fn(self, n.clone(), n)
            }
            Builtin::Min | Builtin::Max => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                curried_fn(self, vec![n.clone(), n.clone()], n, None)
            }
            Builtin::Clamp => {
                let n = self.fresh_ty_var(VarKind::Numeric);
                curried_fn(self, vec![n.clone(), n.clone(), n.clone()], n, None)
            }
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Float),
                    ret: Box::new(Ty::Int),
                    effect: eff,
                }
            }
            Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan => pure_fn(self, Ty::Float, Ty::Float),
            Builtin::IntToFloat => pure_fn(self, Ty::Int, Ty::Float),
            Builtin::ParseInt => {
                let res = self.result_ty(Ty::Int, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::ParseFloat => {
                let res = self.result_ty(Ty::Float, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitShl
            | Builtin::BitShr => curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, None),
            Builtin::BitNot => pure_fn(self, Ty::Int, Ty::Int),
            Builtin::RecordKeys => {
                let row = self.fresh_field_row();
                pure_fn(self, Ty::Record(row), Ty::List(Box::new(Ty::String)))
            }
            Builtin::RecordHas => {
                let row = self.fresh_field_row();
                curried_fn(self, vec![Ty::String, Ty::Record(row)], Ty::Bool, None)
            }
            Builtin::RecordToMap => {
                let v = self.fresh_ty_var(VarKind::Any);
                let row_var = self.fresh_homogeneous_field_row_var(v.clone());
                pure_fn(
                    self,
                    Ty::Record(FieldRow::Var(row_var)),
                    Ty::Map(Box::new(Ty::String), Box::new(v)),
                )
            }
            Builtin::RatNew => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Rat, Some(eff))
            }
            Builtin::RatFromInt => pure_fn(self, Ty::Int, Ty::Rat),
            Builtin::RatNum | Builtin::RatDen => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Rat),
                    ret: Box::new(Ty::Int),
                    effect: eff,
                }
            }
            Builtin::RatToFloat => pure_fn(self, Ty::Rat, Ty::Float),
            Builtin::BytesEmpty => pure_fn(self, Ty::Unit, Ty::Bytes),
            Builtin::BytesFromList => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::List(Box::new(Ty::Int))),
                    ret: Box::new(Ty::Bytes),
                    effect: eff,
                }
            }
            Builtin::BytesToList => pure_fn(self, Ty::Bytes, Ty::List(Box::new(Ty::Int))),
            Builtin::BytesFromStr => pure_fn(self, Ty::String, Ty::Bytes),
            Builtin::BytesToStr => {
                let res = self.result_ty(Ty::String, Ty::String);
                pure_fn(self, Ty::Bytes, res)
            }
            Builtin::BytesLen => pure_fn(self, Ty::Bytes, Ty::Int),
            Builtin::BytesGet => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesSet => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Int, Ty::Int, Ty::Bytes],
                    Ty::Bytes,
                    Some(eff),
                )
            }
            Builtin::BytesPush => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Bytes], Ty::Bytes, Some(eff))
            }
            Builtin::BytesSlice => {
                curried_fn(self, vec![Ty::Int, Ty::Int, Ty::Bytes], Ty::Bytes, None)
            }
            Builtin::BytesXor => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Bytes, Ty::Bytes], Ty::Bytes, Some(eff))
            }
            Builtin::BytesToHex => pure_fn(self, Ty::Bytes, Ty::String),
            Builtin::BytesFromHex => {
                let res = self.result_ty(Ty::Bytes, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::BytesReadU32Be | Builtin::BytesReadU64Be => {
                let opt = self.option_ty(Ty::Int);
                curried_fn(self, vec![Ty::Int, Ty::Bytes], opt, None)
            }
            Builtin::BytesWriteU32Be => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Int),
                    ret: Box::new(Ty::Bytes),
                    effect: eff,
                }
            }
            Builtin::BytesWriteU64Be => pure_fn(self, Ty::Int, Ty::Bytes),
            Builtin::Sha256Bytes => pure_fn(self, Ty::Bytes, Ty::Bytes),
            Builtin::Sha256Hex => pure_fn(self, Ty::Bytes, Ty::String),
            Builtin::F64Zeros => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                Ty::Function {
                    arg: Box::new(Ty::Int),
                    ret: Box::new(Ty::FloatArray),
                    effect: eff,
                }
            }
            Builtin::F64FromList => pure_fn(self, Ty::List(Box::new(Ty::Float)), Ty::FloatArray),
            Builtin::F64ToList => pure_fn(self, Ty::FloatArray, Ty::List(Box::new(Ty::Float))),
            Builtin::F64Len => pure_fn(self, Ty::FloatArray, Ty::Int),
            Builtin::F64Get => {
                let opt = self.option_ty(Ty::Float);
                curried_fn(self, vec![Ty::Int, Ty::FloatArray], opt, None)
            }
            Builtin::F64Set => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Int, Ty::Float, Ty::FloatArray],
                    Ty::FloatArray,
                    Some(eff),
                )
            }
            Builtin::F64Push => {
                curried_fn(self, vec![Ty::Float, Ty::FloatArray], Ty::FloatArray, None)
            }
            Builtin::F64Slice => curried_fn(
                self,
                vec![Ty::Int, Ty::Int, Ty::FloatArray],
                Ty::FloatArray,
                None,
            ),
            Builtin::F64Sum => pure_fn(self, Ty::FloatArray, Ty::Float),
            Builtin::F64Dot => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::FloatArray, Ty::FloatArray],
                    Ty::Float,
                    Some(eff),
                )
            }
            Builtin::F64Add => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::FloatArray, Ty::FloatArray],
                    Ty::FloatArray,
                    Some(eff),
                )
            }
            Builtin::F64Scale => {
                curried_fn(self, vec![Ty::Float, Ty::FloatArray], Ty::FloatArray, None)
            }
            Builtin::ListReverse => {
                let a = self.fresh_ty_var(VarKind::Any);
                let list = Ty::List(Box::new(a));
                pure_fn(self, list.clone(), list)
            }
            Builtin::ListLen => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, Ty::List(Box::new(a)), Ty::Int)
            }
            Builtin::JsonParse | Builtin::JsonParseExact => {
                let json_ty = if self.type_defs.contains_key("Json") {
                    Ty::Named("Json".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let res = self.result_ty(json_ty, Ty::String);
                pure_fn(self, Ty::String, res)
            }
            Builtin::JsonStringify | Builtin::JsonStringifyPretty => {
                let json_ty = if self.type_defs.contains_key("Json") {
                    Ty::Named("Json".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                pure_fn(self, json_ty, Ty::String)
            }
            Builtin::U64Add
            | Builtin::U64Sub
            | Builtin::U64Mul
            | Builtin::U64Shr
            | Builtin::U64Rotl
            | Builtin::U64Rotr => curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, None),
            Builtin::U64Div | Builtin::U64Rem => {
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Int, Some(eff))
            }
            Builtin::U64Lt | Builtin::U64Le => {
                curried_fn(self, vec![Ty::Int, Ty::Int], Ty::Bool, None)
            }
            Builtin::U64ToString => pure_fn(self, Ty::Int, Ty::String),
            Builtin::RegexMatch => {
                let mut m_fields = BTreeMap::new();
                m_fields.insert("text".to_string(), Ty::String);
                m_fields.insert("start".to_string(), Ty::Int);
                m_fields.insert("end".to_string(), Ty::Int);
                m_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                m_fields.insert("pos".to_string(), Ty::List(Box::new(Ty::String)));
                let match_rec = Ty::Record(FieldRow::from_fields(m_fields, None));
                let opt = self.option_ty(match_rec);
                curried_fn(self, vec![Ty::Regex, Ty::String], opt, None)
            }
            Builtin::RegexFindAll => {
                let mut m_fields = BTreeMap::new();
                m_fields.insert("text".to_string(), Ty::String);
                m_fields.insert("start".to_string(), Ty::Int);
                m_fields.insert("end".to_string(), Ty::Int);
                m_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                m_fields.insert("pos".to_string(), Ty::List(Box::new(Ty::String)));
                let match_rec = Ty::Record(FieldRow::from_fields(m_fields, None));
                curried_fn(
                    self,
                    vec![Ty::Regex, Ty::String],
                    Ty::List(Box::new(match_rec)),
                    None,
                )
            }
            Builtin::RegexReplace => curried_fn(
                self,
                vec![Ty::Regex, Ty::String, Ty::String],
                Ty::String,
                None,
            ),
            Builtin::GrammarParse => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let mut s_fields = BTreeMap::new();
                s_fields.insert("rule".to_string(), Ty::String);
                s_fields.insert("text".to_string(), Ty::String);
                s_fields.insert("start".to_string(), Ty::Int);
                s_fields.insert("end".to_string(), Ty::Int);
                s_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                s_fields.insert(
                    "subrules".to_string(),
                    Ty::Map(
                        Box::new(Ty::String),
                        Box::new(Ty::List(Box::new(Ty::String))),
                    ),
                );
                let summary_rec = Ty::Record(FieldRow::from_fields(s_fields, None));
                let opt = self.option_ty(summary_rec);
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    opt,
                    Some(eff),
                )
            }
            Builtin::GrammarParseTree => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let node_ty = if self.type_defs.contains_key("Parse-Node") {
                    Ty::Named("Parse-Node".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let opt = self.option_ty(node_ty);
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    opt,
                    Some(eff),
                )
            }
            Builtin::GrammarParseResult => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let node_ty = if self.type_defs.contains_key("Parse-Node") {
                    Ty::Named("Parse-Node".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let mut err_fields = BTreeMap::new();
                err_fields.insert("kind".to_string(), Ty::String);
                err_fields.insert("offset".to_string(), Ty::Int);
                err_fields.insert("line".to_string(), Ty::Int);
                err_fields.insert("col".to_string(), Ty::Int);
                err_fields.insert("rule".to_string(), Ty::String);
                err_fields.insert("expected".to_string(), Ty::List(Box::new(Ty::String)));
                err_fields.insert("found".to_string(), Ty::String);
                err_fields.insert("committed".to_string(), Ty::Bool);
                err_fields.insert("message".to_string(), Ty::String);
                let res = self.result_ty(node_ty, Ty::Record(FieldRow::from_fields(err_fields, None)));
                curried_fn(
                    self,
                    vec![Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::GrammarParseSpans => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let span_ty = if self.type_defs.contains_key("Span-Node") {
                    Ty::Named("Span-Node".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let mut err_fields = BTreeMap::new();
                err_fields.insert("kind".to_string(), Ty::String);
                err_fields.insert("offset".to_string(), Ty::Int);
                err_fields.insert("line".to_string(), Ty::Int);
                err_fields.insert("col".to_string(), Ty::Int);
                err_fields.insert("rule".to_string(), Ty::String);
                err_fields.insert("expected".to_string(), Ty::List(Box::new(Ty::String)));
                err_fields.insert("found".to_string(), Ty::String);
                err_fields.insert("committed".to_string(), Ty::Bool);
                err_fields.insert("message".to_string(), Ty::String);
                let res = self.result_ty(span_ty, Ty::Record(FieldRow::from_fields(err_fields, None)));
                curried_fn(
                    self,
                    vec![Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::GrammarParseOpts => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let mut opt_fields = BTreeMap::new();
                opt_fields.insert("max-depth".to_string(), Ty::Int);
                opt_fields.insert("max-steps".to_string(), Ty::Int);
                opt_fields.insert("max-bytes".to_string(), Ty::Int);
                let opts_rec = Ty::Record(FieldRow::from_fields(opt_fields, None));
                let node_ty = if self.type_defs.contains_key("Parse-Node") {
                    Ty::Named("Parse-Node".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let mut err_fields = BTreeMap::new();
                err_fields.insert("kind".to_string(), Ty::String);
                err_fields.insert("offset".to_string(), Ty::Int);
                err_fields.insert("line".to_string(), Ty::Int);
                err_fields.insert("col".to_string(), Ty::Int);
                err_fields.insert("rule".to_string(), Ty::String);
                err_fields.insert("expected".to_string(), Ty::List(Box::new(Ty::String)));
                err_fields.insert("found".to_string(), Ty::String);
                err_fields.insert("committed".to_string(), Ty::Bool);
                err_fields.insert("message".to_string(), Ty::String);
                let res = self.result_ty(node_ty, Ty::Record(FieldRow::from_fields(err_fields, None)));
                curried_fn(
                    self,
                    vec![opts_rec, Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::GrammarParseSpansOpts => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let mut opt_fields = BTreeMap::new();
                opt_fields.insert("max-depth".to_string(), Ty::Int);
                opt_fields.insert("max-steps".to_string(), Ty::Int);
                opt_fields.insert("max-bytes".to_string(), Ty::Int);
                let opts_rec = Ty::Record(FieldRow::from_fields(opt_fields, None));
                let span_ty = if self.type_defs.contains_key("Span-Node") {
                    Ty::Named("Span-Node".to_string(), Vec::new())
                } else {
                    self.fresh_ty_var(VarKind::Any)
                };
                let mut err_fields = BTreeMap::new();
                err_fields.insert("kind".to_string(), Ty::String);
                err_fields.insert("offset".to_string(), Ty::Int);
                err_fields.insert("line".to_string(), Ty::Int);
                err_fields.insert("col".to_string(), Ty::Int);
                err_fields.insert("rule".to_string(), Ty::String);
                err_fields.insert("expected".to_string(), Ty::List(Box::new(Ty::String)));
                err_fields.insert("found".to_string(), Ty::String);
                err_fields.insert("committed".to_string(), Ty::Bool);
                err_fields.insert("message".to_string(), Ty::String);
                let res = self.result_ty(span_ty, Ty::Record(FieldRow::from_fields(err_fields, None)));
                curried_fn(
                    self,
                    vec![opts_rec, Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    res,
                    None,
                )
            }
            Builtin::RecordMerge => {
                // Unreachable when reached via `infer` (blocked at `Base::Builtin(RecordMerge)`);
                // handled directly in `infer_call` with Leijen Scoped Labels row merging.
                let r1 = self.fresh_field_row();
                let r2 = self.fresh_field_row();
                let ro = self.fresh_field_row();
                curried_fn(self, vec![Ty::Record(r1), Ty::Record(r2)], Ty::Record(ro), None)
            }
            Builtin::GrammarTrace => {
                let g_row = self.fresh_homogeneous_field_row_var(Ty::Regex);
                let mut s_fields = BTreeMap::new();
                s_fields.insert("rule".to_string(), Ty::String);
                s_fields.insert("text".to_string(), Ty::String);
                s_fields.insert("start".to_string(), Ty::Int);
                s_fields.insert("end".to_string(), Ty::Int);
                s_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                s_fields.insert(
                    "subrules".to_string(),
                    Ty::Map(
                        Box::new(Ty::String),
                        Box::new(Ty::List(Box::new(Ty::String))),
                    ),
                );
                let summary_rec = Ty::Record(FieldRow::from_fields(s_fields, None));
                let opt = self.option_ty(summary_rec);
                let mut ev_fields = BTreeMap::new();
                ev_fields.insert("kind".to_string(), Ty::String);
                ev_fields.insert("rule".to_string(), Ty::String);
                ev_fields.insert("depth".to_string(), Ty::Int);
                ev_fields.insert("offset".to_string(), Ty::Int);
                ev_fields.insert("end".to_string(), Ty::Int);
                ev_fields.insert("detail".to_string(), Ty::String);
                ev_fields.insert(
                    "captures".to_string(),
                    Ty::Map(Box::new(Ty::String), Box::new(Ty::String)),
                );
                let ev_rec = Ty::Record(FieldRow::from_fields(ev_fields, None));
                let eff = EffectRow::Extend {
                    tag: EffectTag::condition(),
                    tail: Box::new(self.fresh_effect_row()),
                };
                curried_fn(
                    self,
                    vec![Ty::Record(FieldRow::Var(g_row)), Ty::String, Ty::String],
                    Ty::Tuple(vec![opt, Ty::List(Box::new(ev_rec))]),
                    Some(eff),
                )
            }
            Builtin::IsUnit
            | Builtin::IsInt
            | Builtin::IsFloat
            | Builtin::IsRat
            | Builtin::IsBool
            | Builtin::IsString
            | Builtin::IsKeyword
            | Builtin::IsList
            | Builtin::IsRecord
            | Builtin::IsMap
            | Builtin::IsSet
            | Builtin::IsBytes
            | Builtin::IsFloatArray
            | Builtin::IsRegex => {
                let a = self.fresh_ty_var(VarKind::Any);
                pure_fn(self, a, Ty::Bool)
            }
            Builtin::KeywordName => pure_fn(self, Ty::Keyword, Ty::String),
            Builtin::KeywordNs => {
                let opt_str = self.option_ty(Ty::String);
                pure_fn(self, Ty::Keyword, opt_str)
            }
            Builtin::InvokeRestart => {
                let arg = self.fresh_ty_var(VarKind::Any);
                let ret = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![Ty::Keyword, arg], ret, None)
            }
            Builtin::TryRestart => {
                let arg = self.fresh_ty_var(VarKind::Any);
                let ret = self.fresh_ty_var(VarKind::Any);
                curried_fn(self, vec![Ty::Keyword, arg, ret.clone()], ret, None)
            }
        }
    }

    /// Nominal `Option a` when declared in scope (standard prelude), falling back
    /// to a structural variant only for bare prelude-less compiler unit tests.
    pub(super) fn option_ty(&mut self, inner: Ty) -> Ty {
        if self.type_defs.contains_key("Option") {
            Ty::Named("Option".to_string(), vec![inner])
        } else {
            let mut fields = BTreeMap::new();
            fields.insert("Some".to_string(), inner);
            fields.insert("None".to_string(), Ty::Unit);
            let tail = Some(self.fresh_field_row_var());
            Ty::Variant(FieldRow::from_fields(fields, tail))
        }
    }

    /// Nominal `Result a e` when declared in scope (standard prelude), falling back
    /// to a structural variant only for bare prelude-less compiler unit tests.
    fn result_ty(&mut self, ok: Ty, err: Ty) -> Ty {
        if self.type_defs.contains_key("Result") {
            Ty::Named("Result".to_string(), vec![ok, err])
        } else {
            let mut fields = BTreeMap::new();
            fields.insert("Ok".to_string(), ok);
            fields.insert("Err".to_string(), err);
            let tail = Some(self.fresh_field_row_var());
            Ty::Variant(FieldRow::from_fields(fields, tail))
        }
    }

    pub(super) fn infer_module(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let (ty, _, _, _, _) = self.infer_module_detailed(sm, eff)?;
        Ok(ty)
    }

    #[inline(never)]
    #[allow(clippy::type_complexity)]
    pub(super) fn infer_module_detailed(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<
        (
            Ty,
            HashMap<String, Scheme>,
            HashMap<String, HashMap<String, Scheme>>,
            super::ModuleTraitExports,
            HashMap<String, super::ModuleTraitExports>,
        ),
        Syntax,
    > {
        let prev_traits = self.trait_defs.clone();
        let prev_impls_len = self.impl_defs.len();
        let prev_type_defs = self.type_defs.clone();
        let prev_ctor_to_adt = self.ctor_to_adt.clone();
        self.wanted_stack.push(Vec::new());
        let prev_root = core::mem::replace(&mut self.in_root_block, true);
        let body_res = self.infer(&sm.body, eff);
        self.in_root_block = prev_root;
        let mod_wanted = self.wanted_stack.pop().unwrap_or_default();
        if let Err(err) = body_res {
            self.trait_defs = prev_traits;
            self.impl_defs.truncate(prev_impls_len);
            self.type_defs = prev_type_defs;
            self.ctor_to_adt = prev_ctor_to_adt;
            return Err(err);
        }
        if let Err(err) = self.resolve_wanted_for_scope(mod_wanted, None, &[], &[], None, false) {
            self.trait_defs = prev_traits;
            self.impl_defs.truncate(prev_impls_len);
            self.type_defs = prev_type_defs;
            self.ctor_to_adt = prev_ctor_to_adt;
            return Err(err);
        }

        let mut mod_traits = super::ModuleTraitExports::default();
        for (tname, tdef) in &self.trait_defs {
            if !prev_traits.contains_key(tname) {
                mod_traits.traits.insert(tname.clone(), tdef.clone());
            }
        }
        mod_traits.impls = self.impl_defs.split_off(prev_impls_len);
        self.trait_defs = prev_traits;

        // Seal any `opaque type` declared inside this module and export boundary
        // contract checker field names so external callers can enforce them.
        for (tname, tdef) in self.type_defs.iter_mut() {
            if prev_type_defs.contains_key(tname) {
                continue;
            }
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
        }

        let mut record_fields = BTreeMap::new();
        let mut export_schemes = HashMap::new();
        let mut nested_schemes = HashMap::new();
        let mut nested_traits = HashMap::new();

        for (name, unique) in &sm.exports {
            let scheme = self
                .env
                .get(unique)
                .cloned()
                .unwrap_or_else(|| Scheme::mono(self.fresh_ty_var(VarKind::Any)));
            let field_ty = self.instantiate(&scheme, &sm.body.span)?;
            record_fields.insert(name.clone(), field_ty);
            export_schemes.insert(name.clone(), scheme);
            if let Some((tname, mname)) = self.trait_method_syms.get(unique) {
                mod_traits
                    .method_to_trait
                    .insert(name.clone(), (tname.clone(), mname.clone()));
            }
            if let Some(sub) = self.module_schemes.get(unique) {
                nested_schemes.insert(name.clone(), sub.clone());
            }
            if let Some(sub_tr) = self.module_traits.get(unique) {
                nested_traits.insert(name.clone(), sub_tr.clone());
            }
        }

        if let Some(ref type_exports) = sm.type_exports {
            // Filter exported traits to those explicitly exported via `@pub`
            // (either by trait name or via an exported trait method).
            let exported_names: HashSet<&str> =
                sm.exports.iter().map(|(n, _)| n.as_str()).collect();
            let exported_method_traits: HashSet<String> = mod_traits
                .method_to_trait
                .values()
                .map(|(t, _)| t.clone())
                .collect();
            mod_traits.traits.retain(|tname, _| {
                exported_names.contains(tname.as_str()) || exported_method_traits.contains(tname)
            });

            // Collect `@pub`-exported nominal types, records, opaque types, and contracts.
            let mut keep_local_types: HashSet<String> = HashSet::new();
            for (exported_name, local_name) in type_exports.iter() {
                keep_local_types.insert(local_name.clone());
                if let Some(tdef) = self.type_defs.get(local_name).cloned() {
                    let ctors: Vec<(String, String)> = match &tdef {
                        super::TypeDef::Adt(adt) if !adt.sealed => adt
                            .constructors
                            .keys()
                            .map(|c| (c.clone(), local_name.clone()))
                            .collect(),
                        _ => Vec::new(),
                    };
                    if let Some(contract_info) = mod_traits.contracts.get(local_name).cloned() {
                        mod_traits
                            .contracts
                            .insert(exported_name.clone(), contract_info);
                    }
                    mod_traits
                        .types
                        .insert(exported_name.clone(), (tdef, ctors));
                }
            }

            // Hide private types declared inside this file/`@pub` module from outer scopes.
            let private_types: Vec<String> = self
                .type_defs
                .keys()
                .filter(|k| !prev_type_defs.contains_key(*k) && !keep_local_types.contains(*k))
                .cloned()
                .collect();
            for priv_name in private_types {
                self.type_defs.remove(&priv_name);
                self.ctor_to_adt.retain(|_, adt| adt != &priv_name);
                mod_traits.contracts.remove(&priv_name);
            }
        } else {
            // Inline `mod do ... end` without `@pub`: export all newly declared types.
            for (tname, tdef) in &self.type_defs {
                if !prev_type_defs.contains_key(tname) {
                    let ctors: Vec<(String, String)> = match tdef {
                        super::TypeDef::Adt(adt) if !adt.sealed => adt
                            .constructors
                            .keys()
                            .map(|c| (c.clone(), tname.clone()))
                            .collect(),
                        _ => Vec::new(),
                    };
                    mod_traits.types.insert(tname.clone(), (tdef.clone(), ctors));
                }
            }
        }

        Ok((
            Ty::Record(FieldRow::from_fields(record_fields, None)),
            export_schemes,
            nested_schemes,
            mod_traits,
            nested_traits,
        ))
    }

    fn is_std_map_module_expr(&self, expr: &Spanned<SST>) -> bool {
        match &expr.item {
            SST::Base(Base::Field(outer, seg)) if seg == "map" => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.std_root_sym == Some(*sym)
                } else {
                    false
                }
            }
            SST::Base(Base::Symbol(sym)) => self.std_map_mod_syms.contains(sym),
            _ => false,
        }
    }

    fn classify_std_map_path_callee(&self, expr: &Spanned<SST>) -> Option<u8> {
        match &expr.item {
            SST::Base(Base::Builtin(Builtin::MapGetIn)) => Some(1),
            SST::Base(Base::Builtin(Builtin::MapAssocIn)) => Some(2),
            SST::Base(Base::Symbol(sym)) => self.std_map_path_fns.get(sym).copied(),
            SST::Base(Base::Field(outer, field)) if self.is_std_map_module_expr(outer) => {
                match field.as_str() {
                    "map-get-in" => Some(1),
                    "map-assoc-in" => Some(2),
                    "map-update-in" => Some(3),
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

    #[inline(never)]
    fn try_infer_std_map_path_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        // 1. `map-get-in path coll`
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
            let hom_row = FieldRow::Var(self.fresh_homogeneous_field_row_var(val_ty.clone()));
            self.unify(&arg_ty, &Ty::Record(hom_row), &arg.span)?;
            return Ok(Ty::Map(Box::new(Ty::String), Box::new(val_ty)));
        }

        // Static Leijen Scoped Labels multi-mixin record merge (`{ ..a, ..b }` / `record-merge a b`):
        if let SST::Base(Base::Call(inner_fun, lhs)) = &fun.item {
            if let SST::Base(Base::Builtin(Builtin::RecordMerge)) = &inner_fun.item {
                let lhs_ty = self.infer(lhs, eff)?;
                let lhs_open = self.fresh_field_row();
                self.unify(&lhs_ty, &Ty::Record(lhs_open.clone()), &lhs.span)?;

                let rhs_ty = self.infer(arg, eff)?;
                let rhs_open = self.fresh_field_row();
                self.unify(&rhs_ty, &Ty::Record(rhs_open.clone()), &arg.span)?;

                let (mut merged, lhs_tail) = self.flatten_field_row(&lhs_open);
                let (rhs_fields, rhs_tail) = self.flatten_field_row(&rhs_open);
                if rhs_tail.is_some() {
                    return Err(Syntax::error(
                        "Cannot spread an open polymorphic record as a mixin in `{ ..base, ..mixin }` (bind or annotate the mixin record concretely)",
                        &arg.span,
                    ));
                }
                for (k, v_ty) in rhs_fields {
                    merged.insert(k, v_ty);
                }
                return Ok(Ty::Record(FieldRow::from_fields(merged, lhs_tail)));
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
                        let checks = self.contract_chain_for_type_expr(&payload_te.item, true);
                        if !checks.is_empty() {
                            self.add_effect_tag(eff, EffectTag::condition(), &arg.span)?;
                            self.trait_plan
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
            return Err(Syntax::error(
                &format!(
                    "Unknown constructor `{}`: declare it with `type Name = | {} ...`",
                    tag, tag
                ),
                &fun.span,
            ));
        }

        let fun_ty = self.infer(fun, eff)?;
        self.infer_call_applied(fun_ty, arg, eff, span)
    }

    pub(super) fn infer_call_applied(
        &mut self,
        fun_ty: Ty,
        arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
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
        self.infer_call_applied_with_arg(fun_ty, arg_ty, &arg.span, eff, span)
    }

    fn infer_call_applied_with_arg(
        &mut self,
        fun_ty: Ty,
        arg_ty: Ty,
        arg_span: &Span,
        eff: &EffectRow,
        span: &Span,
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
                let mark = self.begin_trail();
                if self.check_subtype(&arg_ty, &fn_arg, arg_span).is_ok() {
                    self.commit_trail(mark);
                } else {
                    self.rollback_trail(mark);
                    // Sound subsumption fallback: `arg_ty <: widen_set_types_deep(arg_ty)`
                    // lets singleton-typed values pass cleanly to polymorphic HM callees
                    // like `assert-eq t-str True` without losing precision on exact calls.
                    let widened = self.widen_set_types_deep(&arg_ty);
                    if widened != arg_ty {
                        self.check_subtype(&widened, &fn_arg, arg_span)?;
                    } else {
                        self.check_subtype(&arg_ty, &fn_arg, arg_span)?;
                    }
                }
            } else {
                self.unify(&arg_ty, &fn_arg, arg_span)?;
            }
            self.check_effect_subtype(&fn_eff, eff, span)?;
            return Ok(*fn_ret);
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
            BinOp::Add => {
                let addable = self.fresh_ty_var(VarKind::Addable);
                self.unify(&lt, &addable, &left.span)?;
                self.unify(&rt, &addable, &right.span)?;
                Ok(addable)
            }
            BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow => {
                let numeric = self.fresh_ty_var(VarKind::Numeric);
                self.unify(&lt, &numeric, &left.span)?;
                self.unify(&rt, &numeric, &right.span)?;
                Ok(numeric)
            }
            BinOp::Less | BinOp::LessEqual | BinOp::Greater | BinOp::GreaterEqual => {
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
                let pruned_rt = self.prune_ty(&rt);
                match pruned_rt {
                    Ty::Regex => {
                        let w_lt = self.widen_singleton_or_refinement(&lt);
                        self.unify(&w_lt, &Ty::String, &left.span)?;
                    }
                    Ty::Function { arg, ret, effect } => {
                        if self.ty_needs_bidirectional(&lt) || self.ty_needs_bidirectional(&arg) {
                            let mark = self.begin_trail();
                            if self.check_subtype(&lt, &arg, &left.span).is_ok() {
                                self.commit_trail(mark);
                            } else {
                                self.rollback_trail(mark);
                                let widened = self.widen_set_types_deep(&lt);
                                self.check_subtype(&widened, &arg, &left.span)?;
                            }
                        } else {
                            self.unify(&lt, &arg, &left.span)?;
                        }
                        self.unify(&ret, &Ty::Bool, &right.span)?;
                        self.check_effect_subtype(&effect, eff, &right.span)?;
                    }
                    Ty::Set(elem) => {
                        let w_lt = self.widen_singleton_or_refinement(&lt);
                        self.unify(&w_lt, &elem, &left.span)?;
                    }
                    Ty::Map(k, _) => {
                        let w_lt = self.widen_singleton_or_refinement(&lt);
                        self.unify(&w_lt, &k, &left.span)?;
                    }
                    _ => {
                        if !self.try_resolve_smartmatch_accepts(&lt, &rt, eff, &left.span, span)? {
                            let w_lt = self.widen_singleton_or_refinement(&lt);
                            let w_rt = self.widen_singleton_or_refinement(&rt);
                            self.unify(&w_lt, &w_rt, span)?;
                        }
                    }
                }
                Ok(Ty::Bool)
            }
        }
    }

    pub(super) fn infer_match_with_expected(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let scrut_ty = self.infer(scrutinee, eff)?;
        let scrut_unsealed = match self.prune_ty(&scrut_ty) {
            Ty::Named(ref n, ref a) => self
                .unseal_opaque_alias_ty(n, a)
                .unwrap_or_else(|| scrut_ty.clone()),
            _ => scrut_ty.clone(),
        };

        // Castagna set-theoretic match narrowing when inside an active
        // function-intersection arm or matching directly on a singleton,
        // negated, intersection, or `Never` scrutinee.
        let pruned_scrut = self.prune_ty(&scrut_unsealed);
        let union_has_set_atoms = matches!(
            &pruned_scrut,
            Ty::Union(ms) if ms.iter().any(|m| matches!(
                self.prune_ty(m),
                Ty::Singleton(_) | Ty::Neg(_) | Ty::Intersection(_) | Ty::Never
            ))
        );
        if self.intersection_arm_ctx.is_some()
            || union_has_set_atoms
            || matches!(
                pruned_scrut,
                Ty::Singleton(_) | Ty::Neg(_) | Ty::Intersection(_) | Ty::Never
            )
        {
            return self.infer_set_match_hybrid(pruned_scrut, arms, expected, eff, span);
        }

        // Flow-sensitively narrow explicit `Ty::Union` scrutinees across
        // guarded `is-*` match arms and verify Castagna union exhaustiveness.
        if let Ty::Union(members) = pruned_scrut {
            return self.infer_union_match_hybrid(members, arms, expected, eff, span);
        }

        let result_ty = match expected {
            Some(exp) => exp.clone(),
            None => self.fresh_ty_var(VarKind::Any),
        };

        for arm in arms {
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &scrut_ty, &mut bound, true)?;
            for (sym, ty) in bound {
                self.env.insert(sym, Scheme::mono(ty));
            }
            let mut narrowed = Vec::new();
            if let Some(guard) = &arm.guard {
                let g_ty = self.infer(guard, eff)?;
                self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                narrowed = self.apply_guard_narrowing_for_arm(guard)?;
            }
            let arm_res = if let Some(exp) = expected {
                self.check_expr(&arm.body, exp, eff)
            } else {
                let body_ty = self.infer(&arm.body, eff)?;
                self.unify(&result_ty, &body_ty, &arm.body.span)
            };
            for (sym, old) in narrowed.into_iter().rev() {
                self.env.insert(sym, old);
            }
            arm_res?;
        }

        let resolved_scrut = self.resolve_ty(&scrut_ty);
        exhaust::check_match(arms, &resolved_scrut, span, &mut |name, args| {
            self.resolve_adt_ctors_for_exhaust(name, args)
        })?;

        Ok(result_ty)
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
        let body_ty = match expected {
            Some(exp) => {
                self.check_expr(&sr.body, exp, eff)?;
                exp.clone()
            }
            None => self.infer(&sr.body, eff)?,
        };
        for arm in &sr.arms {
            let arg_ty = self.fresh_ty_var(VarKind::Any);
            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &arg_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
            }
            let arm_res = match expected {
                Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                None => self.infer(&arm.body, eff),
            };
            for (sym, prev) in saved {
                match prev {
                    Some(old) => {
                        self.env.insert(sym, old);
                    }
                    None => {
                        self.env.remove(&sym);
                    }
                }
            }
            let arm_ty = arm_res?;
            if expected.is_none() {
                self.unify(&body_ty, &arm_ty, &arm.body.span)?;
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
    fn infer_signal_tags(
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

    pub(super) fn infer_handle_with_expected(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        expected: Option<&Ty>,
        outer_eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let body_eff = self.fresh_effect_row();
        let handle_ret = match expected {
            Some(exp) => {
                self.check_expr(&sh.body, exp, &body_eff)?;
                exp.clone()
            }
            None => self.infer(&sh.body, &body_eff)?,
        };

        let mut discharged: BTreeSet<EffectTag> = BTreeSet::new();

        for arm in &sh.arms {
            let mut arm_skolems: HashSet<u64> = HashSet::new();
            let mut entered_skolem_level = false;
            let (resume_arg_ty, decline_eff, bound) = match &arm.matcher {
                HandleArmMatch::Effect(eff_expr) => {
                    let raw_handle_ty = self.infer(eff_expr, outer_eff)?;
                    // Soundness: look up polymorphic effect schemes by generative
                    // `EffectTag` (never by syntactic `Base::Symbol`), so record
                    // projections `m.p`, non-generalized bindings `p = id Par-Map`,
                    // and `mut p = Par-Map` are ALWAYS instantiated with rigid
                    // scoped Skolems at `self.level + 1`.
                    let eff_handle_ty = match self.prune_ty(&raw_handle_ty) {
                        Ty::EffectHandle { ref tag, .. } => {
                            if let Some(sch) = self.poly_effect_schemes.get(tag).cloned() {
                                self.level += 1;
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
                                    self.level -= 1;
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
                                self.level -= 1;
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
                saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
            }

            let mut saved_cap_schemes: Option<(UniqueSymbol, Option<HashMap<String, Scheme>>)> = None;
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
                let poly_restart_eff_id = self.fresh_effect_row_var();
                cap_schemes.insert(
                    "restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_restart_arg_id, VarKind::Any)],
                        row_vars: vec![poly_restart_eff_id],
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        trait_bounds: Vec::new(),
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
                        arg: Box::new(resume_arg_ty),
                        ret: Box::new(handle_ret.clone()),
                        effect: self.fresh_effect_row(),
                    },
                );
                let try_restart_arg_ty = self.fresh_ty_var(VarKind::Any);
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
                let poly_try_eff1 = self.fresh_effect_row_var();
                let poly_try_eff2 = self.fresh_effect_row_var();
                cap_schemes.insert(
                    "try-restart".to_string(),
                    Scheme {
                        ty_vars: vec![(poly_try_arg_id, VarKind::Any)],
                        row_vars: vec![poly_try_eff1, poly_try_eff2],
                        homogeneous_rows: Vec::new(),
                        lacks_rows: Vec::new(),
                        trait_bounds: Vec::new(),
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
                let cap_record = Ty::Record(FieldRow::from_fields(cap_fields, None));
                saved.push((cap_sym, self.env.insert(cap_sym, Scheme::mono(cap_record))));
                saved_cap_schemes = Some((cap_sym, self.module_schemes.insert(cap_sym, cap_schemes)));
            }

            let arm_res = (|| -> Result<(), Syntax> {
                let mut narrowed = Vec::new();
                if let Some(guard) = &arm.guard {
                    let g_ty = self.infer(guard, outer_eff)?;
                    self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                    narrowed = self.apply_guard_narrowing_for_arm(guard)?;
                }
                let res = match expected {
                    Some(exp) => self.check_expr(&arm.body, exp, outer_eff),
                    None => {
                        let arm_ty = self.infer(&arm.body, outer_eff)?;
                        self.unify(&handle_ret, &arm_ty, &arm.body.span)
                    }
                };
                for (sym, old) in narrowed.into_iter().rev() {
                    self.env.insert(sym, old);
                }
                res
            })();

            if let Some((cap_sym, prev_schemes)) = saved_cap_schemes {
                match prev_schemes {
                    Some(old) => {
                        self.module_schemes.insert(cap_sym, old);
                    }
                    None => {
                        self.module_schemes.remove(&cap_sym);
                    }
                }
            }

            for (sym, prev) in saved.into_iter().rev() {
                match prev {
                    Some(old) => {
                        self.env.insert(sym, old);
                    }
                    None => {
                        self.env.remove(&sym);
                    }
                }
            }
            if entered_skolem_level {
                self.level -= 1;
            }
            arm_res?;
            if let Some(escaped) = self.find_escaped_skolem(&handle_ret, &arm_skolems) {
                return Err(Syntax::error(
                    &format!(
                        "Rigid polymorphic type variable `{}` cannot escape its `handle` arm into the handler return type",
                        escaped
                    ),
                    &arm.body.span,
                ));
            }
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
        if allow_open_label {
            if let Ty::Union(members) = self.prune_ty(expected) {
                if !matches!(
                    &pat.item,
                    Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Typed(_, _)
                ) {
                    if let Some(matched) = self.filter_union_for_pattern(&members, &pat.item) {
                        if matched.is_empty() {
                            return Err(Syntax::error(
                                &format!(
                                    "Pattern does not match any member of union `{}`",
                                    self.resolve_ty(&Ty::Union(members))
                                ),
                                span,
                            ));
                        }
                        let narrowed = self.synthesize_pattern_target_ty(&matched, &pat.item);
                        if !matches!(self.prune_ty(&narrowed), Ty::Union(_)) {
                            return self.bind_pattern(pat, &narrowed, out, allow_open_label);
                        }
                    }
                }
            }
        }
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                out.push((*sym, expected.clone()));
                Ok(())
            }
            Pattern::Lit(lit) => {
                let exact_ty = match lit {
                    Lit::Unit => Some(Ty::Unit),
                    Lit::Integer(n) => Some(Ty::singleton_int(*n)),
                    Lit::Boolean(b) => Some(Ty::singleton_bool(*b)),
                    Lit::String(s) => Some(Ty::singleton_str(s.clone())),
                    Lit::Keyword(k) => Some(Ty::singleton_keyword(k.clone())),
                    _ => None,
                };
                if let Some(ex) = exact_ty {
                    if matches!(
                        self.prune_ty(expected),
                        Ty::Singleton(_) | Ty::Intersection(_) | Ty::Neg(_) | Ty::Never
                    ) {
                        let res_exp = self.resolve_ty(expected);
                        if !matches!(Ty::intersection(vec![res_exp.clone(), ex.clone()]), Ty::Never) {
                            return Ok(());
                        }
                        return Err(Syntax::error(
                            &format!("Pattern `{}` cannot match type `{}`", ex, res_exp),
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
                            self.decimal_lit_vars.push((span.key(), id));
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
            Pattern::Record { name, fields } => {
                if let Some(rec_name) = name {
                    let (expected_fields, _struct_ty, rec_ty, _checks) =
                        self.instantiate_record_def(rec_name, span)?;
                    if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&rec_ty)
                    {
                        self.check_subtype(expected, &rec_ty, span)?;
                    } else {
                        self.unify(expected, &rec_ty, span)?;
                    }
                    let mut pairs = Vec::with_capacity(fields.len());
                    for (fname, sub) in fields {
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
                        pairs.push((sub, fty.clone()));
                    }
                    for (sub, ty) in pairs {
                        self.bind_pattern(sub, &ty, out, allow_open_label)?;
                    }
                    return Ok(());
                }
                let mut field_tys = BTreeMap::new();
                let mut pairs = Vec::with_capacity(fields.len());
                for (name, sub) in fields {
                    let fty = self.fresh_ty_var(VarKind::Any);
                    field_tys.insert(name.clone(), fty.clone());
                    pairs.push((sub, fty));
                }
                let tail_var = self.fresh_field_row_var();
                let rec_ty = Ty::Record(FieldRow::from_fields(field_tys, Some(tail_var)));
                self.unify(expected, &rec_ty, span)?;
                for (sub, ty) in pairs {
                    self.bind_pattern(sub, &ty, out, allow_open_label)?;
                }
                Ok(())
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                if self.ty_needs_bidirectional(expected) || self.ty_needs_bidirectional(&ann_ty) {
                    self.check_subtype(expected, &ann_ty, &ty_expr.span)?;
                } else {
                    self.unify(expected, &ann_ty, &ty_expr.span)?;
                }
                self.bind_pattern(inner, &ann_ty, out, allow_open_label)
            }
            Pattern::As(alias, inner) => {
                out.push((alias.item, expected.clone()));
                self.bind_pattern(inner, expected, out, allow_open_label)
            }
        }
    }

    /// Extracts an expected type from a compound destructuring pattern if it
    /// carries an explicit Hybrid B union or closed-effect annotation.
    fn pattern_union_hint(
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

    fn push_param_contract_checks(
        &mut self,
        sym: UniqueSymbol,
        checks: &[(String, super::DictAccess)],
    ) {
        let entry = self.trait_plan.contract_param_checks.entry(sym).or_default();
        for c in checks {
            if !entry.iter().any(|(n, _)| n == &c.0) {
                entry.push(c.clone());
            }
        }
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
                        self.add_effect_tag(eff, EffectTag::condition(), &ty_expr.span)?;
                        self.push_param_contract_checks(sym, &checks);
                        if self.mutable_symbols.contains(&sym) {
                            let entry = self.mut_sym_contracts.entry(sym).or_default();
                            for c in &checks {
                                if !entry.iter().any(|(n, _)| n == &c.0) {
                                    entry.push(c.clone());
                                }
                            }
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
            Pattern::Symbol(_) | Pattern::Wildcard | Pattern::Lit(_) => Ok(()),
        }
    }

    /// Attaches boundary contract checks from an explicit function type
    /// annotation (`f: (Port -> Zip -> String) = p -> z -> ...`,
    /// `make-port: (Int -> Port) = n -> n`) onto the lambda's parameter symbols
    /// and return expression.
    fn attach_fn_type_contracts(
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
            self.add_effect_tag(&fn_eff, EffectTag::condition(), &ret.span)?;
            self.trait_plan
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
                self.add_effect_tag(eff, EffectTag::condition(), span)?;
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

fn single_pattern_sym(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) => single_pattern_sym(&inner.item),
        _ => None,
    }
}

fn unwrap_as_typed(mut pat: &Pattern<UniqueSymbol>) -> &Pattern<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Typed(inner, _) | Pattern::As(_, inner) => pat = &inner.item,
            _ => return pat,
        }
    }
}

fn is_unconditional_wildcard(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => true,
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => is_unconditional_wildcard(&inner.item),
        _ => false,
    }
}
