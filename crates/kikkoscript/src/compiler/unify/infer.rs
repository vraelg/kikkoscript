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

struct ForwardBlockState {
    active: bool,
    forward_syms: HashSet<UniqueSymbol>,
    pending_gen: Vec<(UniqueSymbol, Ty)>,
    pending_syms: HashSet<UniqueSymbol>,
    clamped_syms: Vec<UniqueSymbol>,
    remaining_defs: usize,
    constraint_start_id: usize,
}

struct SingleSymAssignPrep<'a> {
    is_mut: bool,
    non_exp: bool,
    assign_contract_checks: Vec<(String, super::DictAccess)>,
    ann_spec: Option<(Ty, &'a Spanned<TypeExpr>)>,
    ann_record_snapshots: Vec<(TyVarId, BTreeSet<String>, bool, bool)>,
    prev_givens_len: usize,
    explicit_bounds_with_syms: Vec<(crate::common::TraitBound, UniqueSymbol)>,
    placeholder: Option<Ty>,
    bidirectional_target: Option<(Ty, &'a Spanned<TypeExpr>)>,
}

impl Unifier {
    // -------------------------------------------------------------------------
    // Expression & Pattern Type Inference
    // -------------------------------------------------------------------------

    #[inline(never)]
    pub(super) fn infer(&mut self, sst: &Spanned<SST>, eff: &EffectRow) -> Result<Ty, Syntax> {
        let span = &sst.span;
        if self.limits.infer_depth >= super::MAX_INFER_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Maximum expression nesting depth ({}) exceeded during type inference",
                    super::MAX_INFER_DEPTH
                ),
                span,
            ));
        }
        self.limits.infer_depth += 1;
        let res = self.infer_dispatch(sst, eff);
        self.limits.infer_depth -= 1;
        if let (Ok(ref ty), Some(ref mut st)) = (&res, &mut self.trackers.side_table) {
            st.expr_types.insert(span.key(), ty.clone());
        }
        res
    }

    #[inline(never)]
    fn infer_dispatch(&mut self, sst: &Spanned<SST>, eff: &EffectRow) -> Result<Ty, Syntax> {
        let span = &sst.span;
        let is_direct_root_stmt = self.is_session_root_decl_scope()
            && self.scopes.session_direct_root_node_ptr
                == Some(sst as *const Spanned<SST> as usize);
        match &sst.item {
            SST::Base(base) => match base {
                Base::Wildcard => Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    span,
                )),
                Base::Lit(lit) => Ok(self.infer_lit(lit, span)),
                Base::Symbol(sym) => self.infer_symbol(*sym, span),
                Base::Label(_, name) => self.infer_label(name, span),
                Base::Tuple(elems) => self.infer_tuple(elems, eff),
                Base::List(items) => self.infer_list(items, eff),
                Base::Record(fields) => {
                    let is_session_export = self.scopes.session_export_record_ptr
                        == Some(sst as *const Spanned<SST> as usize);
                    self.infer_record(fields, eff, is_session_export)
                }
                Base::NominalRecord(rec_name, fields) => {
                    self.infer_nominal_record(rec_name, fields, eff, span)
                }
                Base::RecordUpdate(base, fields) => self.infer_record_update(base, fields, eff),
                Base::NominalRecordUpdate(rec_name, base, fields) => {
                    self.infer_nominal_record_update(rec_name, base, fields, eff, span)
                }
                Base::Field(rec, field) => self.infer_field(rec, field, eff, span),
                Base::Block(stmts) => self.infer_block(stmts, eff, span),
                Base::Assign(pat, expr) => {
                    self.infer_assign(pat, expr, eff, is_direct_root_stmt)?;
                    Ok(Ty::Unit)
                }
                Base::DeclareMut(_, _) | Base::MutAssign(_, _) => {
                    unreachable!("DeclareMut and MutAssign are lowered to Assign during hoisting")
                }
                Base::Effect(sym, name) => {
                    if !is_direct_root_stmt
                        && self.is_session_root_decl_scope()
                        && !self.scopes.session_dep_capture_stack.is_empty()
                    {
                        self.mark_session_dep_capture_overflow();
                    }
                    self.register_effect_decl(*sym, name, span);
                    Ok(Ty::Unit)
                }
                Base::EffectAlias(name, row) => {
                    if !is_direct_root_stmt
                        && self.is_session_root_decl_scope()
                        && !self.scopes.session_dep_capture_stack.is_empty()
                    {
                        self.mark_session_dep_capture_overflow();
                    }
                    self.register_effect_alias(name, row, span)?;
                    Ok(Ty::Unit)
                }
                Base::Builtin(Builtin::RecordMerge) => Err(Syntax::error(
                    "`record-merge` must be applied directly to two records (`record-merge override base`)",
                    span,
                )),
                Base::Builtin(Builtin::GrammarReduceFlat) => Err(Syntax::error(
                    "`__grammar-reduce-flat` must be applied directly to all 5 arguments",
                    span,
                )),
                Base::Builtin(Builtin::GrammarReduceFlatOpts) => Err(Syntax::error(
                    "`__grammar-reduce-flat-opts` must be applied directly to all 6 arguments",
                    span,
                )),
                Base::Builtin(Builtin::MapGetIn) if !span.source().is_builtin_std() => {
                    Err(Self::bare_std_map_path_fn_err(1, span))
                }
                Base::Builtin(Builtin::MapAssocIn) if !span.source().is_builtin_std() => {
                    Err(Self::bare_std_map_path_fn_err(2, span))
                }
                Base::Builtin(b) => Ok(self.infer_builtin(*b)),
                Base::TypeDecl(td) => self.infer_type_decl_stmt(td, eff, span, is_direct_root_stmt),
                Base::Trait(decl) => {
                    self.infer_trait(decl, is_direct_root_stmt)?;
                    Ok(Ty::Unit)
                }
                Base::Impl(impl_decl) => {
                    self.infer_impl(impl_decl, eff, span, is_direct_root_stmt)?;
                    Ok(Ty::Unit)
                }
                Base::TypeAscribe(expr, ty_expr) => {
                    self.infer_type_ascribe(expr, ty_expr, eff, span)
                }
                Base::Raise(expr) => self.infer_raise(expr, eff, span),
                Base::Warn(expr) => self.infer_warn(expr, eff, span),
                Base::Call(fun, arg) => self.infer_call(fun, arg, eff, span),
                Base::BinOp(op, left, right) => self.infer_binop(*op, left, right, eff, span),
                Base::UnaryOp(op @ (UnaryOp::Neg | UnaryOp::Pos), operand) => {
                    self.infer_unary_op(*op, operand, eff, span)
                }
                Base::If(cond, then_b, else_b) => {
                    self.infer_if_hybrid(cond, then_b, else_b, None, eff, span)
                }
                Base::Match(scrutinee, arms) => {
                    self.infer_match_with_expected(scrutinee, arms, None, eff, span)
                }
                Base::TypeUse(tu) => self.infer_type_use(&tu.0, &tu.1, is_direct_root_stmt),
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
            SST::ScopedDefer(sl) => self.infer_defer(sl, eff),
        }
    }

    #[inline(never)]
    pub(super) fn infer_lit(&mut self, lit: &Lit, span: &Span) -> Ty {
        match lit {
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
        }
    }

    #[inline(never)]
    fn infer_symbol(&mut self, sym: UniqueSymbol, span: &Span) -> Result<Ty, Syntax> {
        if !span.source().is_builtin_std() && !self.scopes.allow_bare_std_map_path_sym {
            if let Some(&kind) = self.scopes.std_map_path_fns.get(&sym) {
                if matches!(kind, 1..=3) {
                    return Err(Self::bare_std_map_path_fn_err(kind, span));
                }
            }
        }
        let scheme = self.scopes.env.get(&sym).cloned().ok_or_else(|| {
            let name = self
                .scopes
                .symbol_names
                .get(&sym)
                .map(String::as_str)
                .unwrap_or("symbol");
            Syntax::error(
                &format!("Unbound variable `{}` during type inference", name),
                span,
            )
        })?;
        let ty = self.instantiate_at_site(sym, &scheme, span)?;
        self.record_session_sym_ref(sym);
        self.record_session_ty_deps(&ty);
        Ok(ty)
    }

    #[inline(never)]
    fn infer_label(&mut self, name: &str, span: &Span) -> Result<Ty, Syntax> {
        // In hoisted SST, bound labels (such as `effect Write`) have
        // already been lowered to `Base::Symbol(unique)`, so any
        // remaining `Base::Label(_, name)` must be a declared ADT
        // constructor. (Open condition/warning/restart tags are
        // accepted only via `infer_open_tag_expr`.)
        if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(name, span)? {
            if is_nullary {
                return Ok(adt_ty);
            } else {
                let fn_eff = self.fresh_effect_row();
                if let Some(payload_te) = self.adt_ctor_payload_type_expr(name) {
                    let checks = self.contract_chain_for_portable_type_expr(&payload_te, true);
                    if !checks.is_empty() {
                        self.add_effect_tag(&fn_eff, EffectTag::condition(), span)?;
                        self.traits
                            .trait_plan
                            .contract_ctor_fn_sites
                            .insert(span.key(), (name.to_string(), checks));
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

    #[inline(never)]
    fn infer_tuple(&mut self, elems: &[Spanned<SST>], eff: &EffectRow) -> Result<Ty, Syntax> {
        let mut tys = Vec::with_capacity(elems.len());
        for elem in elems {
            tys.push(self.infer(elem, eff)?);
        }
        Ok(Ty::Tuple(tys))
    }

    #[inline(never)]
    fn infer_list(&mut self, items: &[Spanned<SST>], eff: &EffectRow) -> Result<Ty, Syntax> {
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
            match self.join_effect_types(&elem_ty, &item_ty, &item.span) {
                Ok(joined) => {
                    self.commit_trail(mark);
                    elem_ty = joined;
                    seen_tys.push((item_ty, item.span.clone()));
                }
                Err(err) => {
                    self.rollback_trail(mark);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
                    let w_elem = self.widen_set_types_deep_opt(&elem_ty);
                    let w_item = self.widen_set_types_deep_opt(&item_ty);
                    if w_elem.is_some() || w_item.is_some() {
                        let mut widened = w_elem.unwrap_or_else(|| elem_ty.clone());
                        for (prev_ty, prev_sp) in &seen_tys {
                            let w_prev = self.widen_set_types_deep_opt(prev_ty);
                            widened = self.join_effect_types(
                                &widened,
                                w_prev.as_ref().unwrap_or(prev_ty),
                                prev_sp,
                            )?;
                        }
                        widened = self.join_effect_types(
                            &widened,
                            w_item.as_ref().unwrap_or(&item_ty),
                            &item.span,
                        )?;
                        elem_ty = widened;
                        seen_tys.push((item_ty, item.span.clone()));
                    } else {
                        self.unify(&elem_ty, &item_ty, &item.span)?;
                    }
                }
            }
        }
        Ok(Ty::List(Box::new(elem_ty)))
    }

    #[inline(never)]
    fn infer_record(
        &mut self,
        fields: &[(String, Spanned<SST>)],
        eff: &EffectRow,
        allow_bare_std_map_syms: bool,
    ) -> Result<Ty, Syntax> {
        let mut map = BTreeMap::new();
        for (name, val) in fields {
            let prev = self.scopes.allow_bare_std_map_path_sym;
            if allow_bare_std_map_syms && matches!(&val.item, SST::Base(Base::Symbol(_))) {
                self.scopes.allow_bare_std_map_path_sym = true;
            }
            let res = self.infer(val, eff);
            self.scopes.allow_bare_std_map_path_sym = prev;
            let val_ty = res?;
            map.insert(name.clone(), val_ty);
        }
        Ok(Ty::Record(FieldRow::from_fields(map, None)))
    }

    #[inline(never)]
    fn infer_record_update(
        &mut self,
        base: &Spanned<SST>,
        fields: &[(String, Spanned<SST>)],
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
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

    /// Executes `f` with an empty `module_provenance_prefix` when declaring a
    /// root-level built-in `prelude`/`std.*` type inside a combined whole-program
    /// check (such as `Session::type_of`), so canonical built-in types like
    /// `Option` and `Result` keep their exact unqualified canonical names while
    /// user declarations in the same block retain `"root"` provenance.
    #[inline]
    fn with_builtin_std_root_provenance<T>(
        &mut self,
        span: &Span,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if span.source().is_builtin_std()
            && self.local_decl_scope_depth() == 0
            && !self.scopes.session_top_type_mode
            && self.scopes.module_provenance_prefix == "root"
        {
            let prev = core::mem::take(&mut self.scopes.module_provenance_prefix);
            let res = f(self);
            self.scopes.module_provenance_prefix = prev;
            res
        } else {
            f(self)
        }
    }

    #[inline(never)]
    fn infer_type_decl_stmt(
        &mut self,
        td: &crate::construct::tree::TypeDecl<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
        span: &Span,
        is_direct_root_stmt: bool,
    ) -> Result<Ty, Syntax> {
        let capture_contract = is_direct_root_stmt
            && self.is_session_root_level()
            && Self::is_user_contract_type_decl(td);
        if capture_contract {
            self.push_session_dep_capture(Some(td.name.clone()), None);
        }
        let res = (|| -> Result<Ty, Syntax> {
            self.with_builtin_std_root_provenance(span, |u| u.register_type_decl(td, span))?;
            self.validate_type_decl(td, span)?;
            self.infer_contract_decl(td, eff, span)?;
            Ok(Ty::Unit)
        })();
        if capture_contract {
            if let Some(mut frame) = self.pop_session_dep_capture() {
                if res.is_ok() {
                    if let Some(qname) = self
                        .scopes
                        .type_defs
                        .get(&td.name)
                        .map(|d| d.qualified_name().to_string())
                    {
                        frame.canonical_deps.remove(&qname);
                        self.scopes
                            .session_contract_deps
                            .insert(qname, frame.into_captured());
                    }
                }
            }
        }
        if res.is_ok() && self.is_session_root_decl_scope() {
            self.record_session_root_type_decl_binding(&td.name, is_direct_root_stmt);
        }
        res
    }

    #[inline(never)]
    fn infer_type_ascribe(
        &mut self,
        expr: &Spanned<SST>,
        ty_expr: &Spanned<TypeExpr>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let ann_ty = self.resolve_type_expr(ty_expr)?;
        let checks = self.contract_chain_for_type_expr(&ty_expr.item, true);
        if !checks.is_empty() {
            self.add_contract_condition_effect(eff, &ty_expr.span)?;
            self.traits
                .trait_plan
                .contract_ascribe_sites
                .insert(span.key(), checks);
        }
        self.infer_or_check_against(expr, &ann_ty, eff, &ty_expr.span)?;
        self.drain_active_tuple_indices(span)?;
        Ok(ann_ty)
    }

    #[inline(never)]
    fn infer_raise(
        &mut self,
        expr: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let expr_ty = self.infer(expr, eff)?;
        self.note_effect_escape_payload(&expr_ty);
        self.note_ty_escape_sink_vars(&expr_ty, span)?;
        for tag in self.infer_signal_tags(expr, &expr_ty, false) {
            self.add_effect_tag(eff, tag, span)?;
        }
        Ok(self.fresh_ty_var(VarKind::Any))
    }

    #[inline(never)]
    fn infer_warn(
        &mut self,
        expr: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let expr_ty = self.infer(expr, eff)?;
        self.note_effect_escape_payload(&expr_ty);
        self.note_ty_escape_sink_vars(&expr_ty, span)?;
        for tag in self.infer_signal_tags(expr, &expr_ty, true) {
            self.add_effect_tag(eff, tag, span)?;
        }
        Ok(Ty::Unit)
    }

    #[inline(never)]
    fn infer_unary_op(
        &mut self,
        op: UnaryOp,
        operand: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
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

    #[inline(never)]
    fn infer_defer(
        &mut self,
        sl: &ScopedLambda<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        self.with_decl_scope_and_effects_unit(&Ty::Unit, eff, &sl.body.span, |u| {
            let _ = u.infer(&sl.body, eff)?;
            Ok(())
        })?;
        Ok(Ty::Unit)
    }

    pub(super) fn infer_or_check_against(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.ty_needs_bidirectional(expected) {
            self.check_expr(expr, expected, eff)
        } else {
            let actual = self.infer(expr, eff)?;
            if self.ty_needs_bidirectional(&actual) {
                self.check_subtype(&actual, expected, span)
            } else {
                self.unify(&actual, expected, span)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::compiler::unify) fn validate_nominal_record_fields(
        &mut self,
        rec_name: &str,
        expected_fields: &BTreeMap<String, Ty>,
        fields: &[(String, Spanned<SST>)],
        checks: Vec<(String, super::DictAccess)>,
        is_update: bool,
        check_mode: bool,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut seen = HashSet::new();
        for (fname, val) in fields {
            if !seen.insert(fname.as_str()) {
                let ctx = if is_update {
                    "update of record"
                } else {
                    "record"
                };
                return Err(Syntax::error(
                    &format!("Duplicate field `{}` in {} `{}`", fname, ctx, rec_name),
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
            if check_mode {
                let pruned_fty = self.prune_ty(expected_fty);
                self.check_expr(val, &pruned_fty, eff)?;
            } else {
                self.infer_or_check_against(val, expected_fty, eff, &val.span)?;
            }
        }
        if !is_update {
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
        }
        if !checks.is_empty() {
            if check_mode {
                self.add_effect_tag(eff, crate::common::EffectTag::condition(), span)?;
            } else {
                self.add_contract_condition_effect(eff, span)?;
            }
            self.traits
                .trait_plan
                .contract_ascribe_sites
                .insert(span.key(), checks);
        }
        Ok(())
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
        self.validate_nominal_record_fields(
            rec_name,
            &expected_fields,
            fields,
            checks,
            false,
            false,
            eff,
            span,
        )?;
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
        self.infer_or_check_against(base, &result_ty, eff, &base.span)?;
        self.validate_nominal_record_fields(
            rec_name,
            &expected_fields,
            fields,
            checks,
            true,
            false,
            eff,
            span,
        )?;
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
        if !span.source().is_builtin_std() {
            if let Some(kind) = self.classify_std_map_path_field(rec, field) {
                if matches!(kind, 1..=3) {
                    return Err(Self::bare_std_map_path_fn_err(kind, span));
                }
            }
        }
        // Preserve polymorphic schemes (and trait constraints) when projecting
        // directly from a statically known module (e.g. `m.id 1`, `m.describe 42`).
        if let Some(exports) = self.lookup_module_exports(rec).cloned() {
            if let Some(scheme) = exports.schemes.get(field).cloned() {
                if let Some(ref mut st) = self.trackers.side_table {
                    st.field_resolutions.insert(
                        span.key(),
                        super::RawFieldResolution::ModuleExport {
                            field: field.to_string(),
                            scheme: scheme.clone(),
                        },
                    );
                }
                let is_trait_method = exports.traits.method_to_trait.get(field).cloned();
                if scheme.trait_bounds.is_empty() {
                    let inst_ty = self.instantiate(&scheme, span)?;
                    if !self.scopes.session_dep_capture_stack.is_empty() {
                        if let Some((root_sym, _)) = Self::extract_module_path(&rec.item) {
                            self.record_session_sym_ref(root_sym);
                        }
                        if is_trait_method.is_some() {
                            self.record_outer_user_module_use(&exports);
                            self.record_outer_user_module_path_use(rec);
                        }
                        self.record_session_ty_deps(&inst_ty);
                    }
                    return Ok(inst_ty);
                }
                let (inst_ty, ty_subst, row_subst) = self.instantiate_core(&scheme, span)?;
                if !self.scopes.session_dep_capture_stack.is_empty() {
                    if let Some((root_sym, _)) = Self::extract_module_path(&rec.item) {
                        self.record_session_sym_ref(root_sym);
                    }
                    self.record_outer_user_module_use(&exports);
                    self.record_outer_user_module_path_use(rec);
                    self.record_session_ty_deps(&inst_ty);
                }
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
                        Some(inst_ty.clone()),
                    );
                    self.traits
                        .trait_plan
                        .field_method_sites
                        .insert(field_key, (method_name, super::DictExpr::Deferred(cid)));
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
                            Some(inst_ty.clone()),
                        );
                        args.push(super::DictExpr::Deferred(cid));
                    }
                    self.traits
                        .trait_plan
                        .field_call_sites
                        .insert(field_key, args);
                }
                return Ok(inst_ty);
            }
        }
        if let Ok(tuple_idx) = field.parse::<usize>() {
            let rec_ty = self.infer(rec, eff)?;
            let elem_ty = match self.project_tuple_index_ty(&rec_ty, tuple_idx, span)? {
                Some(projected) => projected,
                None => {
                    let elem_ty = self.fresh_ty_var(VarKind::Any);
                    self.push_deferred_tuple_index(
                        rec_ty,
                        tuple_idx,
                        elem_ty.clone(),
                        span.clone(),
                    )?;
                    elem_ty
                }
            };
            self.record_session_ty_deps(&elem_ty);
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
        let expected = self.fresh_record_var_checked(
            RecordConstraint::single(field.to_string(), field_ty.clone()),
            span,
        )?;
        self.unify(&rec_ty, &expected, span)?;
        self.record_session_ty_deps(&field_ty);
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
        let explicit_tys: Vec<Ty> = explicit_has_vars.iter().map(|&v| Ty::Var(v)).collect();
        let mut initial = Vec::with_capacity(1 + explicit_tys.len());
        initial.push(super::walk::TyDagWork::Ty(ty));
        for ety in &explicit_tys {
            initial.push(super::walk::TyDagWork::Ty(ety));
        }
        let mut visited = super::walk::TyDagVisited::default();
        let mut steps = 0usize;
        let opts = super::walk::TyDagWalkOpts::default_depth().with_max_depth(None);
        let _ = super::walk::visit_ty_dag_raw(
            &self.arena,
            initial,
            opts,
            &mut visited.ty_vars,
            &mut visited.row_vars,
            &mut steps,
            || core::ops::ControlFlow::<()>::Continue(()),
            |ev| {
                if let super::walk::TyDagEvent::UnboundTyVar(id, Some(rc)) = ev {
                    let fields: BTreeSet<String> = rc.fields.keys().cloned().collect();
                    out.push((
                        id,
                        fields,
                        rc.homogeneous.is_some(),
                        explicit_has_vars.contains(&id),
                    ));
                }
                core::ops::ControlFlow::Continue(())
            },
        );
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

    /// Installs `tdef` into `trait_defs[key]` with O(1) duplicate skipping (by
    /// monotonic `origin_id`) and pre-clone `resolve_type_budget` debiting.
    /// When installing an alias (`tdef.name != key`), pre-charges any displaced
    /// canonical `TraitDef` preservation and canonical `backing_trait_defs`
    /// mirroring performed by [`Unifier::insert_scoped_trait_def`].
    fn import_trait_def_budgeted(
        &mut self,
        key: String,
        tdef: &super::TraitDef,
        span: &Span,
    ) -> Result<(), Syntax> {
        let unpersisted = tdef.is_unpersisted_session_trait() || self.is_session_root_decl_scope();
        let new_is_alias = tdef.name != key;
        let needs_mirror_canonical =
            new_is_alias && !self.traits.backing_trait_defs.contains_key(&tdef.name);
        if let Some(cur) = self.traits.trait_defs.get(&key) {
            if cur.base_origin_id() != 0
                && cur.base_origin_id() == tdef.base_origin_id()
                && cur.name == tdef.name
                && cur.is_unpersisted_session_trait() == unpersisted
                && !needs_mirror_canonical
            {
                return Ok(());
            }
        }
        let budget_cap = self.limits.resolve_type_budget.saturating_add(1);
        let mut cost = Self::trait_def_clone_cost_capped(tdef, budget_cap);
        if needs_mirror_canonical {
            cost = cost.saturating_add(cost);
        }
        if new_is_alias {
            if let Some(old) = self.traits.trait_defs.get(&key) {
                if old.name == key {
                    let already_backed =
                        self.traits
                            .backing_trait_defs
                            .get(&key)
                            .is_some_and(|b| {
                                b.base_origin_id() != 0
                                    && b.base_origin_id() == old.base_origin_id()
                                    && b.name == old.name
                                    && b.is_unpersisted_session_trait()
                                        == old.is_unpersisted_session_trait()
                            });
                    if !already_backed {
                        let old_cost = Self::trait_def_clone_cost_capped(old, budget_cap);
                        cost = cost.saturating_add(old_cost);
                    }
                }
            }
        }
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, cost, span)?;
        let mut cloned = tdef.clone();
        cloned.set_unpersisted_session_trait(unpersisted);
        self.insert_scoped_trait_def(key, cloned);
        Ok(())
    }

    /// Installs `tdef` into `backing_trait_defs[key]` with O(1) duplicate
    /// skipping (by monotonic `origin_id`) and pre-clone `resolve_type_budget`
    /// debiting. Backing traits remain strictly invisible to surface `impl`
    /// declarations and surface trait constraints.
    fn import_backing_trait_def_budgeted(
        &mut self,
        key: String,
        tdef: &super::TraitDef,
        span: &Span,
    ) -> Result<(), Syntax> {
        let unpersisted = tdef.is_unpersisted_session_trait() || self.is_session_root_decl_scope();
        if let Some(cur) = self.traits.backing_trait_defs.get(&key) {
            if cur.base_origin_id() != 0
                && cur.base_origin_id() == tdef.base_origin_id()
                && cur.name == tdef.name
                && cur.is_unpersisted_session_trait() == unpersisted
            {
                return Ok(());
            }
        }
        let cost = Self::trait_def_clone_cost_capped(
            tdef,
            self.limits.resolve_type_budget.saturating_add(1),
        );
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, cost, span)?;
        let mut cloned = tdef.clone();
        cloned.set_unpersisted_session_trait(unpersisted);
        self.insert_scoped_backing_trait_def(key, cloned);
        Ok(())
    }

    #[inline(never)]
    fn infer_type_use(
        &mut self,
        module_expr: &Spanned<SST>,
        imports: &[(String, String)],
        is_direct_root_stmt: bool,
    ) -> Result<Ty, Syntax> {
        let mod_path = Self::extract_module_path(&module_expr.item);
        if !self.scopes.session_dep_capture_stack.is_empty() {
            if let Some((root_sym, _)) = &mod_path {
                self.record_session_sym_ref(*root_sym);
            }
        }
        if let Some(exports) = self.lookup_module_exports(module_expr).cloned() {
            let mt = &exports.traits;
            let span = &module_expr.span;
            let mut imported_any_decl = false;
            for (orig_name, local_name) in imports {
                if crate::common::is_reserved_builtin_type_name(local_name) {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot import type as reserved built-in type name `{}`",
                            local_name
                        ),
                        span,
                    ));
                }
                if let Some(tdef) = mt.traits.get(orig_name) {
                    imported_any_decl = true;
                    self.import_trait_def_budgeted(local_name.clone(), tdef, span)?;
                    if self.local_decl_scope_depth() == 0 {
                        if let Some(frame) = self.scopes.local_imported_traits_stack.last_mut() {
                            frame.insert(local_name.clone());
                        }
                    }
                }
                if let Some(tags) = mt.effect_aliases.get(orig_name) {
                    imported_any_decl = true;
                    let cost = Self::effect_tags_clone_cost_capped(
                        tags,
                        self.limits.resolve_type_budget.saturating_add(1),
                    );
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        cost,
                        span,
                    )?;
                    self.insert_scoped_effect_alias(local_name.clone(), tags.clone());
                }
                if let Some((tdef, ctors)) = mt.types.get(orig_name) {
                    imported_any_decl = true;
                    let def_cost = Self::type_def_clone_cost_capped(
                        tdef,
                        self.limits.resolve_type_budget.saturating_add(1),
                    );
                    let ctors_cost = ctors.len().saturating_mul(2);
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        def_cost.saturating_add(ctors_cost),
                        span,
                    )?;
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
                    let qname = imported_def.qualified_name().to_string();
                    let needs_canonical_update = self
                        .scopes
                        .canonical_type_defs
                        .get(&qname)
                        != Some(&imported_def);
                    if needs_canonical_update {
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            def_cost,
                            span,
                        )?;
                        self.insert_scoped_canonical_type_def(
                            qname.clone(),
                            imported_def.clone(),
                        );
                    }
                    self.insert_scoped_type_def(local_name.clone(), imported_def);
                    for (ctor, _adt) in ctors {
                        self.insert_scoped_ctor_to_adt(ctor.clone(), local_name.clone());
                    }
                    if self.is_session_root_decl_scope() {
                        if is_direct_root_stmt {
                            self.scopes
                                .session_unpersisted_leaked_type_bindings
                                .remove(local_name);
                            for (ctor, _) in ctors {
                                self.scopes.session_unpersisted_leaked_ctors.remove(ctor);
                            }
                        } else {
                            if needs_canonical_update {
                                self.scopes
                                    .session_unpersisted_leaked_type_qnames
                                    .insert(qname.clone());
                            }
                            self.scopes
                                .session_unpersisted_leaked_type_bindings
                                .insert(local_name.clone(), qname.clone());
                            for (ctor, _) in ctors {
                                self.scopes
                                    .session_unpersisted_leaked_ctors
                                    .insert(ctor.clone(), qname.clone());
                            }
                            if !self.scopes.session_dep_capture_stack.is_empty() {
                                self.mark_session_dep_capture_overflow();
                            }
                        }
                    }
                }
            }
            // User module type/trait/effect-alias exports are not persisted on
            // `SessionModuleSchemes`, so importing them inside a top-level
            // session contract or `impl` from an outer user module fails closed
            // and retires cleanly on commit rather than poisoning later prompts.
            if imported_any_decl {
                self.record_outer_user_module_use(&exports);
                self.record_outer_user_module_path_use(module_expr);
                if !is_direct_root_stmt
                    && self.is_session_root_decl_scope()
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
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

    pub(super) fn lookup_module_exports(
        &self,
        rec: &Spanned<SST>,
    ) -> Option<&Arc<super::ModuleExports>> {
        let (root_sym, segs) = Self::extract_module_path(&rec.item)?;
        let mut cur = self.scopes.modules.get(&root_sym)?;
        for seg in &segs {
            cur = cur.nested.get(seg)?;
        }
        Some(cur)
    }

    pub(super) fn register_effect_decl(&mut self, sym: UniqueSymbol, name: &str, span: &Span) {
        if let Some(existing) = self.scopes.env.get(&sym).cloned() {
            if let Ty::EffectHandle { tag, .. } = self.prune_ty(&existing.ty) {
                self.insert_scoped_effect_tag_by_name(name.to_string(), tag);
            }
            return;
        }
        let tag = self.fresh_effect_tag(name.to_string());
        if let Some(scope) = self.effects.effect_scope_stack.last_mut() {
            scope.tags.push(tag.clone());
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
            self.note_non_module_binding(sym);
            self.scopes.env.insert(sym, scheme);
            return;
        }
        let arg = self.fresh_ty_var(VarKind::Any);
        let ret = self.fresh_ty_var(VarKind::Any);
        if !is_builtin {
            self.effects.effect_tag_handles
                .insert(tag.clone(), (arg.clone(), ret.clone(), span.clone()));
        }
        let eff_ty = self.box_mono_ty(Ty::EffectHandle {
            tag,
            arg: Box::new(arg),
            ret: Box::new(ret),
        });
        self.note_non_module_binding(sym);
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
        let is_session_root_block = is_root && self.is_session_root_level();
        let pre_mut_len = self.scopes.live_mut_syms.len();
        if !is_root {
            self.push_effect_scope();
        }
        let res = self.infer_block_inner_with_root(stmts, eff, is_session_root_block);
        // `do ... end` (`Base::Block`) does not close a lexical variable scope;
        // `mut` bindings declared inside it stay live in the enclosing scope, so
        // do not truncate `live_mut_syms` here (keep `pre_mut_len` as the outer
        // boundary for `check_no_escaping_local_effects`).
        let block_frame = if !is_root {
            Some(self.pop_effect_scope())
        } else {
            None
        };
        let last_ty = match res {
            Ok(ty) => ty,
            Err(err) => {
                self.maybe_clear_effect_mut_logs();
                return Err(err);
            }
        };
        if let Some(frame) = block_frame {
            let prop_tags = frame.tags.clone();
            let check_res =
                self.check_no_escaping_local_effects(frame, &last_ty, eff, pre_mut_len, span);
            self.maybe_clear_effect_mut_logs();
            check_res?;
            // `do ... end` (`Base::Block`) does not close a lexical variable
            // scope, so local `effect` declarations remain live in the
            // enclosing lexical scope and must stay tracked by its frame.
            self.propagate_effect_tags_to_parent(prop_tags);
        }
        Ok(last_ty)
    }

    #[inline(never)]
    fn infer_block_pass1(
        &mut self,
        stmts: &[Spanned<SST>],
        is_session_root_block: bool,
    ) -> Result<(HashMap<usize, String>, HashSet<UniqueSymbol>), Syntax> {
        // Pre-register `effect` declarations in this block BEFORE validating
        // `effect Alias = (...)` and `type` declarations so aliases resolve
        // against the exact same generative `EffectTag`.
        for stmt in stmts {
            if let SST::Base(Base::Effect(sym, name)) = &stmt.item {
                if !is_session_root_block
                    && self.is_session_root_decl_scope()
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
                }
                self.register_effect_decl(*sym, name, &stmt.span);
            }
        }
        for stmt in stmts {
            if let SST::Base(Base::EffectAlias(name, row)) = &stmt.item {
                if !is_session_root_block
                    && self.is_session_root_decl_scope()
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
                }
                self.register_effect_alias(name, row, &stmt.span)?;
            }
        }

        // Pass 1a: Reserve provenance-qualified names (keyed by statement index
        // so macro-generated `TypeDecl`s sharing a span never collide) and
        // install placeholder `TypeDef` stubs for every `TypeDecl` in this
        // block before lowering any declaration body so mutual and forward type
        // references in the same block qualify immediately to canonical names
        // in Pass 1b.
        let mut block_type_qnames: HashMap<usize, String> = HashMap::new();
        let mut pre_registered_names: HashSet<&str> = HashSet::new();
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                let bind_bare = pre_registered_names.insert(td.name.as_str());
                let qname = self.with_builtin_std_root_provenance(&stmt.span, |u| {
                    u.pre_register_type_decl_stub(td, &stmt.span, bind_bare)
                })?;
                block_type_qnames.insert(stmt_idx, qname);
            }
        }
        // Pass 1b: Lower and register full bodies with all same-block names
        // already present in `type_defs` and `canonical_type_defs`. Save the
        // first-occurrence bare-name and constructor bindings so Pass 2 starts
        // with each bare name pointing at its first declaration in the block
        // rather than a later duplicate.
        let mut seen_pass1b_names: HashSet<&str> = HashSet::new();
        let mut seen_pass1b_ctors: HashSet<String> = HashSet::new();
        let mut first_type_defs: Vec<(String, String)> = Vec::new();
        let mut first_ctors: Vec<(String, String)> = Vec::new();
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                if let Some(qname) = block_type_qnames.get(&stmt_idx) {
                    let is_first_name = seen_pass1b_names.insert(td.name.as_str());
                    self.register_type_decl_with_qname_opts(
                        td,
                        &stmt.span,
                        qname,
                        is_first_name,
                    )?;
                    if !is_session_root_block && self.is_session_root_decl_scope() {
                        self.scopes
                            .session_unpersisted_leaked_type_qnames
                            .insert(qname.clone());
                        if !self.scopes.session_dep_capture_stack.is_empty() {
                            self.mark_session_dep_capture_overflow();
                        }
                    }
                    if is_first_name {
                        if let Some(super::TypeDef::Adt(adt)) =
                            self.scopes.canonical_type_defs.get(qname)
                        {
                            for ctor in &adt.ctor_order {
                                if seen_pass1b_ctors.insert(ctor.clone()) {
                                    first_ctors.push((ctor.clone(), td.name.clone()));
                                }
                            }
                        }
                        first_type_defs.push((td.name.clone(), qname.clone()));
                    }
                }
            }
        }
        for (tname, first_qname) in first_type_defs {
            if self
                .scopes
                .type_defs
                .get(&tname)
                .map(|cur| cur.qualified_name())
                != Some(first_qname.as_str())
            {
                if let Some(first_def) = self.scopes.canonical_type_defs.get(&first_qname).cloned()
                {
                    self.insert_scoped_type_def(tname.clone(), first_def);
                }
            }
            if !is_session_root_block && self.is_session_root_decl_scope() {
                self.record_session_root_type_decl_binding(&tname, false);
            }
        }
        for (ctor, adt_name) in first_ctors {
            if self.scopes.ctor_to_adt.get(&ctor) != Some(&adt_name) {
                self.insert_scoped_ctor_to_adt(ctor, adt_name);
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
        Ok((block_type_qnames, forward_syms))
    }

    #[inline(never)]
    fn infer_block_type_decl(
        &mut self,
        td: &crate::construct::tree::TypeDecl<Spanned<SST>, UniqueSymbol>,
        qname: Option<&String>,
        eff: &EffectRow,
        span: &Span,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        let capture_contract = is_direct_root_stmt
            && self.is_session_root_level()
            && Self::is_user_contract_type_decl(td);
        if capture_contract {
            self.push_session_dep_capture(Some(td.name.clone()), qname.cloned());
        }
        let res = (|| -> Result<(), Syntax> {
            if let Some(qname) = qname {
                // Preserve immutability of `canonical_type_defs[qname]`:
                // re-lower against Pass-2 `type_defs` and reuse `qname`
                // only when structurally identical to the Pass-1b
                // canonical definition. Whenever an intervening `use` or
                // duplicate `type` changed a referenced type, allocate a
                // fresh unique `qname2` so prior nominal references stay
                // immutable and distinct.
                let pass2_def = self.build_type_def_with_qname(td, span, qname)?;
                let existing_matches = self
                    .scopes
                    .canonical_type_defs
                    .get(qname)
                    .is_some_and(|existing| existing.structurally_equal(&pass2_def));
                if existing_matches {
                    self.activate_type_def(&td.name, pass2_def);
                } else {
                    let fresh_qname = self.with_builtin_std_root_provenance(span, |u| {
                        u.qualify_type_name(&td.name, false)
                    });
                    self.register_type_decl_with_qname(td, span, &fresh_qname)?;
                }
            } else {
                let _ = self.with_builtin_std_root_provenance(span, |u| {
                    u.register_type_decl(td, span)
                })?;
            }
            self.validate_type_decl(td, span)?;
            self.infer_contract_decl(td, eff, span)?;
            Ok(())
        })();
        if capture_contract {
            if let Some(mut frame) = self.pop_session_dep_capture() {
                if res.is_ok() {
                    if let Some(final_qname) = self
                        .scopes
                        .type_defs
                        .get(&td.name)
                        .map(|d| d.qualified_name().to_string())
                    {
                        frame.canonical_deps.remove(&final_qname);
                        self.scopes
                            .session_contract_deps
                            .insert(final_qname, frame.into_captured());
                    }
                }
            }
        }
        if res.is_ok() && self.is_session_root_decl_scope() {
            self.record_session_root_type_decl_binding(&td.name, is_direct_root_stmt);
        }
        res
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_block_forward_assign(
        &mut self,
        sym: UniqueSymbol,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        stmt_span: &Span,
        eff: &EffectRow,
        fg: &mut ForwardBlockState,
    ) -> Result<(), Syntax> {
        let existing = self.scopes.env[&sym].ty.clone();
        let rhs_ty = if let Pattern::Typed(_, ann) = &pat.item {
            self.push_ann_scope(HashMap::new());
            let ann_ty = self.resolve_type_expr(ann);
            self.pop_ann_scope();
            let ann_ty = ann_ty?;
            self.infer_or_check_against(expr, &ann_ty, eff, &ann.span)?;
            let ty = ann_ty;
            let checks = self.contract_chain_for_type_expr(&ann.item, true);
            if !checks.is_empty() {
                self.add_contract_condition_effect(eff, &pat.span)?;
                self.traits
                    .trait_plan
                    .contract_assign_sites
                    .insert(pat.span.key(), checks);
            }
            self.attach_fn_type_contracts(expr, &ann.item, &ty, &ann.span)?;
            ty
        } else {
            self.infer(expr, eff)?
        };
        self.unify(&existing, &rhs_ty, stmt_span)?;
        if pat.span.source().is_builtin_std() {
            self.register_builtin_std_binding(sym, pat.span.source().path_str());
        }
        if is_non_expansive(expr, &self.scopes.mutable_symbols)
            && !self.scopes.mutable_symbols.contains(&sym)
        {
            fg.pending_gen.push((sym, existing));
            fg.pending_syms.insert(sym);
        } else {
            self.clamp_levels(&existing, self.arena.level - 1, stmt_span)?;
            fg.clamped_syms.push(sym);
        }
        let mut rhs_bound = Vec::new();
        collect_non_scoped_bound_syms(&expr.item, &mut rhs_bound);
        for bsym in rhs_bound {
            if bsym != sym
                && !fg.pending_syms.contains(&bsym)
                && !fg.forward_syms.contains(&bsym)
            {
                if let Some(sch) = self.scopes.env.get(&bsym).cloned() {
                    self.clamp_scheme_free_levels(&sch, self.arena.level - 1, stmt_span)?;
                }
                fg.clamped_syms.push(bsym);
            }
        }
        fg.remaining_defs -= 1;
        if fg.remaining_defs == 0 {
            self.arena.level -= 1;
            fg.active = false;
            self.clamp_wanted_from(fg.constraint_start_id, stmt_span)?;
            for csym in fg.clamped_syms.drain(..) {
                if !fg.pending_syms.contains(&csym) {
                    if let Some(sch) = self.scopes.env.get(&csym).cloned() {
                        self.clamp_scheme_free_levels(&sch, self.arena.level, stmt_span)?;
                    }
                }
            }
            for (gsym, gty) in fg.pending_gen.drain(..) {
                let scheme = self.generalize_checked(&gty, stmt_span)?;
                self.env_insert(gsym, scheme);
            }
            fg.pending_syms.clear();
        }
        Ok(())
    }

    #[inline(never)]
    fn infer_block_clamp_forward_stmt(
        &mut self,
        stmt: &Spanned<SST>,
        fg: &mut ForwardBlockState,
    ) -> Result<(), Syntax> {
        let mut promoted_sym: Option<UniqueSymbol> = None;
        if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
            if let Some(sym) = single_pattern_sym(&pat.item) {
                if let Some(sch) = self.scopes.env.get(&sym).cloned() {
                    if sch.trait_bounds.is_empty()
                        && is_non_expansive(expr, &self.scopes.mutable_symbols)
                        && !self.scopes.mutable_symbols.contains(&sym)
                    {
                        fg.pending_gen.push((sym, sch.ty));
                        fg.pending_syms.insert(sym);
                        promoted_sym = Some(sym);
                    }
                }
            }
        }
        let mut stmt_bound = Vec::new();
        collect_non_scoped_bound_syms(&stmt.item, &mut stmt_bound);
        for bsym in stmt_bound {
            if Some(bsym) == promoted_sym
                || fg.pending_syms.contains(&bsym)
                || fg.forward_syms.contains(&bsym)
            {
                continue;
            }
            if let Some(sch) = self.scopes.env.get(&bsym).cloned() {
                self.clamp_scheme_free_levels(&sch, self.arena.level - 1, &stmt.span)?;
            }
            fg.clamped_syms.push(bsym);
        }
        Ok(())
    }

    #[inline(never)]
    fn infer_block_cleanup_forward(
        &mut self,
        fg: &mut ForwardBlockState,
        fallback_span: &Span,
    ) -> Result<(), Syntax> {
        self.arena.level -= 1;
        self.clamp_wanted_from(fg.constraint_start_id, fallback_span)?;
        for csym in fg.clamped_syms.drain(..) {
            if let Some(sch) = self.scopes.env.get(&csym).cloned() {
                self.clamp_scheme_free_levels(&sch, self.arena.level, fallback_span)?;
            }
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn infer_block_inner(
        &mut self,
        stmts: &[Spanned<SST>],
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        self.infer_block_inner_with_root(stmts, eff, false)
    }

    #[inline(never)]
    fn infer_block_inner_with_root(
        &mut self,
        stmts: &[Spanned<SST>],
        eff: &EffectRow,
        is_session_root_block: bool,
    ) -> Result<Ty, Syntax> {
        if stmts.is_empty() {
            return Ok(Ty::Unit);
        }

        let (block_type_qnames, forward_syms) =
            self.infer_block_pass1(stmts, is_session_root_block)?;
        let mut fg: Option<Box<ForwardBlockState>> = if !forward_syms.is_empty() {
            let constraint_start_id = self.traits.next_constraint_id;
            self.arena.level += 1;
            for &sym in &forward_syms {
                let placeholder = self.fresh_ty_var(VarKind::Any);
                self.env_insert(sym, Scheme::mono(placeholder));
            }
            let remaining_defs = forward_syms.len();
            Some(Box::new(ForwardBlockState {
                active: true,
                forward_syms,
                pending_gen: Vec::new(),
                pending_syms: HashSet::new(),
                clamped_syms: Vec::new(),
                remaining_defs,
                constraint_start_id,
            }))
        } else {
            None
        };

        let mut last_ty = Ty::Unit;
        let mut loop_err: Option<Syntax> = None;
        for (stmt_idx, stmt) in stmts.iter().enumerate() {
            if let Some(fg_state) = fg.as_deref_mut() {
                if fg_state.active {
                    if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                        if let Some(sym) = single_pattern_sym(&pat.item) {
                            if fg_state.forward_syms.remove(&sym) {
                                if !is_session_root_block
                                    && self.is_session_root_decl_scope()
                                    && !self.scopes.session_dep_capture_stack.is_empty()
                                {
                                    self.mark_session_dep_capture_overflow();
                                }
                                if let Err(err) = self.infer_block_forward_assign(
                                    sym, pat, expr, &stmt.span, eff, fg_state,
                                ) {
                                    loop_err = Some(err);
                                    break;
                                }
                                last_ty = Ty::Unit;
                                continue;
                            }
                        }
                    }
                }
            }

            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                if let Err(err) = self.infer_block_type_decl(
                    td,
                    block_type_qnames.get(&stmt_idx),
                    eff,
                    &stmt.span,
                    is_session_root_block,
                ) {
                    loop_err = Some(err);
                    break;
                }
                last_ty = Ty::Unit;
                continue;
            }

            let prev_direct_ptr = self.scopes.session_direct_root_node_ptr;
            if is_session_root_block {
                self.scopes.session_direct_root_node_ptr = match &stmt.item {
                    SST::Base(Base::Block(inner)) if Self::is_lowered_use_block(inner) => {
                        Some(&inner[0] as *const Spanned<SST> as usize)
                    }
                    _ => Some(stmt as *const Spanned<SST> as usize),
                };
            }
            let stmt_res = self.infer(stmt, eff);
            self.scopes.session_direct_root_node_ptr = prev_direct_ptr;
            match stmt_res {
                Ok(ty) => last_ty = ty,
                Err(err) => {
                    loop_err = Some(err);
                    break;
                }
            }

            if let Some(fg_state) = fg.as_deref_mut() {
                if fg_state.active {
                    if let Err(err) = self.infer_block_clamp_forward_stmt(stmt, fg_state) {
                        loop_err = Some(err);
                        break;
                    }
                }
            }
        }

        if let Some(mut fg_state) = fg {
            if fg_state.active {
                let clamp_res = self.infer_block_cleanup_forward(&mut fg_state, &stmts[0].span);
                if let Some(err) = loop_err {
                    return Err(err);
                }
                clamp_res?;
            } else if let Some(err) = loop_err {
                return Err(err);
            }
        } else if let Some(err) = loop_err {
            return Err(err);
        }

        Ok(last_ty)
    }

    /// Clamps type and effect variables referenced by wanted trait constraints,
    /// deferred smartmatch sites, and deferred tuple-index sites pushed since
    /// `prev_constraint_id` down to `self.arena.level`.
    ///
    /// Filtering by monotonic constraint IDs rather than vector lengths keeps
    /// clamping exact even if earlier constraints in the active frame were
    /// solved and compacted during expression inference.
    ///
    /// Used before generalization on binding forms that cannot attach per-symbol
    /// dictionary parameters (compound pattern destructuring and forward-referenced
    /// mutually recursive groups) so constrained variables remain monomorphic and
    /// unify cleanly at downstream call sites.
    fn clamp_wanted_from(
        &mut self,
        prev_constraint_id: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let new_constraints: Vec<super::traits::WantedConstraint> = self
            .traits
            .wanted_stack
            .last()
            .map(|w| {
                w.iter()
                    .filter(|wc| wc.id >= prev_constraint_id)
                    .cloned()
                    .collect()
            })
            .unwrap_or_default();
        for wc in new_constraints {
            if self.wanted_may_hit_escape_sink_impl(&wc) {
                let target = self.resolve_ty(&wc.ty);
                self.note_wanted_escape_sink(&wc, &target)?;
            }
            self.clamp_levels(&wc.ty, self.arena.level, span)?;
            if let Some(er) = wc.effect {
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
                s.iter()
                    .filter(|sm| sm.id >= prev_constraint_id)
                    .map(|sm| (sm.lhs_ty.clone(), sm.rhs_ty.clone(), sm.eff.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (lty, rty, er) in new_sm {
            self.clamp_levels(&lty, self.arena.level, span)?;
            self.clamp_levels(&rty, self.arena.level, span)?;
            let (_, tail) = self.flatten_effect_row(&er);
            if let Some(rv) = tail {
                self.lower_row_var_level(rv, self.arena.level);
            }
        }
        let new_ti: Vec<(Ty, Ty)> = self
            .traits
            .tuple_index_stack
            .last()
            .map(|s| {
                s.iter()
                    .filter(|ti| {
                        ti.id >= prev_constraint_id
                            && !self.traits.solved_tuple_indices.contains_key(&ti.id)
                    })
                    .map(|ti| (ti.target_ty.clone(), ti.elem_ty.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (target_ty, elem_ty) in new_ti {
            self.clamp_levels(&target_ty, self.arena.level, span)?;
            self.clamp_levels(&elem_ty, self.arena.level, span)?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn infer_assign(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        if !is_direct_root_stmt
            && self.is_session_root_decl_scope()
            && !self.scopes.session_dep_capture_stack.is_empty()
        {
            self.mark_session_dep_capture_overflow();
        }
        if let Pattern::Record {
            name: None,
            fields: ref field_pats,
            ..
        } = pat.item
        {
            if self.infer_assign_try_module_use(field_pats, pat, expr)? {
                return Ok(());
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
            return self.infer_assign_single_sym(sym, ty_ann, pat, expr, eff, is_direct_root_stmt);
        }

        // Case 2: Compound pattern destructuring.
        self.infer_assign_compound_pat(pat, expr, eff)
    }

    #[inline(never)]
    fn infer_assign_try_module_use(
        &mut self,
        field_pats: &[(String, Spanned<Pattern<UniqueSymbol>>)],
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
    ) -> Result<bool, Syntax> {
        let Some(mod_exports) = self.lookup_module_exports(expr).cloned() else {
            return Ok(false);
        };
        for (field, sub_pat) in field_pats {
            match sub_pat.item {
                Pattern::Symbol(local_sym)
                    if !self.scopes.mutable_symbols.contains(&local_sym)
                        && mod_exports.schemes.contains_key(field) => {}
                _ => return Ok(false),
            }
        }
        let mod_path = Self::extract_module_path(&expr.item);
        let mt = &mod_exports.traits;
        if !self.scopes.session_dep_capture_stack.is_empty() {
            if let Some((root_sym, _)) = &mod_path {
                self.record_session_sym_ref(*root_sym);
            }
            let has_trait_or_constrained = !mt.traits.is_empty()
                || !mt.backing_traits.is_empty()
                || !mt.method_to_trait.is_empty()
                || !mt.impls.is_empty()
                || field_pats.iter().any(|(field, _)| {
                    mod_exports
                        .schemes
                        .get(field)
                        .is_some_and(|s| !s.trait_bounds.is_empty())
                });
            if has_trait_or_constrained {
                self.record_outer_user_module_use(&mod_exports);
                self.record_outer_user_module_path_use(expr);
            }
        }
        let mut explicit_imported_trait_names: HashSet<String> = HashSet::new();
        let mut imported_trait_names: HashSet<String> = HashSet::new();
        let mut imported_backing_trait_names: HashSet<String> = HashSet::new();
        for (field, sub_pat) in field_pats {
            if let Pattern::Symbol(local_sym) = sub_pat.item {
                let scheme = mod_exports.schemes[field].clone();
                let bound_trait_names: Vec<String> = scheme
                    .trait_bounds
                    .iter()
                    .map(|b| b.trait_name.clone())
                    .collect();
                self.record_session_ty_deps(&scheme.ty);
                if let Ty::EffectHandle { tag, .. } = self.prune_ty(&scheme.ty) {
                    let local_eff_name = self
                        .scopes
                        .symbol_names
                        .get(&local_sym)
                        .cloned()
                        .unwrap_or_else(|| field.clone());
                    self.insert_scoped_effect_tag_by_name(local_eff_name, tag);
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
                } else if let Some(&kind) = mod_exports.std_map_path_exports.get(field) {
                    self.scopes.std_map_path_fns.insert(local_sym, kind);
                }
                if let Some(tdef) = mt.traits.get(field) {
                    let local_trait_name = self
                        .scopes
                        .symbol_names
                        .get(&local_sym)
                        .cloned()
                        .unwrap_or_else(|| field.clone());
                    if explicit_imported_trait_names.insert(local_trait_name.clone()) {
                        imported_trait_names.insert(local_trait_name.clone());
                        self.import_trait_def_budgeted(
                            local_trait_name.clone(),
                            tdef,
                            &pat.span,
                        )?;
                    }
                    if self.local_decl_scope_depth() == 0 {
                        if let Some(frame) = self.scopes.local_imported_traits_stack.last_mut() {
                            frame.insert(local_trait_name.clone());
                        }
                        if let Some(sym_frame) =
                            self.scopes.local_imported_trait_syms_stack.last_mut()
                        {
                            sym_frame.insert(local_sym, local_trait_name.clone());
                        }
                    }
                    if tdef.name != local_trait_name
                        && imported_backing_trait_names.insert(tdef.name.clone())
                    {
                        self.import_backing_trait_def_budgeted(
                            tdef.name.clone(),
                            tdef,
                            &pat.span,
                        )?;
                    }
                }
                if let Some((tname, mname)) = mt.method_to_trait.get(field) {
                    if let Some(tdef) = mt.traits.get(tname).filter(|td| td.name == *tname) {
                        if imported_backing_trait_names.insert(tname.clone()) {
                            self.import_backing_trait_def_budgeted(
                                tdef.name.clone(),
                                tdef,
                                &pat.span,
                            )?;
                        }
                        if !self.traits.trait_defs.contains_key(tname)
                            && imported_trait_names.insert(tname.clone())
                        {
                            self.import_trait_def_budgeted(tdef.name.clone(), tdef, &pat.span)?;
                        }
                    } else if let Some(tdef) = mt.backing_traits.get(tname) {
                        if imported_backing_trait_names.insert(tname.clone()) {
                            self.import_backing_trait_def_budgeted(
                                tdef.name.clone(),
                                tdef,
                                &pat.span,
                            )?;
                        }
                    }
                    self.traits
                        .trait_method_syms
                        .insert(local_sym, (tname.clone(), mname.clone()));
                }
                for bname in &bound_trait_names {
                    if let Some(tdef) = mt.traits.get(bname).filter(|td| td.name == *bname) {
                        if imported_backing_trait_names.insert(bname.clone()) {
                            self.import_backing_trait_def_budgeted(
                                tdef.name.clone(),
                                tdef,
                                &pat.span,
                            )?;
                        }
                        if !self.traits.trait_defs.contains_key(bname)
                            && imported_trait_names.insert(bname.clone())
                        {
                            self.import_trait_def_budgeted(tdef.name.clone(), tdef, &pat.span)?;
                        }
                    } else if let Some(tdef) = mt.backing_traits.get(bname) {
                        if imported_backing_trait_names.insert(bname.clone()) {
                            self.import_backing_trait_def_budgeted(
                                tdef.name.clone(),
                                tdef,
                                &pat.span,
                            )?;
                        }
                    }
                }
                if let Some(sub_mod) = mod_exports.nested.get(field) {
                    let is_repl_env_root = mod_path.as_ref().is_some_and(|(root_sym, segs)| {
                        segs.is_empty()
                            && self
                                .scopes
                                .symbol_names
                                .get(root_sym)
                                .map(String::as_str)
                                == Some("__repl_env")
                    });
                    let bound_mod = if pat.span.source().is_builtin_std() || is_repl_env_root {
                        sub_mod.clone()
                    } else {
                        let parent_origin = self.oldest_module_path_origin(expr);
                        self.retag_user_module_origin(sub_mod.clone(), parent_origin)
                    };
                    self.register_live_module(local_sym, bound_mod);
                } else {
                    self.note_non_module_binding(local_sym);
                }
            }
        }
        // Import lexical `impl` dictionaries exported by the module,
        // deduplicating identical `(ModuleId, dict_field)` diamond origins
        // BEFORE cloning while debiting `resolve_type_budget`
        // and rejecting genuinely overlapping impls from distinct modules.
        for imp in &mt.impls {
            for tname in core::iter::once(&imp.trait_name)
                .chain(imp.constraints.iter().map(|(c, _, _)| c))
            {
                if let Some(tdef) = mt
                    .traits
                    .get(tname)
                    .filter(|td| td.name == *tname)
                    .or_else(|| mt.backing_traits.get(tname))
                {
                    if imported_backing_trait_names.insert(tname.clone()) {
                        self.import_backing_trait_def_budgeted(
                            tdef.name.clone(),
                            tdef,
                            &pat.span,
                        )?;
                    }
                }
            }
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
            let same_origin = self.traits.impl_defs.iter().any(|e| {
                e.trait_name == imp.trait_name
                    && if imp.origin.0 != crate::compiler::interface::ModuleId::LOCAL {
                        e.origin == imp.origin
                    } else {
                        e.origin.0 == crate::compiler::interface::ModuleId::LOCAL
                            && e.dict_field_name == imp.dict_field_name
                            && e.target_template == imp.target_template
                    }
            });
            if same_origin {
                if let Some(local_sym) = bound_local_sym {
                    if !self.traits.reexported_impls_stack.is_empty() {
                        let cost = Self::impl_def_clone_cost_capped(
                            imp,
                            self.limits.resolve_type_budget.saturating_add(1),
                        );
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            cost,
                            &pat.span,
                        )?;
                        if let Some(reexp) = self.traits.reexported_impls_stack.last_mut() {
                            reexp.push(super::ImplDef {
                                access: super::DictAccess::Local(local_sym),
                                ..imp.clone()
                            });
                        }
                    }
                }
                continue;
            }
            let access = if let Some(local_sym) = bound_local_sym {
                super::DictAccess::Local(local_sym)
            } else if let Some((root_sym, ref segs)) = mod_path {
                super::DictAccess::with_prefix(root_sym, segs, imp.dict_field_name.clone())
            } else {
                imp.access.clone()
            };
            let cost = Self::impl_def_clone_cost_capped(
                imp,
                self.limits.resolve_type_budget.saturating_add(1),
            );
            Self::debit_resolve_type_budget(
                &mut self.limits.resolve_type_budget,
                cost,
                &pat.span,
            )?;
            let imported_imp = super::ImplDef {
                access,
                ..imp.clone()
            };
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
                            imported_imp.trait_name, imported_imp.target_template
                        ),
                        &pat.span,
                    ));
                }
            }
            let imp_idx = self.traits.impl_defs.len();
            self.traits.impl_defs.push(imported_imp);
            if self.is_session_root_decl_scope() {
                self.traits.session_use_impl_indices.insert(imp_idx);
            }
        }
        for (qname, field_name, kind) in &mod_exports.internal_contracts {
            if let Some(local_sym) = field_pats.iter().find_map(|(fname, fpat)| {
                if fname == field_name {
                    match fpat.item {
                        Pattern::Symbol(sym) => Some(sym),
                        _ => None,
                    }
                } else {
                    None
                }
            }) {
                self.scopes
                    .contract_sym_to_qname
                    .insert(local_sym, (qname.clone(), *kind));
            }
        }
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
            let Some(access) = bound_local_sym.map(super::DictAccess::Local).or_else(|| {
                if field_pats.iter().any(|(fname, _)| fname == field_name) {
                    mod_path.as_ref().map(|(root_sym, segs)| {
                        super::DictAccess::with_prefix(*root_sym, segs, field_name.clone())
                    })
                } else {
                    None
                }
            }) else {
                continue;
            };
            let Some((exported_tdef, _)) = mt.types.get(cname) else {
                continue;
            };
            let matching_locals: Vec<(String, super::TypeDef)> = self
                .scopes
                .type_defs
                .iter()
                .filter(|(_, cur_tdef)| cur_tdef.qualified_name() == exported_tdef.qualified_name())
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
                    self.insert_scoped_type_def_rebind(local_tname, updated);
                }
            }
        }
        Ok(true)
    }

    fn record_session_mut_reassign_deps(&mut self, sym: UniqueSymbol, existing_ty: &Ty) {
        if self.scopes.session_dep_capture_stack.is_empty() {
            return;
        }
        self.record_session_sym_ref(sym);
        self.record_session_ty_deps(existing_ty);
        if let Some(checks) = self.scopes.mut_sym_contracts.get(&sym).cloned() {
            for (cname, access) in checks {
                if let Some(def) = self.scopes.canonical_type_defs.get(&cname) {
                    Self::record_session_canonical_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        def,
                    );
                } else {
                    match access {
                        super::DictAccess::Local(csym) => {
                            if let Some((qname, _)) =
                                self.scopes.contract_sym_to_qname.get(&csym)
                            {
                                let is_sealed = self
                                    .scopes
                                    .canonical_type_defs
                                    .get(qname)
                                    .is_some_and(super::type_def_is_sealed);
                                Self::record_session_canonical_dep_qname_on(
                                    &mut self.scopes.session_dep_capture_stack,
                                    qname,
                                    is_sealed,
                                );
                            }
                        }
                        super::DictAccess::ModulePath(root, _) => {
                            self.record_session_sym_ref(root);
                        }
                    }
                    if let Some(def) = self.scopes.type_defs.get(&cname) {
                        Self::record_session_dep_lookup_on(
                            &mut self.scopes.session_dep_capture_stack,
                            &cname,
                            def,
                        );
                    }
                }
            }
        }
    }

    #[inline(never)]
    fn infer_assign_mut_reassign(
        &mut self,
        sym: UniqueSymbol,
        existing: Scheme,
        ty_ann: Option<&Spanned<TypeExpr>>,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        self.record_session_mut_reassign_deps(sym, &existing.ty);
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
            if self.ty_needs_bidirectional(&existing.ty) || self.ty_needs_bidirectional(&rhs_ty) {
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
            self.traits
                .trait_plan
                .contract_assign_sites
                .insert(pat.span.key(), checks);
        }
        // Any reassignment invalidates prior static module/path metadata for `sym`.
        self.scopes.std_map_mod_syms.remove(&sym);
        self.scopes.std_map_path_fns.remove(&sym);
        if self.scopes.modules.remove(&sym).is_some() {
            self.scopes.dead_mod_syms.insert(sym, ());
        }
        Ok(())
    }

    #[inline(never)]
    fn infer_assign_try_mod_field_rebind(
        &mut self,
        sym: UniqueSymbol,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
    ) -> bool {
        if let SST::Base(Base::Field(rec, field)) = &expr.item {
            let std_map_kind = self.classify_std_map_path_field(rec, field);
            if let Some(kind) = std_map_kind {
                if matches!(kind, 1..=3) && !pat.span.source().is_builtin_std() {
                    return false;
                }
            }
            if let Some(mod_exports) = self.lookup_module_exports(rec).cloned() {
                if let Some(field_scheme) = mod_exports.schemes.get(field).cloned() {
                    if field_scheme.trait_bounds.is_empty() || pat.span.source().is_builtin_std() {
                        if pat.span.source().is_builtin_std() {
                            self.register_builtin_std_binding(
                                sym,
                                pat.span.source().path_str(),
                            );
                            if let Some(kind) = std_map_kind {
                                self.scopes.std_map_path_fns.insert(sym, kind);
                            }
                        } else if std_map_kind == Some(4) {
                            self.scopes.std_map_path_fns.insert(sym, 4);
                        }
                        if self.is_std_map_module_expr(expr) {
                            self.scopes.std_map_mod_syms.insert(sym);
                        }
                        if let Some((tname, mname)) = mod_exports.traits.method_to_trait.get(field)
                        {
                            self.traits
                                .trait_method_syms
                                .insert(sym, (tname.clone(), mname.clone()));
                        }
                        if !self.scopes.session_dep_capture_stack.is_empty() {
                            if let Some((root_sym, _)) = Self::extract_module_path(&rec.item) {
                                self.record_session_sym_ref(root_sym);
                            }
                            if mod_exports.traits.method_to_trait.contains_key(field)
                                || !field_scheme.trait_bounds.is_empty()
                            {
                                self.record_outer_user_module_use(&mod_exports);
                                self.record_outer_user_module_path_use(rec);
                            }
                            self.record_session_ty_deps(&field_scheme.ty);
                        }
                        if let Some(sub) = mod_exports.nested.get(field) {
                            let is_synthetic_std_unpack = pat.span.source().is_builtin_std()
                                || (self.is_repl_env_field_expr(expr) && field == "std");
                            let bound_sub = if is_synthetic_std_unpack {
                                sub.clone()
                            } else {
                                let parent_origin = self.oldest_module_path_origin(rec);
                                self.retag_user_module_origin(sub.clone(), parent_origin)
                            };
                            self.register_live_module(sym, bound_sub);
                        }
                        self.env_insert(sym, field_scheme);
                        return true;
                    }
                }
            }
        }
        false
    }

    #[inline(never)]
    fn infer_assign_single_sym_prepare<'a>(
        &mut self,
        sym: UniqueSymbol,
        is_mut: bool,
        ty_ann: Option<&'a Spanned<TypeExpr>>,
        expr: &Spanned<SST>,
    ) -> Result<Box<SingleSymAssignPrep<'a>>, Syntax> {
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
                let (t, bounds, explicit_has_vars) = match self.resolve_maybe_constrained_type(ann)
                {
                    Ok(v) => v,
                    Err(err) => {
                        self.pop_ann_scope();
                        if non_exp {
                            self.arena.level -= 1;
                        }
                        return Err(err);
                    }
                };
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
                .lookup_trait_def_any(&bound.trait_name)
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
            let boxed_v = self.box_mono_ty(v.clone());
            self.env_insert(sym, Scheme::mono(boxed_v));
            Some(v)
        } else {
            None
        };

        let bidirectional_target: Option<(Ty, &'a Spanned<TypeExpr>)> =
            ann_spec.as_ref().and_then(|(t, ann)| {
                let needs = self.ty_needs_bidirectional(t)
                    || (matches!(self.prune_ty(t), Ty::Int | Ty::Bool | Ty::String)
                        && matches!(
                            &expr.item,
                            SST::Base(
                                Base::Block(_) | Base::If(..) | Base::Match(..) | Base::List(_)
                            ) | SST::ScopedHandle(_)
                                | SST::ScopedRestart(_)
                        ));
                needs.then(|| (t.clone(), *ann))
            });

        Ok(Box::new(SingleSymAssignPrep {
            is_mut,
            non_exp,
            assign_contract_checks,
            ann_spec,
            ann_record_snapshots,
            prev_givens_len,
            explicit_bounds_with_syms,
            placeholder,
            bidirectional_target,
        }))
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_assign_single_sym_finish(
        &mut self,
        sym: UniqueSymbol,
        ty_ann: Option<&Spanned<TypeExpr>>,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
        prep: Box<SingleSymAssignPrep<'_>>,
        rhs_ty: Ty,
        mod_exports_out: Option<Arc<super::ModuleExports>>,
    ) -> Result<(), Syntax> {
        let SingleSymAssignPrep {
            is_mut,
            non_exp,
            assign_contract_checks,
            ann_spec,
            ann_record_snapshots,
            prev_givens_len,
            explicit_bounds_with_syms,
            placeholder,
            bidirectional_target,
        } = *prep;

        let (mut rhs_wanted, rhs_smartmatches, rhs_tuple_indices) = self.pop_wanted_frame();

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
                self.traits
                    .trait_plan
                    .contract_assign_sites
                    .insert(pat.span.key(), assign_contract_checks.clone());
                if is_mut {
                    self.scopes
                        .mut_sym_contracts
                        .insert(sym, assign_contract_checks);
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

        let mut pending_tuple_indices = match self.drain_resolved_tuple_indices(rhs_tuple_indices) {
            Ok(pending) => pending,
            Err(err) => {
                self.traits.given_dicts.truncate(prev_givens_len);
                if non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }
        };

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

        pending_tuple_indices = match self.drain_resolved_tuple_indices(pending_tuple_indices) {
            Ok(pending) => pending,
            Err(err) => {
                self.traits.given_dicts.truncate(prev_givens_len);
                if non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }
        };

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
                            if !self.resolve_concrete_smartmatch_into_wanted(
                                &sm,
                                Some(&mut rhs_wanted),
                                true,
                            )? {
                                if ty_ann.is_some()
                                    && matches!(pruned_lhs, Ty::Var(lid) if self.is_ty_var_above_level(lid, outer_level) && self.ty_mentions_var(&final_ty, lid))
                                {
                                    if let Some((_, has_eff)) = self.accepts_trait_arity_and_eff() {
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
                        if !self.is_ty_var_above_level(rhs_id, outer_level) {
                            bubble_up.push(sm);
                            continue;
                        }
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
                                if let Some((_, has_eff)) = self.accepts_trait_arity_and_eff() {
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
                let to_bubble =
                    self.drain_resolved_smartmatches(bubble_up, &mut rhs_wanted, true)?;
                if !to_bubble.is_empty()
                    && self.traits.smartmatch_stack.len() == 1
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
                }
                for sm in to_bubble {
                    self.clamp_levels(&sm.lhs_ty, outer_level, &sm.span)?;
                    self.clamp_levels(&sm.rhs_ty, outer_level, &sm.span)?;
                    let (_, tail) = self.flatten_effect_row(&sm.eff);
                    if let Some(rv) = tail {
                        self.lower_row_var_level(rv, outer_level);
                    }
                    self.push_deferred_smartmatch(sm);
                }
                let remaining_ti = self.drain_resolved_tuple_indices(pending_tuple_indices)?;
                for ti in remaining_ti {
                    if ty_ann.is_some()
                        && matches!(
                            self.prune_ty(&ti.target_ty),
                            Ty::Var(tid)
                                if self.is_ty_var_above_level(tid, outer_level)
                                    && self.ty_mentions_var(&final_ty, tid)
                        )
                    {
                        return Err(Syntax::error(
                            &format!(
                                "Tuple index `.{0}` cannot be applied to polymorphic type parameter in annotated signature; annotate the parameter as a tuple (e.g. `(a, b)`) or destructure with `(a, b)`",
                                ti.index
                            ),
                            &ti.span,
                        ));
                    }
                    if self.traits.tuple_index_stack.len() == 1
                        && !self.scopes.session_dep_capture_stack.is_empty()
                    {
                        self.mark_session_dep_capture_overflow();
                    }
                    self.clamp_levels(&ti.target_ty, outer_level, &ti.span)?;
                    self.clamp_levels(&ti.elem_ty, outer_level, &ti.span)?;
                    self.push_deferred_tuple_index_entry(ti);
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
            if !scheme.trait_bounds.is_empty() {
                let has_unpersisted_bound = scheme.trait_bounds.iter().any(|b| {
                    if let Some(td) = self.lookup_trait_def_any(&b.trait_name) {
                        td.is_unpersisted_session_trait()
                    } else if b.trait_name == "Accepts" {
                        let has_given = self
                            .traits
                            .given_dicts
                            .iter()
                            .any(|g| g.trait_name == "Accepts");
                        let has_persisted_impl =
                            self.traits.impl_defs.iter().enumerate().any(|(idx, imp)| {
                                imp.trait_name == "Accepts"
                                    && self.is_persisted_session_impl(idx, imp)
                            });
                        !has_given && !has_persisted_impl
                    } else {
                        false
                    }
                });
                if has_unpersisted_bound {
                    self.traits.session_tainted_constrained_syms.insert(sym);
                }
            }
            // Sync any escape-sink type/row vars newly marked while solving or
            // deferring `rhs_wanted` so persisted schemes (`ModuleInterface` /
            // `Session`) carry them.
            if !self.effects.escape_sink_ty_vars.is_empty() {
                let existing: HashSet<TyVarId> =
                    scheme.escape_sink_ty_vars.iter().copied().collect();
                for &(tv, _) in &scheme.ty_vars {
                    if !existing.contains(&tv)
                        && self.effects.escape_sink_ty_vars.contains_key(&tv)
                    {
                        scheme.escape_sink_ty_vars.push(tv);
                    }
                }
            }
            if !self.effects.escape_sink_row_vars.is_empty() {
                let existing: HashSet<RowVarId> =
                    scheme.escape_sink_row_vars.iter().copied().collect();
                for &rv in &scheme.row_vars {
                    if !existing.contains(&rv)
                        && self.effects.escape_sink_row_vars.contains_key(&rv)
                    {
                        scheme.escape_sink_row_vars.push(rv);
                    }
                }
            }
            self.env_insert(sym, scheme);
        } else {
            let stored_ty = if is_mut && ty_ann.is_none() && !self.is_repl_env_field_expr(expr) {
                self.open_covariant_closed_effects(final_ty)
            } else {
                final_ty
            };
            let clamp_res = (|| -> Result<(), Syntax> {
                self.clamp_levels(&stored_ty, self.arena.level, &pat.span)?;
                if !pending_smartmatches.is_empty()
                    && self.traits.smartmatch_stack.len() == 1
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
                }
                for sm in pending_smartmatches {
                    self.clamp_levels(&sm.lhs_ty, self.arena.level, &sm.span)?;
                    self.clamp_levels(&sm.rhs_ty, self.arena.level, &sm.span)?;
                    let (_, tail) = self.flatten_effect_row(&sm.eff);
                    if let Some(rv) = tail {
                        self.lower_row_var_level(rv, self.arena.level);
                    }
                    self.push_deferred_smartmatch(sm);
                }
                if !pending_tuple_indices.is_empty()
                    && self.traits.tuple_index_stack.len() == 1
                    && !self.scopes.session_dep_capture_stack.is_empty()
                {
                    self.mark_session_dep_capture_overflow();
                }
                for ti in pending_tuple_indices {
                    self.clamp_levels(&ti.target_ty, self.arena.level, &ti.span)?;
                    self.clamp_levels(&ti.elem_ty, self.arena.level, &ti.span)?;
                    self.push_deferred_tuple_index_entry(ti);
                }
                Ok(())
            })();
            if let Err(err) = clamp_res {
                self.traits.given_dicts.truncate(prev_givens_len);
                return Err(err);
            }
            let res = self.resolve_wanted_for_scope(rhs_wanted, None, &[], &[], None, false);
            self.traits.given_dicts.truncate(prev_givens_len);
            let _ = res?;
            let boxed_ty = self.box_mono_ty(stored_ty);
            self.env_insert(sym, Scheme::mono(boxed_ty));
        }

        if pat.span.source().is_builtin_std() {
            self.register_builtin_std_binding(sym, pat.span.source().path_str());
        }
        if !is_mut && ty_ann.is_none() && self.is_std_map_module_expr(expr) {
            self.scopes.std_map_mod_syms.insert(sym);
        }
        if ty_ann.is_none() {
            if let Some(exports) = mod_exports_out {
                if !is_mut || !exports.has_std_map_path_in_subtree {
                    let is_synthetic_std_unpack = pat.span.source().is_builtin_std()
                        || (self.is_repl_env_field_expr(expr)
                            && matches!(
                                &expr.item,
                                SST::Base(Base::Field(_, f)) if f == "std"
                            ));
                    let exports = if is_synthetic_std_unpack
                        || matches!(&expr.item, SST::ScopedModule(_))
                    {
                        exports
                    } else {
                        let parent_origin = self.oldest_module_path_origin(expr);
                        self.retag_user_module_origin(exports, parent_origin)
                    };
                    if exports.has_contracts_in_subtree {
                        let mut seen_mods: HashSet<usize> = HashSet::new();
                        self.rebind_module_contracts_recursive(
                            sym,
                            &[],
                            &exports,
                            &mut seen_mods,
                            &pat.span,
                        )?;
                    }
                    self.register_live_module(sym, exports);
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn infer_assign_single_sym(
        &mut self,
        sym: UniqueSymbol,
        ty_ann: Option<&Spanned<TypeExpr>>,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
        is_direct_root_stmt: bool,
    ) -> Result<(), Syntax> {
        // Re-assignment of an existing `mut` variable (`x := expr`).
        if let Some(existing) = self.scopes.env.get(&sym).cloned() {
            return self.infer_assign_mut_reassign(sym, existing, ty_ann, pat, expr, eff);
        }

        let is_mut = self.scopes.mutable_symbols.contains(&sym);
        if !is_mut && ty_ann.is_none() && self.infer_assign_try_mod_field_rebind(sym, pat, expr) {
            return Ok(());
        }

        let capture_constrained = is_direct_root_stmt
            && self.is_session_root_level()
            && !is_mut
            && !self.is_repl_env_field_expr(expr)
            && !matches!(&expr.item, SST::ScopedModule(_))
            && is_non_expansive(expr, &self.scopes.mutable_symbols);
        if capture_constrained {
            self.push_session_dep_capture(None, None);
        }
        let res = self.infer_assign_single_sym_body(sym, is_mut, ty_ann, pat, expr, eff);
        if capture_constrained {
            if let Some(frame) = self.pop_session_dep_capture() {
                if res.is_ok() && self.traits.trait_plan.fn_dict_params.contains_key(&sym) {
                    self.scopes
                        .session_constrained_fn_deps
                        .insert(sym, frame.into_captured());
                }
            }
        }
        res
    }

    #[inline(never)]
    fn infer_assign_single_sym_body(
        &mut self,
        sym: UniqueSymbol,
        is_mut: bool,
        ty_ann: Option<&Spanned<TypeExpr>>,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let prep = self.infer_assign_single_sym_prepare(sym, is_mut, ty_ann, expr)?;

        // Track static module polymorphic export schemes and trait exports when `m = mod { ... }`.
        let infer_rhs_res: Result<(Ty, Option<Arc<super::ModuleExports>>), Syntax> =
            if let Some((target_ann, ann)) = prep.bidirectional_target.as_ref() {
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
                let allow_mod_exports = |exports: &super::ModuleExports| {
                    ty_ann.is_none() && (!is_mut || !exports.has_std_map_path_in_subtree)
                };
                match &expr.item {
                    SST::ScopedModule(sm) => self
                        .infer_module_detailed(sm, eff, true)
                        .map(|(ty, exports)| (ty, allow_mod_exports(&exports).then_some(exports))),
                    SST::Base(Base::Symbol(_)) | SST::Base(Base::Field(_, _)) => {
                        let existing_mod = self
                            .lookup_module_exports(expr)
                            .filter(|e| allow_mod_exports(e))
                            .cloned();
                        self.infer(expr, eff).map(|ty| (ty, existing_mod))
                    }
                    _ => self.infer(expr, eff).map(|ty| (ty, None)),
                }
            };
        self.pop_ann_scope();

        let (rhs_ty, mod_exports_out) = match infer_rhs_res {
            Ok(v) => v,
            Err(err) => {
                self.traits.given_dicts.truncate(prep.prev_givens_len);
                let _ = self.pop_wanted_frame();
                if prep.non_exp {
                    self.arena.level -= 1;
                }
                return Err(err);
            }
        };

        self.infer_assign_single_sym_finish(sym, ty_ann, pat, expr, eff, prep, rhs_ty, mod_exports_out)
    }

    #[inline(never)]
    fn infer_assign_compound_pat(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let non_exp = is_non_expansive(expr, &self.scopes.mutable_symbols)
            && !pattern_has_mut(&pat.item, &self.scopes.mutable_symbols);
        let prev_constraint_id = self.traits.next_constraint_id;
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
            self.drain_active_tuple_indices(&pat.span)?;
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
            self.clamp_wanted_from(prev_constraint_id, &pat.span)?;
            for (sym, ty) in bound {
                let scheme = self.generalize_checked(&ty, &pat.span)?;
                self.env_insert(sym, scheme);
            }
        } else {
            for (sym, ty) in bound {
                self.clamp_levels(&ty, self.arena.level, &pat.span)?;
                if let Some(existing) = self.scopes.env.get(&sym).cloned() {
                    self.record_session_mut_reassign_deps(sym, &existing.ty);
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
                    // Any reassignment invalidates prior static module/path metadata for `sym`.
                    self.scopes.std_map_mod_syms.remove(&sym);
                    self.scopes.std_map_path_fns.remove(&sym);
                    if self.scopes.modules.remove(&sym).is_some() {
                        self.scopes.dead_mod_syms.insert(sym, ());
                    }
                } else {
                    let stored = if self.scopes.mutable_symbols.contains(&sym)
                        && !pattern_sym_has_ann(&pat.item, sym)
                    {
                        self.open_covariant_closed_effects(ty)
                    } else {
                        ty
                    };
                    let boxed_ty = self.box_mono_ty(stored);
                    self.env_insert(sym, Scheme::mono(boxed_ty));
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
            let boxed_ty = self.box_mono_ty(ty);
            self.scopes.env.insert(sym, Scheme::mono(boxed_ty));
        }

        let body_eff = self.fresh_effect_row();
        if let Err(err) = self.attach_pattern_typed_contracts(&sl.arg, &body_eff) {
            self.pop_ann_scope();
            return Err(err);
        }
        let ret_ty = self.with_decl_scope_and_effects_ty_extra(
            &body_eff,
            &[&arg_ty],
            &[],
            &sl.body.span,
            |u| u.infer(&sl.body, &body_eff),
        );
        self.pop_ann_scope();
        let ret_ty = ret_ty?;

        Ok(Ty::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            effect: body_eff,
        })
    }



    fn dict_access_is_dead_or_local(&self, access: &super::DictAccess) -> bool {
        match access {
            super::DictAccess::Local(_) => true,
            super::DictAccess::ModulePath(sym, _) => self.scopes.dead_mod_syms.contains_key(sym),
        }
    }

    fn canonical_contract_needs_rebind(&self, tdef: &super::TypeDef) -> bool {
        match tdef {
            super::TypeDef::Contract { check_access, .. } => {
                self.dict_access_is_dead_or_local(check_access)
            }
            super::TypeDef::Record(super::RecordDef {
                contract: Some((check_access, _)),
                ..
            }) => self.dict_access_is_dead_or_local(check_access),
            _ => false,
        }
    }

    fn set_contract_access(
        tdef: &mut super::TypeDef,
        access: super::DictAccess,
        field_name: &str,
    ) -> bool {
        match tdef {
            super::TypeDef::Contract {
                check_access,
                check_field_name,
                ..
            } => {
                *check_access = access;
                *check_field_name = field_name.to_string();
                true
            }
            super::TypeDef::Record(rec) => {
                if let Some((ref mut check_access, ref mut check_field_name)) = rec.contract {
                    *check_access = access;
                    *check_field_name = field_name.to_string();
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn rebind_module_contracts_recursive(
        &mut self,
        root_sym: UniqueSymbol,
        prefix: &[String],
        exports: &Arc<super::ModuleExports>,
        seen: &mut HashSet<usize>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if !exports.has_contracts_in_subtree {
            return Ok(());
        }
        let ptr = exports.data_ptr();
        if !seen.insert(ptr) {
            return Ok(());
        }
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
        if prefix.len() > 128 || self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Module contract rebinding exceeded complexity limit (possible exponential nested module re-export DAG)",
                span,
            ));
        }
        // Rebind EVERY contract owned or forwarded by this module (including
        // `@pub`, private, and private-submodule contracts) directly in
        // `canonical_type_defs` whenever its current `DictAccess` is local or
        // points through an already-exited inner module symbol.
        for (qname, field_name, _kind) in &exports.internal_contracts {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Module contract rebinding exceeded complexity limit (possible exponential nested module re-export DAG)",
                    span,
                ));
            }
            let rebind_cost = self
                .scopes
                .canonical_type_defs
                .get(qname)
                .filter(|cur| self.canonical_contract_needs_rebind(cur))
                .map(|cur| {
                    Self::type_def_clone_cost_capped(
                        cur,
                        self.limits.resolve_type_budget.saturating_add(1),
                    )
                });
            if let Some(cost) = rebind_cost {
                Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, cost, span)?;
                if let Some(mut updated) = self.scopes.canonical_type_defs.get(qname).cloned() {
                    let access =
                        super::DictAccess::with_prefix(root_sym, prefix, field_name.clone());
                    if Self::set_contract_access(&mut updated, access, field_name) {
                        self.insert_scoped_canonical_type_def(qname.clone(), updated);
                    }
                }
            }
        }
        for (cname, (field_name, _kind)) in &exports.traits.contracts {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
            if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Module contract rebinding exceeded complexity limit (possible exponential nested module re-export DAG)",
                    span,
                ));
            }
            let Some((exported_tdef, _)) = exports.traits.types.get(cname) else {
                continue;
            };
            let access = super::DictAccess::with_prefix(root_sym, prefix, field_name.clone());
            let qname = exported_tdef.qualified_name().to_string();
            let canon_cost = self
                .scopes
                .canonical_type_defs
                .get(&qname)
                .filter(|cur| self.canonical_contract_needs_rebind(cur))
                .map(|cur| {
                    Self::type_def_clone_cost_capped(
                        cur,
                        self.limits.resolve_type_budget.saturating_add(1),
                    )
                });
            if let Some(cost) = canon_cost {
                Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, cost, span)?;
                if let Some(mut updated) = self.scopes.canonical_type_defs.get(&qname).cloned() {
                    if Self::set_contract_access(&mut updated, access.clone(), field_name) {
                        self.insert_scoped_canonical_type_def(qname.clone(), updated);
                    }
                }
            }
            // Skip cloning/re-inserting `type_defs[cname]` when it already holds a live
            // contract path, and debit `resolve_type_budget` before every clone.
            enum TypeDefRebindSource {
                FromScope(usize),
                FromExport(usize),
            }
            let rebind_src = match self.scopes.type_defs.get(cname) {
                Some(cur_tdef) if cur_tdef.qualified_name() == exported_tdef.qualified_name() => {
                    if !self.canonical_contract_needs_rebind(cur_tdef) {
                        continue;
                    }
                    TypeDefRebindSource::FromScope(Self::type_def_clone_cost_capped(
                        cur_tdef,
                        self.limits.resolve_type_budget.saturating_add(1),
                    ))
                }
                Some(_) => continue,
                None if exports.expose_types_to_outer => {
                    TypeDefRebindSource::FromExport(Self::type_def_clone_cost_capped(
                        exported_tdef,
                        self.limits.resolve_type_budget.saturating_add(1),
                    ))
                }
                None => continue,
            };
            let is_from_export = matches!(rebind_src, TypeDefRebindSource::FromExport(_));
            let mut updated = match rebind_src {
                TypeDefRebindSource::FromScope(cost) => {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        cost,
                        span,
                    )?;
                    self.scopes.type_defs.get(cname).cloned().unwrap()
                }
                TypeDefRebindSource::FromExport(cost) => {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        cost,
                        span,
                    )?;
                    exported_tdef.clone()
                }
            };
            if Self::set_contract_access(&mut updated, access, field_name) {
                if is_from_export {
                    self.insert_scoped_type_def(cname.clone(), updated);
                } else {
                    self.insert_scoped_type_def_rebind(cname.clone(), updated);
                }
            }
        }
        for (sub_name, sub_exports) in &exports.nested {
            if !sub_exports.has_contracts_in_subtree {
                continue;
            }
            let mut sub_prefix = prefix.to_vec();
            sub_prefix.push(sub_name.clone());
            self.rebind_module_contracts_recursive(root_sym, &sub_prefix, sub_exports, seen, span)?;
        }
        Ok(())
    }

    pub(super) fn infer_module(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
    ) -> Result<Ty, Syntax> {
        let (ty, _) = self.infer_module_detailed(sm, eff, true)?;
        Ok(ty)
    }

    fn seal_type_def_in_place(tdef: &mut super::TypeDef) -> bool {
        match tdef {
            super::TypeDef::Adt(adt) if adt.is_opaque && !adt.sealed => {
                adt.sealed = true;
                true
            }
            super::TypeDef::Record(rec) if rec.is_opaque && !rec.sealed => {
                rec.sealed = true;
                true
            }
            _ => false,
        }
    }

    #[inline(never)]
    pub(super) fn infer_module_detailed(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
        build_record_ty: bool,
    ) -> Result<(Ty, Arc<super::ModuleExports>), Syntax> {
        let is_builtin_std = sm.body.span.source().is_builtin_std();
        for &local_sym in sm.scope.locals.as_slice() {
            self.scopes.dead_mod_syms.remove(&local_sym);
        }
        let prev_impls_len = self.traits.impl_defs.len();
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
        let mod_undo_len = self.scopes.decl_undo_stack.len();
        self.scopes.local_declared_types_stack.push(Vec::new());
        self.scopes.local_declared_traits_stack.push(HashSet::new());
        self.scopes.local_imported_traits_stack.push(HashSet::new());
        self.scopes
            .local_imported_trait_syms_stack
            .push(HashMap::new());
        self.traits.reexported_impls_stack.push(Vec::new());
        self.push_wanted_frame();
        let prev_root = core::mem::replace(&mut self.effects.in_root_block, true);
        let pre_mod_mut_len = self.scopes.live_mut_syms.len();
        let pre_mod_live_mod_len = self.scopes.live_mod_syms.len();
        let base_decl_depth = self.scopes.decl_scope_depth;
        self.scopes.module_decl_base_stack.push(base_decl_depth);
        if !is_builtin_std {
            self.push_effect_scope();
        }
        let body_res = self.infer(&sm.body, eff);
        self.effects.in_root_block = prev_root;
        if let Some(prev) = prev_provenance {
            self.scopes.module_provenance_prefix = prev;
        }
        self.infer_module_detailed_finish(
            sm,
            eff,
            build_record_ty,
            is_builtin_std,
            prev_impls_len,
            ty_vars_before,
            mod_undo_len,
            pre_mod_mut_len,
            pre_mod_live_mod_len,
            body_res,
        )
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn infer_module_detailed_finish(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: &EffectRow,
        build_record_ty: bool,
        is_builtin_std: bool,
        prev_impls_len: usize,
        ty_vars_before: usize,
        mod_undo_len: usize,
        pre_mod_mut_len: usize,
        pre_mod_live_mod_len: usize,
        body_res: Result<Ty, Syntax>,
    ) -> Result<(Ty, Arc<super::ModuleExports>), Syntax> {
        let (mut mod_wanted, mod_smartmatches, mod_tuple_indices) = self.pop_wanted_frame();
        let local_declared_types = self.scopes.local_declared_types_stack.pop().unwrap_or_default();
        let local_declared_traits = self
            .scopes
            .local_declared_traits_stack
            .pop()
            .unwrap_or_default();
        let local_imported_traits = self
            .scopes
            .local_imported_traits_stack
            .pop()
            .unwrap_or_default();
        let local_imported_trait_syms = self
            .scopes
            .local_imported_trait_syms_stack
            .pop()
            .unwrap_or_default();
        let reexported_impls = self
            .traits
            .reexported_impls_stack
            .pop()
            .unwrap_or_default();
        if let Err(err) = body_res {
            if !is_builtin_std {
                let _ = self.pop_effect_scope();
                self.maybe_clear_effect_mut_logs();
            }
            self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
            self.retire_live_mod_syms_from(pre_mod_live_mod_len);
            self.scopes.module_decl_base_stack.pop();
            self.truncate_impl_defs(prev_impls_len);
            self.replay_decl_undo_to(mod_undo_len);
            return Err(err);
        }
        let mod_sm_res: Result<(), Syntax> = (|| {
            let mut pending_ti = self.drain_resolved_tuple_indices(mod_tuple_indices)?;
            let pending = self.drain_resolved_smartmatches(mod_smartmatches, &mut mod_wanted, false)?;
            pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
            for sm in pending {
                let references_outer = self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before)
                    || self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before);
                if references_outer && !self.traits.smartmatch_stack.is_empty() {
                    if self.traits.smartmatch_stack.len() == 1
                        && !self.scopes.session_dep_capture_stack.is_empty()
                    {
                        self.mark_session_dep_capture_overflow();
                    }
                    self.push_deferred_smartmatch(sm);
                } else {
                    self.clear_smartmatch_site(sm.span.key());
                    let w_lt = self.widen_singleton_or_refinement(&sm.lhs_ty);
                    let w_rt = self.widen_singleton_or_refinement(&sm.rhs_ty);
                    self.unify(&w_lt, &w_rt, &sm.span)?;
                }
            }
            pending_ti = self.drain_resolved_tuple_indices(pending_ti)?;
            let mut unresolved_local_ti = Vec::new();
            for ti in pending_ti {
                let references_outer = self.ty_has_var_below_idx(&ti.target_ty, ty_vars_before)
                    || self.ty_has_var_below_idx(&ti.elem_ty, ty_vars_before);
                if references_outer && !self.traits.tuple_index_stack.is_empty() {
                    if self.traits.tuple_index_stack.len() == 1
                        && !self.scopes.session_dep_capture_stack.is_empty()
                    {
                        self.mark_session_dep_capture_overflow();
                    }
                    self.push_deferred_tuple_index_entry(ti);
                } else {
                    unresolved_local_ti.push(ti);
                }
            }
            self.finalize_unresolved_tuple_indices(&unresolved_local_ti)?;
            Ok(())
        })();
        if let Err(err) = mod_sm_res {
            if !is_builtin_std {
                let _ = self.pop_effect_scope();
                self.maybe_clear_effect_mut_logs();
            }
            self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
            self.retire_live_mod_syms_from(pre_mod_live_mod_len);
            self.scopes.module_decl_base_stack.pop();
            self.truncate_impl_defs(prev_impls_len);
            self.replay_decl_undo_to(mod_undo_len);
            return Err(err);
        }
        if let Err(err) = self.resolve_wanted_for_scope(mod_wanted, None, &[], &[], None, false) {
            if !is_builtin_std {
                let _ = self.pop_effect_scope();
                self.maybe_clear_effect_mut_logs();
            }
            self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
            self.retire_live_mod_syms_from(pre_mod_live_mod_len);
            self.scopes.module_decl_base_stack.pop();
            self.truncate_impl_defs(prev_impls_len);
            self.replay_decl_undo_to(mod_undo_len);
            return Err(err);
        }
        let mod_effect_frame = if !is_builtin_std {
            Some(self.pop_effect_scope())
        } else {
            None
        };

        // Meter module exit work against `MAX_UNIFY_STEPS` before extracting exports.
        let mod_exit_cost = 1usize
            .saturating_add(sm.exports.len())
            .saturating_add(local_declared_types.len())
            .saturating_add(local_declared_traits.len())
            .saturating_add(local_imported_traits.len());
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(mod_exit_cost);
        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            self.maybe_clear_effect_mut_logs();
            self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
            self.retire_live_mod_syms_from(pre_mod_live_mod_len);
            self.scopes.module_decl_base_stack.pop();
            self.truncate_impl_defs(prev_impls_len);
            self.replay_decl_undo_to(mod_undo_len);
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (module exports too large)",
                &sm.body.span,
            ));
        }

        // Instantiate exported value schemes before modifying or unwinding
        // declaration tables so any instantiation error restores all six
        // declaration tables (including `canonical_type_defs`) in O(mutations).
        let mut mod_traits = super::ModuleTraitExports::default();
        let mut record_fields = BTreeMap::new();
        let mut export_schemes = HashMap::new();
        let mut nested_modules = HashMap::new();
        let mut std_map_path_exports = HashMap::new();
        let is_std_map_mod = is_builtin_std
            && matches!(sm.body.span.source().path_str(), "<std.map>" | "<std>")
            && sm.exports.iter().any(|(n, _)| n == "map-get-in");
        let has_path_exports = sm.exports.iter().any(|(name, unique)| {
            let kind = self
                .scopes
                .std_map_path_fns
                .get(unique)
                .copied()
                .or_else(|| {
                    if is_std_map_mod {
                        Self::std_map_path_fn_kind(name)
                    } else {
                        None
                    }
                });
            matches!(kind, Some(1..=3))
        });

        for (name, unique) in &sm.exports {
            let scheme = self
                .scopes
                .env
                .get(unique)
                .cloned()
                .unwrap_or_else(|| Scheme::mono(self.fresh_ty_var(VarKind::Any)));
            let std_map_kind = self
                .scopes
                .std_map_path_fns
                .get(unique)
                .copied()
                .or_else(|| {
                    if is_std_map_mod {
                        Self::std_map_path_fn_kind(name)
                    } else {
                        None
                    }
                });
            if let Some(kind) = std_map_kind {
                std_map_path_exports.insert(name.clone(), kind);
            }
            // Modules exporting nested-path combinators (kinds 1..=3) receive
            // the opaque nominal type `__StdMapPathModule` instead of a
            // structural `Ty::Record` so passing `std.map` or a re-exporting
            // module through structural record operations (`record-merge`,
            // `record-to-map`, `{ ..m }`, destructuring, or polymorphic
            // projection) is rejected statically while direct module-qualified
            // calls and `use` imports still resolve via `export_schemes` and
            // `std_map_path_exports`.
            if build_record_ty && !has_path_exports {
                let field_ty = match self.instantiate(&scheme, &sm.body.span) {
                    Ok(ty) => ty,
                    Err(err) => {
                        self.maybe_clear_effect_mut_logs();
                        self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
                        self.retire_live_mod_syms_from(pre_mod_live_mod_len);
                        self.scopes.module_decl_base_stack.pop();
                        self.truncate_impl_defs(prev_impls_len);
                        self.replay_decl_undo_to(mod_undo_len);
                        return Err(err);
                    }
                };
                record_fields.insert(name.clone(), field_ty);
            }
            export_schemes.insert(name.clone(), scheme);
            if let Some((tname, mname)) = self.traits.trait_method_syms.get(unique) {
                mod_traits
                    .method_to_trait
                    .insert(name.clone(), (tname.clone(), mname.clone()));
            }
            if let Some(sub) = self.scopes.modules.get(unique).cloned() {
                let bound_sub = if is_builtin_std {
                    sub
                } else {
                    self.retag_user_module_origin(sub, None)
                };
                nested_modules.insert(name.clone(), bound_sub);
            }
        }

        // Seal EVERY `opaque` type declared inside this module by canonical
        // `qualified_name` (even when its bare name was later shadowed by
        // another `type`/`record` declaration or `use` import), and also seal
        // any matching bare `type_defs` binding so exported types carry the
        // sealed copy.
        let mut any_sealed = false;
        for (tname, qname) in &local_declared_types {
            if let Some(cdef) = self.scopes.canonical_type_defs.get_mut(qname) {
                if Self::seal_type_def_in_place(cdef) {
                    any_sealed = true;
                }
            }
            if let Some(tdef) = self.scopes.type_defs.get_mut(tname) {
                if tdef.qualified_name() == qname {
                    if Self::seal_type_def_in_place(tdef) {
                        any_sealed = true;
                    }
                    if sm.type_exports.is_none() {
                        match tdef {
                            super::TypeDef::Contract {
                                check_field_name,
                                kind,
                                ..
                            } => {
                                mod_traits
                                    .contracts
                                    .insert(tname.clone(), (check_field_name.clone(), *kind));
                            }
                            super::TypeDef::Record(rec) => {
                                if let Some((_, ref check_field_name)) = rec.contract {
                                    mod_traits.contracts.insert(
                                        tname.clone(),
                                        (check_field_name.clone(), super::ContractKind::Fn),
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        if any_sealed {
            self.bump_variance_epoch();
        }

        // Classify module-body mutations strictly from `decl_undo_stack[mod_undo_len..]`
        // in O(mutations) with zero whole-table cloning.
        let mut new_effect_alias_names: Vec<String> = Vec::new();
        let mut seen_effect_alias_names: HashSet<String> = HashSet::new();
        let mut mod_declared_type_names: HashSet<String> = local_declared_types
            .iter()
            .map(|(tname, _)| tname.clone())
            .collect();
        let mut mod_declared_trait_names: HashSet<String> = local_declared_traits.clone();
        mod_declared_trait_names.extend(local_imported_traits.iter().cloned());
        let mut canonical_is_new: HashMap<String, bool> = HashMap::new();
        for rec in self.scopes.decl_undo_stack.get(mod_undo_len..).unwrap_or(&[]) {
            match &rec.entry {
                super::DeclUndoEntry::EffectAlias(name, prev) => {
                    if seen_effect_alias_names.insert(name.clone()) && prev.is_none() {
                        new_effect_alias_names.push(name.clone());
                    }
                }
                super::DeclUndoEntry::TypeDef(name, _) => {
                    mod_declared_type_names.insert(name.clone());
                }
                super::DeclUndoEntry::CanonicalTypeDef(qname, prev) => {
                    canonical_is_new
                        .entry(qname.clone())
                        .or_insert_with(|| prev.is_none());
                }
                _ => {}
            }
        }

        let exported_sym_to_name: HashMap<UniqueSymbol, &str> = sm
            .exports
            .iter()
            .map(|(n, sym)| (*sym, n.as_str()))
            .collect();
        // Collect every hidden runtime contract checker hosted on this module's
        // runtime record (both locally declared public/private contracts and
        // contracts transitively imported via `use` from submodules) without
        // exposing private contract type names in `mod_traits.types`/`contracts`.
        let mut internal_contracts: Vec<(String, String, super::ContractKind)> = Vec::new();
        let mut seen_internal_qnames: HashSet<String> = HashSet::new();
        for (tname, qname) in &local_declared_types {
            let mut found_contract: Option<(String, super::ContractKind)> = None;
            if let Some(cdef) = self.scopes.canonical_type_defs.get_mut(qname) {
                match cdef {
                    super::TypeDef::Contract {
                        check_access: super::DictAccess::Local(sym),
                        check_field_name,
                        kind,
                        ..
                    } => {
                        if let Some(&export_field) = exported_sym_to_name.get(sym) {
                            *check_field_name = export_field.to_string();
                            found_contract = Some((export_field.to_string(), *kind));
                        }
                    }
                    super::TypeDef::Record(rec) => {
                        if let Some((super::DictAccess::Local(sym), ref mut check_field_name)) =
                            rec.contract
                        {
                            if let Some(&export_field) = exported_sym_to_name.get(&sym) {
                                *check_field_name = export_field.to_string();
                                found_contract =
                                    Some((export_field.to_string(), super::ContractKind::Fn));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Some((export_field, kind)) = found_contract {
                if let Some(tdef) = self.scopes.type_defs.get_mut(tname) {
                    if tdef.qualified_name() == qname {
                        match tdef {
                            super::TypeDef::Contract {
                                check_field_name, ..
                            } => {
                                *check_field_name = export_field.clone();
                            }
                            super::TypeDef::Record(rec) => {
                                if let Some((_, ref mut check_field_name)) = rec.contract {
                                    *check_field_name = export_field.clone();
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if sm.type_exports.is_none() {
                    if let Some((cur_field, _)) = mod_traits.contracts.get_mut(tname) {
                        *cur_field = export_field.clone();
                    }
                }
                if seen_internal_qnames.insert(qname.clone()) {
                    internal_contracts.push((qname.clone(), export_field, kind));
                }
            }
        }
        let mut internal_contract_map: HashMap<String, (String, super::ContractKind)> =
            HashMap::new();
        for (qname, export_field, kind) in &internal_contracts {
            internal_contract_map
                .entry(qname.clone())
                .or_insert_with(|| (export_field.clone(), *kind));
        }
        for (export_field, unique) in &sm.exports {
            if let Some((qname, kind)) = self.scopes.contract_sym_to_qname.get(unique) {
                let effective_kind = match self.scopes.canonical_type_defs.get(qname) {
                    Some(super::TypeDef::Contract { kind: k, .. }) => *k,
                    _ => *kind,
                };
                if seen_internal_qnames.insert(qname.clone()) {
                    internal_contracts.push((qname.clone(), export_field.clone(), effective_kind));
                    internal_contract_map
                        .insert(qname.clone(), (export_field.clone(), effective_kind));
                }
            }
        }
        let mut seen_export_impl_syms: HashSet<UniqueSymbol> = HashSet::new();
        let popped_impls = self.traits.impl_defs.split_off(prev_impls_len);
        if !self.traits.session_use_impl_indices.is_empty() {
            self.traits
                .session_use_impl_indices
                .retain(|&idx| idx < prev_impls_len);
        }
        mod_traits.impls = popped_impls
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

        let mut needed_backing_traits: BTreeSet<String> = mod_traits
            .method_to_trait
            .values()
            .map(|(t, _)| t.clone())
            .collect();
        for scheme in export_schemes.values() {
            for b in &scheme.trait_bounds {
                needed_backing_traits.insert(b.trait_name.clone());
            }
        }
        for imp in &mod_traits.impls {
            needed_backing_traits.insert(imp.trait_name.clone());
            for (cname, _, _) in &imp.constraints {
                needed_backing_traits.insert(cname.clone());
            }
        }

        let mut builtin_std_exported_aliases: Vec<(String, Vec<super::EffectTag>)> = Vec::new();
        let mut expose_inline_types: Vec<(String, super::TypeDef)> = Vec::new();
        if let Some(ref type_exports) = sm.type_exports {
            // Collect `@pub`-exported traits (including shadowed/renamed ones),
            // effect aliases, nominal types, records, opaque types, and contracts.
            // Private traits backing exported methods or constrained schemes are
            // stored separately in `mod_traits.backing_traits` so `use mod.{ T }`
            // can never import an unexported trait by name.
            // Resolve each exported contract's exact disambiguated runtime field
            // name via `UniqueSymbol` lookup in `exported_sym_to_name`.
            mod_traits.contracts.clear();
            let export_budget_res: Result<(), Syntax> = (|| {
                for (exported_name, local_name) in type_exports.iter() {
                    let trait_is_local = mod_declared_trait_names.contains(local_name);
                    if trait_is_local || is_builtin_std {
                        if let Some(tdef) = self.traits.trait_defs.get(local_name) {
                            if !trait_is_local
                                && !self.scopes.session_dep_capture_stack.is_empty()
                                && tdef.is_unpersisted_session_trait()
                            {
                                for frame in &mut self.scopes.session_dep_capture_stack {
                                    frame.overflowed = true;
                                }
                            }
                            let cost = Self::trait_def_clone_cost_capped(
                                tdef,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                cost,
                                &sm.body.span,
                            )?;
                            mod_traits.traits.insert(exported_name.clone(), tdef.clone());
                        }
                    }
                    let effect_alias_is_local = seen_effect_alias_names.contains(local_name);
                    if effect_alias_is_local || is_builtin_std {
                        if let Some(tags) = self.effects.effect_aliases.get(local_name) {
                            let base_cost = Self::effect_tags_clone_cost_capped(
                                tags,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            let total_cost = if is_builtin_std {
                                base_cost.saturating_mul(2)
                            } else {
                                base_cost
                            };
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                total_cost,
                                &sm.body.span,
                            )?;
                            let cloned_tags = tags.clone();
                            if !effect_alias_is_local
                                && !self.scopes.session_dep_capture_stack.is_empty()
                            {
                                self.record_session_effect_alias_lookup(local_name);
                                for tag in &cloned_tags {
                                    self.record_session_effect_tag_lookup(tag);
                                }
                            }
                            if is_builtin_std {
                                builtin_std_exported_aliases
                                    .push((exported_name.clone(), cloned_tags.clone()));
                            }
                            mod_traits
                                .effect_aliases
                                .insert(exported_name.clone(), cloned_tags);
                        }
                    }
                    let type_is_local = mod_declared_type_names.contains(local_name);
                    if type_is_local || is_builtin_std {
                        if let Some(tdef_ref) = self.scopes.type_defs.get(local_name) {
                            if !type_is_local && !self.scopes.session_dep_capture_stack.is_empty() {
                                Self::record_session_dep_lookup_on(
                                    &mut self.scopes.session_dep_capture_stack,
                                    local_name,
                                    tdef_ref,
                                );
                            }
                            let def_cost = Self::type_def_clone_cost_capped(
                                tdef_ref,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            let ctors_cost = match tdef_ref {
                                super::TypeDef::Adt(adt) if !adt.sealed => {
                                    adt.constructors.len().saturating_mul(2)
                                }
                                _ => 0,
                            };
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                def_cost.saturating_add(ctors_cost),
                                &sm.body.span,
                            )?;
                            let mut tdef = tdef_ref.clone();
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
                                    qualified_name,
                                    check_access,
                                    check_field_name,
                                    kind,
                                    ..
                                } => {
                                    let resolved_field = match check_access {
                                        super::DictAccess::Local(sym) => exported_sym_to_name
                                            .get(sym)
                                            .map(|f| ((*f).to_string(), *kind)),
                                        _ => None,
                                    }
                                    .or_else(|| internal_contract_map.get(qualified_name).cloned());
                                    if let Some((export_field, resolved_kind)) = resolved_field {
                                        *check_field_name = export_field.clone();
                                        *kind = resolved_kind;
                                        mod_traits.contracts.insert(
                                            exported_name.clone(),
                                            (export_field, resolved_kind),
                                        );
                                    }
                                }
                                super::TypeDef::Record(rec) => {
                                    if let Some((ref check_access, ref mut check_field_name)) =
                                        rec.contract
                                    {
                                        let resolved_field = match check_access {
                                            super::DictAccess::Local(sym) => exported_sym_to_name
                                                .get(sym)
                                                .map(|f| (*f).to_string()),
                                            _ => None,
                                        }
                                        .or_else(|| {
                                            internal_contract_map
                                                .get(&rec.qualified_name)
                                                .map(|(f, _)| f.clone())
                                        });
                                        if let Some(export_field) = resolved_field {
                                            *check_field_name = export_field.clone();
                                            mod_traits.contracts.insert(
                                                exported_name.clone(),
                                                (export_field, super::ContractKind::Fn),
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
                }
                if !local_imported_trait_syms.is_empty() {
                    for (exported_name, unique) in &sm.exports {
                        if let Some(local_name) = local_imported_trait_syms.get(unique) {
                            if !mod_traits.traits.contains_key(exported_name) {
                                if let Some(tdef) = self.traits.trait_defs.get(local_name) {
                                    let cost = Self::trait_def_clone_cost_capped(
                                        tdef,
                                        self.limits.resolve_type_budget.saturating_add(1),
                                    );
                                    Self::debit_resolve_type_budget(
                                        &mut self.limits.resolve_type_budget,
                                        cost,
                                        &sm.body.span,
                                    )?;
                                    mod_traits.traits.insert(exported_name.clone(), tdef.clone());
                                }
                            }
                        }
                    }
                }
                for tname in &needed_backing_traits {
                    if !mod_traits
                        .traits
                        .get(tname)
                        .is_some_and(|td| td.name == *tname)
                        && !mod_traits.backing_traits.contains_key(tname)
                    {
                        if let Some(tdef) = self.traits.lookup_any(tname) {
                            let trait_is_local = mod_declared_trait_names.contains(tname);
                            if !trait_is_local
                                && !self.scopes.session_dep_capture_stack.is_empty()
                                && tdef.is_unpersisted_session_trait()
                            {
                                for frame in &mut self.scopes.session_dep_capture_stack {
                                    frame.overflowed = true;
                                }
                            }
                            let cost = Self::trait_def_clone_cost_capped(
                                tdef,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                cost,
                                &sm.body.span,
                            )?;
                            mod_traits
                                .backing_traits
                                .insert(tname.clone(), tdef.clone());
                        }
                    }
                }
                Ok(())
            })();
            if let Err(err) = export_budget_res {
                self.maybe_clear_effect_mut_logs();
                self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
                self.retire_live_mod_syms_from(pre_mod_live_mod_len);
                self.scopes.module_decl_base_stack.pop();
                self.truncate_impl_defs(prev_impls_len);
                self.replay_decl_undo_to(mod_undo_len);
                return Err(err);
            }
        } else {
            // Inline `mod do ... end` without `@pub`: export all locally declared
            // types and new effect aliases while restoring outer-scope bindings
            // and never leaking `use`-imported dependency types outward.
            let inline_budget_res: Result<(), Syntax> = (|| {
                for tname in &local_declared_traits {
                    if let Some(tdef) = self
                        .traits
                        .trait_defs
                        .get(tname)
                        .filter(|td| td.name == *tname)
                    {
                        let cost = Self::trait_def_clone_cost_capped(
                            tdef,
                            self.limits.resolve_type_budget.saturating_add(1),
                        );
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            cost,
                            &sm.body.span,
                        )?;
                        mod_traits.traits.insert(tname.clone(), tdef.clone());
                    }
                }
                for tname in &local_imported_traits {
                    if !mod_traits.traits.contains_key(tname) {
                        if let Some(tdef) = self.traits.trait_defs.get(tname) {
                            let cost = Self::trait_def_clone_cost_capped(
                                tdef,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                cost,
                                &sm.body.span,
                            )?;
                            mod_traits.traits.insert(tname.clone(), tdef.clone());
                        }
                    }
                }
                for tname in &needed_backing_traits {
                    if !mod_traits
                        .traits
                        .get(tname)
                        .is_some_and(|td| td.name == *tname)
                        && !mod_traits.backing_traits.contains_key(tname)
                    {
                        if let Some(tdef) = self.traits.lookup_any(tname) {
                            let trait_is_local = mod_declared_trait_names.contains(tname);
                            if !trait_is_local
                                && !self.scopes.session_dep_capture_stack.is_empty()
                                && tdef.is_unpersisted_session_trait()
                            {
                                for frame in &mut self.scopes.session_dep_capture_stack {
                                    frame.overflowed = true;
                                }
                            }
                            let cost = Self::trait_def_clone_cost_capped(
                                tdef,
                                self.limits.resolve_type_budget.saturating_add(1),
                            );
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                cost,
                                &sm.body.span,
                            )?;
                            mod_traits
                                .backing_traits
                                .insert(tname.clone(), tdef.clone());
                        }
                    }
                }
                for aname in &new_effect_alias_names {
                    if let Some(tags) = self.effects.effect_aliases.get(aname) {
                        let base_cost = Self::effect_tags_clone_cost_capped(
                            tags,
                            self.limits.resolve_type_budget.saturating_add(1),
                        );
                        let total_cost = if is_builtin_std {
                            base_cost.saturating_mul(2)
                        } else {
                            base_cost
                        };
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            total_cost,
                            &sm.body.span,
                        )?;
                        mod_traits
                            .effect_aliases
                            .insert(aname.clone(), tags.clone());
                        if is_builtin_std {
                            builtin_std_exported_aliases.push((aname.clone(), tags.clone()));
                        }
                    }
                }
                for (tname, qname) in &local_declared_types {
                    if let Some(tdef) = self.scopes.type_defs.get(tname) {
                        if tdef.qualified_name() != qname {
                            continue;
                        }
                        let has_local_contract = matches!(
                            tdef,
                            super::TypeDef::Contract { .. }
                                | super::TypeDef::Record(super::RecordDef {
                                    contract: Some(_),
                                    ..
                                })
                        );
                        let def_cost = Self::type_def_clone_cost_capped(
                            tdef,
                            self.limits.resolve_type_budget.saturating_add(1),
                        );
                        let ctors_cost = match tdef {
                            super::TypeDef::Adt(adt) if !adt.sealed => {
                                adt.constructors.len().saturating_mul(2)
                            }
                            _ => 0,
                        };
                        let total_cost = def_cost
                            .saturating_add(ctors_cost)
                            .saturating_add(if has_local_contract { 0 } else { def_cost });
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            total_cost,
                            &sm.body.span,
                        )?;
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
                            .insert(tname.clone(), (tdef.clone(), ctors));
                        // Never expose un-rebound `DictAccess::Local` contracts into
                        // outer `type_defs` here; `rebind_module_contracts_recursive`
                        // inserts them with `DictAccess::ModulePath(m, ...)` upon
                        // assignment (`m = mod do ... end`) through `insert_scoped_type_def`.
                        if !has_local_contract {
                            expose_inline_types.push((tname.clone(), tdef.clone()));
                        }
                    }
                }
                Ok(())
            })();
            if let Err(err) = inline_budget_res {
                self.maybe_clear_effect_mut_logs();
                self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
                self.retire_live_mod_syms_from(pre_mod_live_mod_len);
                self.scopes.module_decl_base_stack.pop();
                self.truncate_impl_defs(prev_impls_len);
                self.replay_decl_undo_to(mod_undo_len);
                return Err(err);
            }
        }

        // Restore module-body mutations in O(mutations) via `decl_undo_stack`:
        // - Replay all `trait_defs`, `type_defs`, `ctor_to_adt`, `effect_aliases`,
        //   and (for non-std modules) `effect_tags_by_name` mutations.
        // - Replay every pre-existing `canonical_type_defs` key overwritten inside
        //   the module (e.g. `use local-alias.{ Pos }`) back to its outer entry so
        //   dead module-local `DictAccess` paths never poison outer scopes.
        // - Keep newly declared (and sealed) `canonical_type_defs` entries live,
        //   retaining one compacted `(qname, None)` undo record only while an
        //   enclosing module or speculative trail remains active.
        self.scopes.module_decl_base_stack.pop();
        let parent_mod_depth = (!self.scopes.module_decl_base_stack.is_empty())
            .then_some(self.scopes.module_decl_base_stack.len());
        let keep_undo_for_enclosing = parent_mod_depth.is_some() || self.arena.trail_depth > 0;
        let mod_records: Vec<super::DeclUndoRecord> =
            self.scopes.decl_undo_stack.drain(mod_undo_len..).collect();
        let mut preserved_records: Vec<super::DeclUndoRecord> = Vec::new();
        let mut seen_new_canonical: HashSet<String> = HashSet::new();
        for rec in mod_records.into_iter().rev() {
            match rec.entry {
                super::DeclUndoEntry::CanonicalTypeDef(qname, prev) => {
                    if canonical_is_new.get(&qname).copied().unwrap_or(false) {
                        if keep_undo_for_enclosing
                            && self.scopes.canonical_type_defs.contains_key(&qname)
                            && seen_new_canonical.insert(qname.clone())
                        {
                            preserved_records.push(super::DeclUndoRecord {
                                entry: super::DeclUndoEntry::CanonicalTypeDef(qname, None),
                                owner_scope_depth: None,
                                owner_mod_depth: parent_mod_depth,
                            });
                        }
                    } else {
                        let is_scoped = rec.owner_scope_depth.is_some()
                            || rec.owner_mod_depth.is_some();
                        self.apply_decl_undo_entry(
                            super::DeclUndoEntry::CanonicalTypeDef(qname, prev),
                            is_scoped,
                        );
                    }
                }
                super::DeclUndoEntry::EffectTagByName(name, prev) if is_builtin_std => {
                    if keep_undo_for_enclosing {
                        preserved_records.push(super::DeclUndoRecord {
                            entry: super::DeclUndoEntry::EffectTagByName(name, prev),
                            owner_scope_depth: None,
                            owner_mod_depth: parent_mod_depth,
                        });
                    }
                }
                other => {
                    let is_scoped = rec.owner_scope_depth.is_some()
                        || rec.owner_mod_depth.is_some();
                    self.apply_decl_undo_entry(other, is_scoped);
                }
            }
        }
        for rec in preserved_records.into_iter().rev() {
            self.scopes.decl_undo_stack.push(rec);
        }

        // Re-insert built-in std exported effect aliases and non-`@pub` inline
        // module non-contract types via scoped helpers so any enclosing scope,
        // parent module, or speculative trail tracks them automatically.
        for (aname, tags) in builtin_std_exported_aliases {
            self.insert_scoped_effect_alias(aname, tags);
        }
        for (tname, tdef) in expose_inline_types {
            if !self.scopes.type_defs.contains_key(&tname) {
                self.insert_scoped_type_def(tname.clone(), tdef.clone());
                if let super::TypeDef::Adt(adt) = &tdef {
                    if !adt.sealed {
                        for ctor in adt.constructors.keys() {
                            if !self.scopes.ctor_to_adt.contains_key(ctor) {
                                self.insert_scoped_ctor_to_adt(ctor.clone(), tname.clone());
                            }
                        }
                    }
                }
            }
        }

        for &local_sym in sm.scope.locals.as_slice() {
            self.scopes.dead_mod_syms.insert(local_sym, ());
        }
        self.retire_live_mod_syms_from(pre_mod_live_mod_len);

        // Reject any private module-declared `effect` escaping through exported
        // values, exported nominal record/ADT/alias/contract bodies, exported
        // traits, exported effect aliases, exported `impl` effect tags /
        // target templates / constraints (recursively inside `nested_modules`),
        // mutated outer unification variables, enclosing `eff`, or outer `mut`
        // bindings without its handle being exported alongside it.
        if let Some(mod_frame) = mod_effect_frame {
            if !mod_frame.tags.is_empty() {
                let export_tys: Vec<&Ty> = export_schemes.values().map(|s| &s.ty).collect();
                let mut tree_eff_tags_set: HashSet<u64> = HashSet::new();
                let mut seen_mods: HashSet<usize> = HashSet::new();
                let mut visited_named: HashSet<String> = HashSet::new();
                let mut unify_steps = self.limits.unify_steps;
                let tree_res = self.collect_module_tree_escaping_eff_tags(
                    &mod_traits,
                    &nested_modules,
                    &mut tree_eff_tags_set,
                    &mut seen_mods,
                    &mut visited_named,
                    &mut unify_steps,
                    0,
                    &sm.body.span,
                );
                self.limits.unify_steps = unify_steps;
                if let Err(err) = tree_res {
                    self.maybe_clear_effect_mut_logs();
                    self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
                    return Err(err);
                }
                let tree_eff_tags: Vec<u64> = tree_eff_tags_set.into_iter().collect();
                let mut exported_adt_qnames: HashSet<String> = HashSet::new();
                fn collect_exported_adts(
                    mt: &super::ModuleTraitExports,
                    nested: &HashMap<String, Arc<super::ModuleExports>>,
                    out: &mut HashSet<String>,
                    seen: &mut HashSet<usize>,
                    depth: usize,
                ) {
                    if depth > super::MAX_TY_WALK_DEPTH {
                        return;
                    }
                    for (tdef, _) in mt.types.values() {
                        if let super::TypeDef::Adt(adt) = tdef {
                            if !adt.is_opaque && !adt.sealed {
                                out.insert(adt.qualified_name.clone());
                            }
                        }
                    }
                    for sub in nested.values() {
                        let ptr = sub.data_ptr();
                        if seen.insert(ptr) {
                            collect_exported_adts(
                                &sub.traits,
                                &sub.nested,
                                out,
                                seen,
                                depth + 1,
                            );
                        }
                    }
                }
                let mut seen_export_mods: HashSet<usize> = HashSet::new();
                collect_exported_adts(
                    &mod_traits,
                    &nested_modules,
                    &mut exported_adt_qnames,
                    &mut seen_export_mods,
                    0,
                );
                let adt_vis = super::AdtEscapeVisibility::ExitingModule {
                    exported_qnames: &exported_adt_qnames,
                };
                let check_res = self.check_no_escaping_local_effects_many(
                    mod_frame,
                    &export_tys,
                    &[],
                    &[],
                    &tree_eff_tags,
                    eff,
                    pre_mod_mut_len,
                    &adt_vis,
                    &sm.body.span,
                );
                self.maybe_clear_effect_mut_logs();
                if let Err(err) = check_res {
                    self.scopes.live_mut_syms.truncate(pre_mod_mut_len);
                    return Err(err);
                }
            } else {
                self.maybe_clear_effect_mut_logs();
            }
        }
        self.prune_closed_mut_syms_from(pre_mod_mut_len);

        let is_pure_init = super::decls::is_non_expansive(&sm.body, &self.scopes.mutable_symbols)
            && nested_modules.values().all(|sub| sub.is_pure_init);
        let has_contracts_in_subtree = !mod_traits.contracts.is_empty()
            || !internal_contracts.is_empty()
            || nested_modules
                .values()
                .any(|sub| sub.has_contracts_in_subtree);
        let has_std_map_path_in_subtree = !std_map_path_exports.is_empty()
            || nested_modules
                .values()
                .any(|sub| sub.has_std_map_path_in_subtree);

        let mod_ty = if build_record_ty {
            if super::has_std_map_path_exports(&std_map_path_exports) {
                super::std_map_path_module_ty()
            } else {
                Ty::Record(FieldRow::from_fields(record_fields, None))
            }
        } else {
            Ty::Unit
        };
        let origin = if is_builtin_std {
            super::ModuleOrigin::BuiltinOrEnv
        } else {
            super::ModuleOrigin::LocalUser(self.alloc_local_mod_export_id())
        };
        Ok((
            mod_ty,
            Arc::new(super::ModuleExports::new(
                super::ModuleExportsData {
                    schemes: export_schemes,
                    traits: mod_traits,
                    nested: nested_modules,
                    internal_contracts,
                    is_pure_init,
                    expose_types_to_outer: sm.type_exports.is_none(),
                    has_contracts_in_subtree,
                    std_map_path_exports,
                    has_std_map_path_in_subtree,
                },
                origin,
            )),
        ))
    }

    /// Recursively collects concrete generative effect tag IDs escaping through
    /// a module's exported `impl`s (`effect_tags`, `target_template`, and
    /// `constraints`), exported `types`, exported `traits`, and exported
    /// `effect_aliases` across the module and every reachable submodule in
    /// `nested`, deduplicated by `ModuleExports::data_ptr`, depth-capped at
    /// `MAX_TY_WALK_DEPTH`, and metered against `MAX_UNIFY_STEPS`.
    #[allow(clippy::too_many_arguments)]
    fn collect_module_tree_escaping_eff_tags(
        &self,
        traits: &super::ModuleTraitExports,
        nested: &HashMap<String, Arc<super::ModuleExports>>,
        out_tags: &mut HashSet<u64>,
        seen_mods: &mut HashSet<usize>,
        visited_named: &mut HashSet<String>,
        unify_steps: &mut usize,
        depth: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum module nesting depth while checking local effect escape",
                span,
            ));
        }
        for imp in &traits.impls {
            *unify_steps = unify_steps.saturating_add(1usize.saturating_add(imp.effect_tags.len()));
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            for tag in &imp.effect_tags {
                out_tags.insert(tag.id);
            }
            self.collect_template_ty_effect_tags(
                &imp.target_template,
                out_tags,
                visited_named,
                depth + 1,
                unify_steps,
                span,
            )?;
            for (_, _, c_eff) in &imp.constraints {
                if let super::ConstraintEffect::Concrete(tags) = c_eff {
                    *unify_steps = unify_steps.saturating_add(tags.len());
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    for tag in tags {
                        out_tags.insert(tag.id);
                    }
                }
            }
        }
        for (tdef, _) in traits.types.values() {
            self.collect_type_def_ref_effect_tags(
                tdef,
                out_tags,
                visited_named,
                depth + 1,
                unify_steps,
                span,
            )?;
        }
        for tr_def in traits
            .traits
            .values()
            .chain(traits.backing_traits.values())
        {
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            for (_, m_pte) in &tr_def.methods {
                self.collect_pte_effect_tags(
                    m_pte,
                    out_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
            }
        }
        for alias_tags in traits.effect_aliases.values() {
            *unify_steps = unify_steps.saturating_add(1usize.saturating_add(alias_tags.len()));
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            for tag in alias_tags {
                out_tags.insert(tag.id);
            }
        }
        for sub in nested.values() {
            let ptr = sub.data_ptr();
            if !seen_mods.insert(ptr) {
                continue;
            }
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            self.collect_module_tree_escaping_eff_tags(
                &sub.traits,
                &sub.nested,
                out_tags,
                seen_mods,
                visited_named,
                unify_steps,
                depth + 1,
                span,
            )?;
        }
        Ok(())
    }

    fn register_builtin_std_binding(&mut self, sym: UniqueSymbol, source_path: &str) {
        if source_path == super::REPL_STD_MAP_PATH_SOURCE {
            return;
        }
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

    fn bare_std_map_path_fn_err(kind: u8, span: &Span) -> Syntax {
        match kind {
            1 => Syntax::error(
                "`get-in` must be applied to a key path (`get-in [:k1, :k2] m` or `get-in [:k1, :k2]`); for dynamic single-key lookup use `map-get`",
                span,
            ),
            2 => Syntax::error(
                "`assoc-in` must be applied to a static key path list literal (`assoc-in [:k1, :k2] val m` or `assoc-in [:k1, :k2]`); for dynamic single-key updates use `map-assoc`",
                span,
            ),
            _ => Syntax::error(
                "`update-in` must be applied to a static key path list literal (`update-in [:k1, :k2] fallback f m` or `update-in [:k1, :k2]`); for dynamic single-key updates use `map-update`",
                span,
            ),
        }
    }

    pub(super) fn std_map_path_fn_kind(name: &str) -> Option<u8> {
        match name {
            "map-get-in" | "get-in" => Some(1),
            "map-assoc-in" | "assoc-in" => Some(2),
            "map-update-in" | "update-in" => Some(3),
            "deep-merge" => Some(4),
            _ => None,
        }
    }

    fn classify_std_map_path_field(&self, outer: &Spanned<SST>, field: &str) -> Option<u8> {
        if self.is_std_map_module_expr(outer) {
            return Self::std_map_path_fn_kind(field);
        }
        self.lookup_module_exports(outer)?
            .std_map_path_exports
            .get(field)
            .copied()
    }

    fn classify_std_map_path_callee(&self, expr: &Spanned<SST>) -> Option<u8> {
        match &expr.item {
            SST::Base(Base::Builtin(Builtin::MapGetIn)) => Some(1),
            SST::Base(Base::Builtin(Builtin::MapAssocIn)) => Some(2),
            SST::Base(Base::Builtin(Builtin::MapDeepMerge)) => Some(4),
            SST::Base(Base::Symbol(sym)) => self.scopes.std_map_path_fns.get(sym).copied(),
            SST::Base(Base::Field(outer, field)) => self.classify_std_map_path_field(outer, field),
            _ => None,
        }
    }

    pub(super) fn is_std_map_path_call_spine(&self, mut fun: &Spanned<SST>) -> bool {
        while let SST::Base(Base::Call(inner, _)) = &fun.item {
            fun = inner;
        }
        matches!(self.classify_std_map_path_callee(fun), Some(1..=3))
    }

    fn ty_may_be_map_metered(&mut self, ty: &Ty, span: &Span) -> Result<bool, Syntax> {
        let (may_be_map, ticks) = self.ty_pred_outcome_metered(ty, super::hybrid::TypePred::Map);
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1usize.saturating_add(ticks),
            "Type inference exceeded unification complexity limit while checking nested map path",
            span,
        )?;
        Ok(may_be_map)
    }

    fn build_nested_map_ty(key_ty: &Ty, leaf_ty: Ty, depth: usize) -> Ty {
        let mut cur = leaf_ty;
        for _ in 0..depth {
            cur = Ty::Map(Box::new(key_ty.clone()), Box::new(cur));
        }
        cur
    }

    fn build_nested_map_ty_metered(
        &mut self,
        key_ty: &Ty,
        leaf_ty: Ty,
        depth: usize,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if depth > 0 {
            let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
            let clone_cost =
                super::cost::ty_cost_capped(key_ty, rem.saturating_add(1)).saturating_mul(depth);
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                clone_cost,
                "Type inference exceeded unification complexity limit while widening nested map type",
                span,
            )?;
        }
        Ok(Self::build_nested_map_ty(key_ty, leaf_ty, depth))
    }

    fn collect_reachable_map_values_checked(
        &mut self,
        ty: &Ty,
        key_ty: &Ty,
        depth: usize,
        out: &mut Vec<Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        const MAX_DYNAMIC_GET_IN_DEPTH: usize = 16;
        if depth > MAX_DYNAMIC_GET_IN_DEPTH {
            return Err(Syntax::error(
                "Dynamic path in `get-in` exceeded static nested-map depth limit (16); use a static key path list literal (`[:k1, :k2, ...]`) instead",
                span,
            ));
        }
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while analyzing dynamic map path",
            span,
        )?;
        let resolved = self.resolve_ty_metered_subtype(ty, span)?;
        match resolved {
            Ty::Map(k, v) => {
                out.push(Ty::Map(k.clone(), v.clone()));
                let should_descend = if depth == 0 {
                    true
                } else {
                    let (overlaps, ticks) = self.types_may_overlap_metered(&k, key_ty);
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1usize.saturating_add(ticks),
                        "Type inference exceeded unification complexity limit while analyzing dynamic map path",
                        span,
                    )?;
                    overlaps
                };
                if should_descend {
                    self.collect_reachable_map_values_checked(&v, key_ty, depth + 1, out, span)?;
                }
                Ok(())
            }
            Ty::Union(members) => {
                for m in members {
                    self.collect_reachable_map_values_checked(&m, key_ty, depth + 1, out, span)?;
                }
                Ok(())
            }
            other => {
                if self.ty_may_be_map_metered(&other, span)? {
                    return Err(Syntax::error(
                        &format!(
                            "Dynamic path in `get-in` cannot traverse opaque or polymorphic value type `{}`; use a static key path list literal (`[:k1, :k2, ...]`) or `map-get`",
                            other
                        ),
                        span,
                    ));
                }
                out.push(other);
                Ok(())
            }
        }
    }

    #[inline(never)]
    fn peel_nested_map_value(
        &mut self,
        map_ty: &Ty,
        path_len: Option<usize>,
        path_key_ty: &Ty,
        path_span: &Span,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        const MAX_MAP_PATH_DEPTH: usize = 256;
        let k0 = self.fresh_ty_var(VarKind::Any);
        let v0 = self.fresh_ty_var(VarKind::Any);
        self.unify(
            map_ty,
            &Ty::Map(Box::new(k0.clone()), Box::new(v0.clone())),
            span,
        )?;
        let resolved_k0 = self.resolve_ty_metered_subtype(&k0, span)?;
        if path_len != Some(0) {
            self.check_subtype(path_key_ty, &resolved_k0, path_span)?;
        }
        let mut cur = self.resolve_ty_metered_subtype(&v0, span)?;
        match path_len {
            Some(0) => self.resolve_ty_metered_subtype(map_ty, span),
            Some(n) => {
                if n > MAX_MAP_PATH_DEPTH {
                    return Err(Syntax::error(
                        &format!(
                            "Nested map path depth {} exceeds maximum {}",
                            n, MAX_MAP_PATH_DEPTH
                        ),
                        span,
                    ));
                }
                for _ in 1..n {
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        1,
                        "Type inference exceeded unification complexity limit while peeling nested map path",
                        span,
                    )?;
                    let resolved_cur = self.resolve_ty_metered_subtype(&cur, span)?;
                    match resolved_cur {
                        Ty::Map(ki, vi) => {
                            self.check_subtype(path_key_ty, &ki, path_span)?;
                            cur = *vi;
                        }
                        Ty::Union(members) => {
                            let mut maps: Vec<(Ty, Ty)> = Vec::new();
                            for m in members {
                                let rm = self.resolve_ty_metered_subtype(&m, span)?;
                                if let Ty::Map(ki, vi) = rm {
                                    maps.push((*ki, *vi));
                                } else if self.ty_may_be_map_metered(&rm, span)? {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Cannot soundly peel nested map path through union member `{}` which may be a `Map` at runtime",
                                            rm
                                        ),
                                        span,
                                    ));
                                }
                            }
                            if !maps.is_empty() {
                                let mut next_vals = Vec::with_capacity(maps.len());
                                for (ki, vi) in maps {
                                    self.check_subtype(path_key_ty, &ki, path_span)?;
                                    next_vals.push(self.resolve_ty_metered_subtype(&vi, span)?);
                                }
                                cur = if next_vals.len() == 1 {
                                    next_vals.into_iter().next().unwrap_or(Ty::Never)
                                } else {
                                    Ty::union(next_vals)
                                };
                            } else {
                                // Every member of `cur` is provably non-Map, so runtime
                                // `map-get-in` is guaranteed to return `None`.
                                cur = self.fresh_ty_var(VarKind::Any);
                                break;
                            }
                        }
                        Ty::Var(_) => {
                            let next_v = self.fresh_ty_var(VarKind::Any);
                            let resolved_pk =
                                self.resolve_ty_metered_subtype(path_key_ty, path_span)?;
                            self.unify(
                                &cur,
                                &Ty::Map(Box::new(resolved_pk), Box::new(next_v.clone())),
                                span,
                            )?;
                            cur = next_v;
                        }
                        other => {
                            if self.ty_may_be_map_metered(&other, span)? {
                                return Err(Syntax::error(
                                    &format!(
                                        "Cannot soundly peel nested map path through opaque or polymorphic type `{}` which may be a `Map` at runtime",
                                        other
                                    ),
                                    span,
                                ));
                            }
                            // `other` is provably non-Map, so runtime `map-get-in` is
                            // guaranteed to return `None`.
                            cur = self.fresh_ty_var(VarKind::Any);
                            break;
                        }
                    }
                }
                self.resolve_ty_metered_subtype(&cur, span)
            }
            None => {
                let resolved_pk = self.resolve_ty_metered_subtype(path_key_ty, path_span)?;
                let mut reachable = Vec::new();
                self.collect_reachable_map_values_checked(
                    map_ty,
                    &resolved_pk,
                    0,
                    &mut reachable,
                    span,
                )?;
                let leaf = if reachable.len() == 1 {
                    reachable.into_iter().next().unwrap_or(Ty::Never)
                } else {
                    Ty::union(reachable)
                };
                Ok(leaf)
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

    fn widen_resolved_ty_with_metered(
        &mut self,
        existing: Ty,
        added: Ty,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        const MSG: &str =
            "Type inference exceeded unification complexity limit while widening nested map type";
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let existing_cost = super::cost::ty_cost_capped(&existing, rem.saturating_add(1));
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, existing_cost, MSG, span)?;
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let added_cost = super::cost::ty_cost_capped(&added, rem.saturating_add(1));
        super::cost::charge_unify_steps(&mut self.limits.unify_steps, added_cost, MSG, span)?;
        if existing == added {
            return Ok(existing);
        }
        if let Ty::Union(ref members) = existing {
            let scan_cost = members.len().saturating_mul(added_cost.clamp(1, 16));
            super::cost::charge_unify_steps(&mut self.limits.unify_steps, scan_cost, MSG, span)?;
            if members.iter().any(|m| m == &added) {
                return Ok(existing);
            }
        }
        let combined_members = match (&existing, &added) {
            (Ty::Union(a), Ty::Union(b)) => a.len().saturating_add(b.len()),
            (Ty::Union(a), _) => a.len().saturating_add(1),
            (_, Ty::Union(b)) => b.len().saturating_add(1),
            _ => 2,
        };
        if combined_members > 2 {
            let log_factor = (usize::BITS - combined_members.leading_zeros()) as usize;
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                combined_members.saturating_mul(log_factor.max(1)),
                MSG,
                span,
            )?;
        }
        Ok(Ty::union(vec![existing, added]))
    }

    fn widen_nested_map_ty(
        &mut self,
        map_ty: &Ty,
        depth: usize,
        key_ty: &Ty,
        val_ty: &Ty,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        const MAX_MAP_PATH_DEPTH: usize = 256;
        if depth > MAX_MAP_PATH_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Nested map path depth {} exceeds maximum {}",
                    depth, MAX_MAP_PATH_DEPTH
                ),
                span,
            ));
        }
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            1,
            "Type inference exceeded unification complexity limit while widening nested map type",
            span,
        )?;
        let resolved = self.resolve_ty_metered_subtype(map_ty, span)?;
        let Ty::Map(k, v) = resolved else {
            return Ok(resolved);
        };
        let k = *k;
        let mut v = *v;
        if depth == 0 {
            return Ok(Ty::Map(Box::new(k), Box::new(v)));
        }
        let k_out = if matches!(k, Ty::Var(_)) {
            self.unify(&k, key_ty, span)?;
            v = self.resolve_ty_metered_subtype(&v, span)?;
            self.resolve_ty_metered_subtype(&k, span)?
        } else {
            let rk = self.resolve_ty_metered_subtype(key_ty, span)?;
            self.widen_resolved_ty_with_metered(k, rk, span)?
        };
        if depth == 1 {
            let v_out = if matches!(v, Ty::Var(_)) {
                self.unify(&v, val_ty, span)?;
                self.resolve_ty_metered_subtype(&v, span)?
            } else {
                let rv = self.resolve_ty_metered_subtype(val_ty, span)?;
                self.widen_resolved_ty_with_metered(v, rv, span)?
            };
            return Ok(Ty::Map(Box::new(k_out), Box::new(v_out)));
        }
        let next_v = match v {
            Ty::Map(_, _) => self.widen_nested_map_ty(&v, depth - 1, key_ty, val_ty, span)?,
            Ty::Var(_) => {
                let next_v_var = self.fresh_ty_var(VarKind::Any);
                let rk = self.resolve_ty_metered_subtype(key_ty, span)?;
                let inner_map = Ty::Map(Box::new(rk), Box::new(next_v_var));
                self.unify(&v, &inner_map, span)?;
                self.widen_nested_map_ty(&v, depth - 1, key_ty, val_ty, span)?
            }
            Ty::Union(members) => {
                let mut found_map = false;
                let mut out_members = Vec::with_capacity(members.len() + 1);
                for m in members {
                    let rm = self.resolve_ty_metered_subtype(&m, span)?;
                    if matches!(rm, Ty::Map(_, _)) {
                        found_map = true;
                        out_members.push(self.widen_nested_map_ty(
                            &rm,
                            depth - 1,
                            key_ty,
                            val_ty,
                            span,
                        )?);
                    } else if self.ty_may_be_map_metered(&rm, span)? {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot soundly update nested map path through union member `{}` which may be a `Map` at runtime",
                                rm
                            ),
                            span,
                        ));
                    } else {
                        out_members.push(rm);
                    }
                }
                if !found_map {
                    let rk = self.resolve_ty_metered_subtype(key_ty, span)?;
                    let rv = self.resolve_ty_metered_subtype(val_ty, span)?;
                    out_members.push(self.build_nested_map_ty_metered(
                        &rk,
                        rv,
                        depth - 1,
                        span,
                    )?);
                }
                let member_count = out_members.len();
                if member_count > 1 {
                    let log_factor = (usize::BITS - member_count.leading_zeros()) as usize;
                    super::cost::charge_unify_steps(
                        &mut self.limits.unify_steps,
                        member_count.saturating_mul(log_factor.max(1)),
                        "Type inference exceeded unification complexity limit while widening nested map type",
                        span,
                    )?;
                }
                Ty::union(out_members)
            }
            other => {
                if self.ty_may_be_map_metered(&other, span)? {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot soundly update nested map path through opaque or polymorphic type `{}` which may be a `Map` at runtime",
                            other
                        ),
                        span,
                    ));
                }
                let rk = self.resolve_ty_metered_subtype(key_ty, span)?;
                let rv = self.resolve_ty_metered_subtype(val_ty, span)?;
                let nested = self.build_nested_map_ty_metered(&rk, rv, depth - 1, span)?;
                self.widen_resolved_ty_with_metered(other, nested, span)?
            }
        };
        Ok(Ty::Map(Box::new(k_out), Box::new(next_v)))
    }

    fn ty_contains_map_or_var_inner(
        &self,
        ty: &Ty,
        depth: usize,
        visited_ty: &mut HashMap<TyVarId, Option<(bool, bool)>>,
        budget: &mut usize,
        hit_limit: &mut bool,
    ) -> (bool, bool) {
        if *budget == 0 || depth > 32 {
            *hit_limit = true;
            return (true, true);
        }
        *budget -= 1;
        match ty {
            Ty::Var(start_id) => {
                let mut chain: Vec<TyVarId> = Vec::new();
                let mut cur_id = *start_id;
                let limit_before = *hit_limit;
                let res = loop {
                    if let Some(state) = visited_ty.get(&cur_id).copied() {
                        break state.unwrap_or((true, true));
                    }
                    if *budget == 0 {
                        *hit_limit = true;
                        break (true, true);
                    }
                    *budget -= 1;
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            visited_ty.insert(cur_id, None);
                            chain.push(cur_id);
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target)) => {
                            visited_ty.insert(cur_id, None);
                            chain.push(cur_id);
                            break self.ty_contains_map_or_var_inner(
                                target,
                                depth + 1,
                                visited_ty,
                                budget,
                                hit_limit,
                            );
                        }
                        _ => break (false, true),
                    }
                };
                for id in chain {
                    if *hit_limit == limit_before && *budget > 0 {
                        visited_ty.insert(id, Some(res));
                    } else {
                        visited_ty.remove(&id);
                    }
                }
                res
            }
            Ty::Map(_, v) => {
                let (_, has_var) = self.ty_contains_map_or_var_inner(
                    v,
                    depth + 1,
                    visited_ty,
                    budget,
                    hit_limit,
                );
                (true, has_var)
            }
            Ty::Skolem(_, _) | Ty::Neg(_) => (false, true),
            Ty::Union(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in ms {
                    let (hm, hv) = self.ty_contains_map_or_var_inner(
                        m,
                        depth + 1,
                        visited_ty,
                        budget,
                        hit_limit,
                    );
                    any_map |= hm;
                    any_var |= hv;
                    if any_map && any_var {
                        break;
                    }
                }
                (any_map, any_var)
            }
            Ty::Intersection(ms) => {
                let mut any_map = false;
                let mut any_var = false;
                for m in ms {
                    let (hm, hv) = self.ty_contains_map_or_var_inner(
                        m,
                        depth + 1,
                        visited_ty,
                        budget,
                        hit_limit,
                    );
                    any_map |= hm;
                    any_var |= hv;
                    if any_map && any_var {
                        break;
                    }
                }
                (any_map, any_var || any_map)
            }
            _ => (false, false),
        }
    }

    pub(super) fn ty_contains_map_or_var(&self, ty: &Ty, depth: usize) -> (bool, bool) {
        const MAX_MAP_OR_VAR_BUDGET: usize = 4_096;
        let mut visited_ty: HashMap<TyVarId, Option<(bool, bool)>> = HashMap::new();
        let mut budget = MAX_MAP_OR_VAR_BUDGET;
        let mut hit_limit = false;
        self.ty_contains_map_or_var_inner(
            ty,
            depth,
            &mut visited_ty,
            &mut budget,
            &mut hit_limit,
        )
    }

    pub(super) fn ty_contains_map_or_var_metered(
        &mut self,
        ty: &Ty,
        depth: usize,
        span: &Span,
    ) -> Result<(bool, bool), Syntax> {
        const MAX_MAP_OR_VAR_BUDGET: usize = 4_096;
        let rem = super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps);
        let start_budget = MAX_MAP_OR_VAR_BUDGET.min(rem.saturating_add(1));
        let mut visited_ty: HashMap<TyVarId, Option<(bool, bool)>> = HashMap::new();
        let mut budget = start_budget;
        let mut hit_limit = false;
        let res = self.ty_contains_map_or_var_inner(
            ty,
            depth,
            &mut visited_ty,
            &mut budget,
            &mut hit_limit,
        );
        let consumed = start_budget.saturating_sub(budget).max(1);
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            consumed,
            "Type inference exceeded unification complexity limit while checking `deep-merge` closure",
            span,
        )?;
        Ok(res)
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

    #[inline]
    fn record_session_callee_ref(&mut self, callee: &SST) {
        if let SST::Base(Base::Builtin(b)) = callee {
            self.record_session_builtin_ref(b.name());
        } else if let Some((root_sym, _)) = Self::extract_module_path(callee) {
            self.record_session_sym_ref(root_sym);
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
        const MAX_MAP_PATH_DEPTH: usize = 256;

        // 1. `map-get-in` / `get-in` path coll
        if let SST::Base(Base::Call(callee, path_expr)) = &fun.item {
            if self.classify_std_map_path_callee(callee) == Some(1) {
                if span.source().is_builtin_std()
                    && matches!(callee.item, SST::Base(Base::Builtin(Builtin::MapGetIn)))
                {
                    return Ok(None);
                }
                self.record_session_callee_ref(&callee.item);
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
                let leaf_ty = self.peel_nested_map_value(
                    &coll_ty,
                    path_len,
                    &key_elem,
                    &path_expr.span,
                    &arg.span,
                )?;
                return Ok(Some(self.option_ty(leaf_ty)));
            }

            // 4. `deep-merge override base`
            if self.classify_std_map_path_callee(callee) == Some(4) {
                self.record_session_callee_ref(&callee.item);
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
                    if span.source().is_builtin_std()
                        && matches!(callee.item, SST::Base(Base::Builtin(Builtin::MapAssocIn)))
                    {
                        return Ok(None);
                    }
                    self.record_session_callee_ref(&callee.item);
                    let path_ty = self.infer(path_expr, eff)?;
                    let key_elem = self.fresh_ty_var(VarKind::Any);
                    self.unify(
                        &path_ty,
                        &Ty::List(Box::new(key_elem.clone())),
                        &path_expr.span,
                    )?;
                    let SST::Base(Base::List(xs)) = &path_expr.item else {
                        return Err(Syntax::error(
                            "`assoc-in` requires a static key path list literal (`[:k1, :k2, ...]`) so nested map value types remain sound; for dynamic single-key updates use `map-assoc`",
                            &path_expr.span,
                        ));
                    };
                    let path_len = xs.len();
                    let val_ty = self.infer(val_expr, eff)?;
                    let coll_ty = self.infer(arg, eff)?;
                    let map_k = self.fresh_ty_var(VarKind::Any);
                    let map_v = self.fresh_ty_var(VarKind::Any);
                    self.unify(
                        &coll_ty,
                        &Ty::Map(Box::new(map_k.clone()), Box::new(map_v)),
                        &arg.span,
                    )?;
                    if path_len > 0 {
                        self.check_subtype(&key_elem, &map_k, &path_expr.span)?;
                    }
                    return Ok(Some(self.widen_nested_map_ty(
                        &coll_ty,
                        path_len,
                        &key_elem,
                        &val_ty,
                        span,
                    )?));
                }
            }
        }

        // 3. `map-update-in path fallback transform coll`
        if let SST::Base(Base::Call(f2, transform_expr)) = &fun.item {
            if let SST::Base(Base::Call(f1, fallback_expr)) = &f2.item {
                if let SST::Base(Base::Call(callee, path_expr)) = &f1.item {
                    if self.classify_std_map_path_callee(callee) == Some(3) {
                        self.record_session_callee_ref(&callee.item);
                        let path_ty = self.infer(path_expr, eff)?;
                        let key_elem = self.fresh_ty_var(VarKind::Any);
                        self.unify(
                            &path_ty,
                            &Ty::List(Box::new(key_elem.clone())),
                            &path_expr.span,
                        )?;
                        let SST::Base(Base::List(xs)) = &path_expr.item else {
                            return Err(Syntax::error(
                                "`update-in` requires a static key path list literal (`[:k1, :k2, ...]`) so nested map value types remain sound; for dynamic single-key updates use `map-update`",
                                &path_expr.span,
                            ));
                        };
                        let path_len = xs.len();
                        let fallback_ty = self.infer(fallback_expr, eff)?;
                        let coll_ty = self.infer(arg, eff)?;
                        let leaf_ty = self.peel_nested_map_value(
                            &coll_ty,
                            Some(path_len),
                            &key_elem,
                            &path_expr.span,
                            &arg.span,
                        )?;
                        let resolved_leaf = self.resolve_ty_metered_subtype(&leaf_ty, &arg.span)?;
                        let resolved_fb =
                            self.resolve_ty_metered_subtype(&fallback_ty, &fallback_expr.span)?;
                        let in_ty = if matches!(resolved_leaf, Ty::Var(_))
                            || matches!(resolved_fb, Ty::Var(_))
                            || (!matches!(resolved_leaf, Ty::Union(_))
                                && !matches!(resolved_fb, Ty::Union(_)))
                        {
                            self.unify(&resolved_fb, &resolved_leaf, &fallback_expr.span)?;
                            self.resolve_ty_metered_subtype(&resolved_leaf, &fallback_expr.span)?
                        } else {
                            self.widen_resolved_ty_with_metered(
                                resolved_leaf,
                                resolved_fb,
                                &fallback_expr.span,
                            )?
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
                            span,
                        )?));
                    }
                }
            }
        }

        // 5. Partial 1-argument application on a literal path:
        //    `get-in [:a]`, `assoc-in [:a]`, `update-in [:a]`, and empty / N-segment
        //    variants (`[]`, `[:a, :b, :c]`). Multi-argument partial applications
        //    such as `assoc-in [:a] 1` or `update-in [:a] 0 inc` compose cleanly
        //    through standard curried call inference over these exact types.
        if let Some(kind @ (1..=3)) = self.classify_std_map_path_callee(fun) {
            if span.source().is_builtin_std()
                && matches!(
                    fun.item,
                    SST::Base(Base::Builtin(Builtin::MapGetIn | Builtin::MapAssocIn))
                )
            {
                return Ok(None);
            }
            self.record_session_callee_ref(&fun.item);
            let path_ty = self.infer(arg, eff)?;
            let key_elem = self.fresh_ty_var(VarKind::Any);
            self.unify(&path_ty, &Ty::List(Box::new(key_elem.clone())), &arg.span)?;
            let SST::Base(Base::List(xs)) = &arg.item else {
                return Err(Self::bare_std_map_path_fn_err(kind, &arg.span));
            };
            let n = xs.len();
            if n > MAX_MAP_PATH_DEPTH {
                return Err(Syntax::error(
                    &format!(
                        "Nested map path depth {} exceeds maximum {}",
                        n, MAX_MAP_PATH_DEPTH
                    ),
                    &arg.span,
                ));
            }
            super::cost::charge_unify_steps(
                &mut self.limits.unify_steps,
                n.max(1),
                "Type inference exceeded unification complexity limit while building nested map path type",
                span,
            )?;
            let v = self.fresh_ty_var(VarKind::Any);
            match kind {
                1 => {
                    if n == 0 {
                        let m = Ty::Map(Box::new(key_elem), Box::new(v));
                        let opt = self.option_ty(m.clone());
                        return Ok(Some(Ty::Function {
                            arg: Box::new(m),
                            ret: Box::new(opt),
                            effect: self.fresh_effect_row(),
                        }));
                    }
                    let m = Self::build_nested_map_ty(&key_elem, v.clone(), n);
                    let opt = self.option_ty(v);
                    return Ok(Some(Ty::Function {
                        arg: Box::new(m),
                        ret: Box::new(opt),
                        effect: self.fresh_effect_row(),
                    }));
                }
                2 => {
                    if n == 0 {
                        let ignored_val = self.fresh_ty_var(VarKind::Any);
                        let m = Ty::Map(Box::new(key_elem), Box::new(v));
                        let inner = Ty::Function {
                            arg: Box::new(m.clone()),
                            ret: Box::new(m),
                            effect: self.fresh_effect_row(),
                        };
                        return Ok(Some(Ty::Function {
                            arg: Box::new(ignored_val),
                            ret: Box::new(inner),
                            effect: self.fresh_effect_row(),
                        }));
                    }
                    let m = Self::build_nested_map_ty(&key_elem, v.clone(), n);
                    let inner = Ty::Function {
                        arg: Box::new(m.clone()),
                        ret: Box::new(m),
                        effect: self.fresh_effect_row(),
                    };
                    return Ok(Some(Ty::Function {
                        arg: Box::new(v),
                        ret: Box::new(inner),
                        effect: self.fresh_effect_row(),
                    }));
                }
                _ => {
                    if n == 0 {
                        let ret_ignored = self.fresh_ty_var(VarKind::Any);
                        let m = Ty::Map(Box::new(key_elem), Box::new(v));
                        let fn_eff = self.fresh_effect_row();
                        let transform_ty = Ty::Function {
                            arg: Box::new(m.clone()),
                            ret: Box::new(ret_ignored),
                            effect: fn_eff.clone(),
                        };
                        let f3 = Ty::Function {
                            arg: Box::new(m.clone()),
                            ret: Box::new(m.clone()),
                            effect: fn_eff,
                        };
                        let f2 = Ty::Function {
                            arg: Box::new(transform_ty),
                            ret: Box::new(f3),
                            effect: self.fresh_effect_row(),
                        };
                        return Ok(Some(Ty::Function {
                            arg: Box::new(m),
                            ret: Box::new(f2),
                            effect: self.fresh_effect_row(),
                        }));
                    }
                    let m = Self::build_nested_map_ty(&key_elem, v.clone(), n);
                    let fn_eff = self.fresh_effect_row();
                    let transform_ty = Ty::Function {
                        arg: Box::new(v.clone()),
                        ret: Box::new(v.clone()),
                        effect: fn_eff.clone(),
                    };
                    let f3 = Ty::Function {
                        arg: Box::new(m.clone()),
                        ret: Box::new(m),
                        effect: fn_eff,
                    };
                    let f2 = Ty::Function {
                        arg: Box::new(transform_ty),
                        ret: Box::new(f3),
                        effect: self.fresh_effect_row(),
                    };
                    return Ok(Some(Ty::Function {
                        arg: Box::new(v),
                        ret: Box::new(f2),
                        effect: self.fresh_effect_row(),
                    }));
                }
            }
        }

        Ok(None)
    }

    /// Order-independent Hybrid-B join for two `proto` variant return types.
    /// Joins effect rows covariantly via `join_effect_types`, and when at least
    /// one side already carries a bidirectional/set-theoretic type (such as an
    /// explicit union `Int | String`), accepts a symmetric subtype relationship
    /// (`a <: b` or `b <: a`) without ever synthesizing an implicit union.
    fn join_proto_variant_types(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mark = self.begin_trail();
        match self.join_effect_types(a, b, span) {
            Ok(joined) => {
                self.commit_trail(mark);
                return Ok(joined);
            }
            Err(err) => {
                self.rollback_trail(mark);
                if err.reason().contains("exceeded") {
                    return Err(err);
                }
            }
        }
        if self.ty_needs_bidirectional(a) || self.ty_needs_bidirectional(b) {
            let mark_ab = self.begin_trail();
            match self.with_silent_mismatch(|u| u.check_subtype(a, b, span)) {
                Ok(()) => {
                    self.commit_trail(mark_ab);
                    return Ok(b.clone());
                }
                Err(err) => {
                    self.rollback_trail(mark_ab);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
                }
            }
            let mark_ba = self.begin_trail();
            match self.with_silent_mismatch(|u| u.check_subtype(b, a, span)) {
                Ok(()) => {
                    self.commit_trail(mark_ba);
                    return Ok(a.clone());
                }
                Err(err) => {
                    self.rollback_trail(mark_ba);
                    if err.reason().contains("exceeded") {
                        return Err(err);
                    }
                }
            }
        }
        self.unify(a, b, span)?;
        Ok(a.clone())
    }

    /// Joins a set of `proto` variant return types in an order-independent
    /// Hybrid-B manner, checking/binding the resulting type against `proto_slot`
    /// when provided.
    fn join_proto_variants(
        &mut self,
        proto_slot: Option<&Ty>,
        variant_tys: Vec<Ty>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let self_var = proto_slot.and_then(|slot| match self.prune_ty(slot) {
            Ty::Var(id) => Some(id),
            _ => None,
        });
        let mut ordered: Vec<(usize, bool, bool, Ty)> = Vec::with_capacity(variant_tys.len());
        for vty in variant_tys {
            let pruned = self.prune_ty(&vty);
            if let (Some(sv), Ty::Var(vid)) = (self_var, &pruned) {
                if sv == *vid {
                    continue;
                }
            }
            let union_width = match &pruned {
                Ty::Union(ms) => ms.len(),
                _ => 0,
            };
            let has_union = self.ty_contains_union(&pruned);
            let needs_bidir = self.ty_needs_bidirectional(&pruned);
            ordered.push((union_width, has_union, needs_bidir, pruned));
        }
        if ordered.is_empty() {
            return Ok(proto_slot.cloned().unwrap_or(Ty::String));
        }
        ordered.sort_by_key(|a| core::cmp::Reverse((a.0, a.1, a.2)));
        let mut iter = ordered.into_iter().map(|(_, _, _, ty)| ty);
        let mut acc = iter.next().unwrap();
        for vty in iter {
            acc = self.join_proto_variant_types(&acc, &vty, span)?;
        }
        if let Some(slot) = proto_slot {
            if self.ty_needs_bidirectional(&acc) || self.ty_needs_bidirectional(slot) {
                self.check_subtype(&acc, slot, span)?;
            } else {
                self.unify(&acc, slot, span)?;
            }
            Ok(slot.clone())
        } else {
            Ok(acc)
        }
    }

    /// Static Hybrid-B HM typing rule for compiler-internal
    /// `__grammar-reduce-flat grammar start_rule reducers_record schema_plan input`
    /// and `__grammar-reduce-flat-opts opts grammar start_rule reducers_record schema_plan input`.
    fn try_infer_grammar_reduce_flat_call(
        &mut self,
        fun: &Spanned<SST>,
        input_arg: &Spanned<SST>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Option<Ty>, Syntax> {
        let SST::Base(Base::Call(f3, plan_arg)) = &fun.item else {
            return Ok(None);
        };
        let SST::Base(Base::Call(f2, reducers_arg)) = &f3.item else {
            return Ok(None);
        };
        let SST::Base(Base::Call(f1, start_arg)) = &f2.item else {
            return Ok(None);
        };
        let SST::Base(Base::Call(f0, grammar_arg)) = &f1.item else {
            return Ok(None);
        };
        let (builtin, opts_arg) = match &f0.item {
            SST::Base(Base::Builtin(Builtin::GrammarReduceFlat)) => {
                (Builtin::GrammarReduceFlat, None)
            }
            SST::Base(Base::Call(f_head, opts_expr))
                if matches!(
                    &f_head.item,
                    SST::Base(Base::Builtin(Builtin::GrammarReduceFlatOpts))
                ) =>
            {
                (Builtin::GrammarReduceFlatOpts, Some(opts_expr))
            }
            _ => return Ok(None),
        };

        let op_name = builtin.name();
        self.record_session_builtin_ref(op_name);

        // 0. Optional leading `Grammar-Opts` resource bounds record.
        if let Some(opts_expr) = opts_arg {
            let opts_ty = self.infer(opts_expr, eff)?;
            let expected_opts_ty = self.grammar_opts_ty();
            self.unify(&opts_ty, &expected_opts_ty, &opts_expr.span)?;
        }

        // 1. Grammar must be a homogeneous record of Regex rules.
        let g_ty = self.infer(grammar_arg, eff)?;
        let g_req = self.fresh_record_var_checked(
            RecordConstraint::homogeneous(Ty::Regex),
            &grammar_arg.span,
        )?;
        self.unify(&g_ty, &g_req, &grammar_arg.span)?;

        // 2. Start rule must be a string literal so `T_start` is known statically.
        let start_ty = self.infer(start_arg, eff)?;
        self.unify(&start_ty, &Ty::String, &start_arg.span)?;
        let SST::Base(Base::Lit(Lit::String(start_name))) = &start_arg.item else {
            return Err(Syntax::error(
                &format!("`{}` requires a string literal start rule name", op_name),
                &start_arg.span,
            ));
        };

        // 3. Reducers must be a closed record of unary callable actions whose
        //    effect rows propagate covariantly into `eff`.
        let reducers_ty = self.infer(reducers_arg, eff)?;
        let (red_fields, red_tail) =
            self.extract_structural_record_fields(&reducers_ty, &reducers_arg.span)?;
        if red_tail.is_some() {
            return Err(Syntax::error(
                &format!(
                    "`{}` requires a closed record of rule reducer functions",
                    op_name
                ),
                &reducers_arg.span,
            ));
        }

        // 4. Schema plan must match the uniform `SchemaPlan` list type.
        let plan_ty = self.infer(plan_arg, eff)?;
        let cap_entry_ty = Ty::Tuple(vec![Ty::String, Ty::Int]);
        let sub_entry_ty = Ty::Tuple(vec![Ty::String, Ty::String, Ty::Int]);
        let rule_plan_ty = Ty::Tuple(vec![
            Ty::String,
            Ty::Int,
            Ty::Bool,
            Ty::List(Box::new(Ty::String)),
            Ty::List(Box::new(cap_entry_ty)),
            Ty::List(Box::new(sub_entry_ty)),
        ]);
        let expected_plan_ty = Ty::List(Box::new(rule_plan_ty));
        self.unify(&plan_ty, &expected_plan_ty, &plan_arg.span)?;

        // 5. Input must be a `String`.
        let input_ty = self.infer(input_arg, eff)?;
        self.unify(&input_ty, &Ty::String, &input_arg.span)?;

        // 6. Require `schema_plan` to be a well-formed static syntactic literal
        //    so every reducer is checked fail-closed against its exact closed
        //    `Ctx_r` (subrules, captures, `proto` variants) in bottom-up
        //    post-order via Hybrid-B subtyping.
        struct StaticPlanRule {
            kind: i64,
            proto_variants: Vec<String>,
            captures: Vec<(String, i64)>,
            subrules: Vec<(String, String, i64)>,
        }

        const RESERVED_CTX_FIELDS: &[&str] =
            &["captures", "children", "end", "rule", "start", "text"];

        let bad_plan = || {
            Syntax::error(
                &format!("`{}` requires a static literal schema plan", op_name),
                &plan_arg.span,
            )
        };

        let pmap: BTreeMap<String, StaticPlanRule> = (|| -> Result<BTreeMap<String, StaticPlanRule>, Syntax> {
            let SST::Base(Base::List(items)) = &plan_arg.item else {
                return Err(bad_plan());
            };
            let mut map = BTreeMap::new();
            for item in items {
                let SST::Base(Base::Tuple(elems)) = &item.item else {
                    return Err(bad_plan());
                };
                if elems.len() != 6 {
                    return Err(bad_plan());
                }
                let SST::Base(Base::Lit(Lit::String(rname))) = &elems[0].item else {
                    return Err(bad_plan());
                };
                if map.contains_key(rname) {
                    return Err(Syntax::error(
                        &format!("`{}` duplicate rule `{}` in schema plan", op_name, rname),
                        &elems[0].span,
                    ));
                }
                let SST::Base(Base::Lit(Lit::Integer(kind))) = &elems[1].item else {
                    return Err(bad_plan());
                };
                if !matches!(*kind, 0..=2) {
                    return Err(bad_plan());
                }
                if !matches!(&elems[2].item, SST::Base(Base::Lit(Lit::Boolean(_)))) {
                    return Err(bad_plan());
                }
                let SST::Base(Base::List(pv_nodes)) = &elems[3].item else {
                    return Err(bad_plan());
                };
                let mut proto_variants = Vec::with_capacity(pv_nodes.len());
                for pv in pv_nodes {
                    let SST::Base(Base::Lit(Lit::String(s))) = &pv.item else {
                        return Err(bad_plan());
                    };
                    proto_variants.push(s.clone());
                }
                let SST::Base(Base::List(cap_nodes)) = &elems[4].item else {
                    return Err(bad_plan());
                };
                let mut seen_caps: BTreeSet<&str> = BTreeSet::new();
                let mut captures = Vec::with_capacity(cap_nodes.len());
                for cn in cap_nodes {
                    let SST::Base(Base::Tuple(ce)) = &cn.item else {
                        return Err(bad_plan());
                    };
                    if ce.len() != 2 {
                        return Err(bad_plan());
                    }
                    let SST::Base(Base::Lit(Lit::String(cname))) = &ce[0].item else {
                        return Err(bad_plan());
                    };
                    let SST::Base(Base::Lit(Lit::Integer(card))) = &ce[1].item else {
                        return Err(bad_plan());
                    };
                    if !matches!(*card, 0..=2) {
                        return Err(bad_plan());
                    }
                    if !seen_caps.insert(cname.as_str()) {
                        return Err(Syntax::error(
                            &format!(
                                "`{}` duplicate capture `{}` in rule `{}` schema plan",
                                op_name, cname, rname
                            ),
                            &ce[0].span,
                        ));
                    }
                    captures.push((cname.clone(), *card));
                }
                let SST::Base(Base::List(sub_nodes)) = &elems[5].item else {
                    return Err(bad_plan());
                };
                let mut seen_subs: BTreeSet<&str> = BTreeSet::new();
                let mut subrules = Vec::with_capacity(sub_nodes.len());
                for sn in sub_nodes {
                    let SST::Base(Base::Tuple(se)) = &sn.item else {
                        return Err(bad_plan());
                    };
                    if se.len() != 3 {
                        return Err(bad_plan());
                    }
                    let SST::Base(Base::Lit(Lit::String(fname))) = &se[0].item else {
                        return Err(bad_plan());
                    };
                    if RESERVED_CTX_FIELDS.contains(&fname.as_str()) {
                        return Err(bad_plan());
                    }
                    if !seen_subs.insert(fname.as_str()) {
                        return Err(Syntax::error(
                            &format!(
                                "`{}` duplicate subrule field `{}` in rule `{}` schema plan",
                                op_name, fname, rname
                            ),
                            &se[0].span,
                        ));
                    }
                    let SST::Base(Base::Lit(Lit::String(target))) = &se[1].item else {
                        return Err(bad_plan());
                    };
                    let SST::Base(Base::Lit(Lit::Integer(card))) = &se[2].item else {
                        return Err(bad_plan());
                    };
                    if !matches!(*card, 0..=2) {
                        return Err(bad_plan());
                    }
                    subrules.push((fname.clone(), target.clone(), *card));
                }
                map.insert(
                    rname.clone(),
                    StaticPlanRule {
                        kind: *kind,
                        proto_variants,
                        captures,
                        subrules,
                    },
                );
            }
            Ok(map)
        })()?;

        for rname in red_fields.keys() {
            if !pmap.get(rname).is_some_and(|spec| spec.kind == 2) {
                return Err(Syntax::error(
                    &format!(
                        "`{}` reducer `{}` has no matching UserAction entry in schema plan",
                        op_name, rname
                    ),
                    &reducers_arg.span,
                ));
            }
        }
        for (rname, spec) in &pmap {
            if spec.kind == 2 && !red_fields.contains_key(rname) {
                return Err(Syntax::error(
                    &format!(
                        "`{}` schema plan rule `{}` is missing its reducer function",
                        op_name, rname
                    ),
                    &reducers_arg.span,
                ));
            }
        }

        let parse_node_ty = self.named_or_fresh("Parse-Node");
        let mut rule_ret_tys: BTreeMap<String, Ty> = BTreeMap::new();
        for (rname, spec) in &pmap {
            let ty = match spec.kind {
                0 => Ty::String,
                1 | 2 => self.fresh_ty_var(VarKind::Any),
                _ => unreachable!("static_plan validated kind in 0..=2"),
            };
            rule_ret_tys.insert(rname.clone(), ty);
        }

        // Compute iterative bottom-up (post-order DFS) evaluation order so leaf
        // rule return types resolve before parent reducers check against them.
        let mut order: Vec<String> = Vec::new();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        let seeds: Vec<String> = pmap.keys().cloned().collect();
        let mut dfs_stack: Vec<(String, bool)> = Vec::new();
        for seed in seeds {
            if !visited.insert(seed.clone()) {
                continue;
            }
            dfs_stack.push((seed, false));
            while let Some((cur, expanded)) = dfs_stack.pop() {
                if expanded {
                    order.push(cur);
                    continue;
                }
                dfs_stack.push((cur.clone(), true));
                if let Some(spec) = pmap.get(&cur) {
                    for (_, target, _) in &spec.subrules {
                        if rule_ret_tys.contains_key(target) && visited.insert(target.clone()) {
                            dfs_stack.push((target.clone(), false));
                        }
                    }
                    for v in &spec.proto_variants {
                        if rule_ret_tys.contains_key(v) && visited.insert(v.clone()) {
                            dfs_stack.push((v.clone(), false));
                        }
                    }
                }
            }
        }

        for rname in order {
            let spec = &pmap[&rname];
            if spec.kind == 1 {
                let proto_slot = rule_ret_tys[&rname].clone();
                let variant_tys: Vec<Ty> = spec
                    .proto_variants
                    .iter()
                    .map(|vname| rule_ret_tys.get(vname).cloned().unwrap_or(Ty::String))
                    .collect();
                let joined = self.join_proto_variants(Some(&proto_slot), variant_tys, span)?;
                rule_ret_tys.insert(rname, joined);
                continue;
            }
            let Some(rty) = red_fields.get(&rname).cloned() else {
                continue;
            };
            let mut ctx_fields = BTreeMap::new();
            ctx_fields.insert("rule".to_string(), Ty::String);
            ctx_fields.insert("text".to_string(), Ty::String);
            ctx_fields.insert("start".to_string(), Ty::Int);
            ctx_fields.insert("end".to_string(), Ty::Int);
            ctx_fields.insert(
                "children".to_string(),
                Ty::List(Box::new(parse_node_ty.clone())),
            );
            let mut cap_fields = BTreeMap::new();
            for (cname, card) in &spec.captures {
                let cty = match card {
                    0 => Ty::String,
                    1 => self.option_ty(Ty::String),
                    _ => Ty::List(Box::new(Ty::String)),
                };
                cap_fields.insert(cname.clone(), cty);
            }
            ctx_fields.insert(
                "captures".to_string(),
                Ty::Record(FieldRow::from_fields(cap_fields, None)),
            );
            for (fname, target, card) in &spec.subrules {
                let target_ty = rule_ret_tys.get(target).cloned().unwrap_or(Ty::String);
                let fty = match card {
                    0 => target_ty,
                    1 => self.option_ty(target_ty),
                    _ => Ty::List(Box::new(target_ty)),
                };
                ctx_fields.insert(fname.clone(), fty);
            }
            let ctx_ty = Ty::Record(FieldRow::from_fields(ctx_fields, None));

            let actual_ret = if let Ty::Intersection(arms) = self.prune_ty(&rty) {
                if arms
                    .iter()
                    .all(|a| matches!(self.prune_ty(a), Ty::Function { .. }))
                {
                    self.apply_intersection_arrows(&arms, &ctx_ty, eff, span, &reducers_arg.span)?
                } else {
                    self.infer_call_applied_with_arg(
                        rty,
                        ctx_ty,
                        &reducers_arg.span,
                        eff,
                        span,
                        None,
                    )?
                }
            } else {
                self.infer_call_applied_with_arg(
                    rty,
                    ctx_ty,
                    &reducers_arg.span,
                    eff,
                    span,
                    None,
                )?
            };
            let slot = rule_ret_tys[&rname].clone();
            if self.ty_needs_bidirectional(&actual_ret) || self.ty_needs_bidirectional(&slot) {
                self.check_subtype(&actual_ret, &slot, &reducers_arg.span)?;
            } else {
                self.unify(&actual_ret, &slot, &reducers_arg.span)?;
            }
        }

        // 7. Determine exact `T_start`: explicit/proto plan entry, otherwise `Ty::String`
        //    matching runtime `CompiledRulePlan::DefaultText`.
        let t_start = rule_ret_tys
            .get(start_name.as_str())
            .cloned()
            .unwrap_or(Ty::String);

        let err_ty = self.parse_error_ty();
        Ok(Some(self.result_ty(t_start, err_ty)))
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
            self.record_session_builtin_ref(Builtin::RecordToMap.name());
            let arg_ty = self.infer(arg, eff)?;
            let val_ty = self.fresh_ty_var(VarKind::Any);
            let req = self.fresh_record_var_checked(
                RecordConstraint::homogeneous(val_ty.clone()),
                &arg.span,
            )?;
            self.unify(&arg_ty, &req, &arg.span)?;
            return Ok(Ty::Map(Box::new(Ty::String), Box::new(val_ty)));
        }

        // Static Leijen Scoped Labels record merge (`record-merge override base`,
        // data-last matching `map-merge` so `base |> record-merge override` works):
        if let SST::Base(Base::Call(inner_fun, override_arg)) = &fun.item {
            if let SST::Base(Base::Builtin(Builtin::RecordMerge)) = &inner_fun.item {
                self.record_session_builtin_ref(Builtin::RecordMerge.name());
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

        // Static heterogeneous typing for compiler-internal `__grammar-reduce-flat`:
        if let Some(ty) = self.try_infer_grammar_reduce_flat_call(fun, arg, eff, span)? {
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
                self.drain_active_tuple_indices(span)?;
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
                    if let Some(widened) = self.widen_set_types_deep_opt(&arg_ty) {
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
                    if let Some(widened) = self.widen_set_types_deep_opt(&arg_ty) {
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
            self.drain_active_tuple_indices(span)?;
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
        self.drain_active_tuple_indices(span)?;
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
            start_depth: usize,
            visited: &mut super::walk::TyDagVisited,
        ) -> bool {
            if start_depth > 64 {
                return true;
            }
            let opts = super::walk::TyDagWalkOpts::default_depth()
                .with_max_depth(Some(64 - start_depth))
                .with_effect_rows(true);
            let mut steps = 0usize;
            super::walk::visit_ty_dag_raw(
                &u.arena,
                vec![super::walk::TyDagWork::Ty(ty)],
                opts,
                &mut visited.ty_vars,
                &mut visited.row_vars,
                &mut steps,
                || core::ops::ControlFlow::Break(true),
                |ev| match ev {
                    super::walk::TyDagEvent::EffectRowTail(rv, _) if rv == target => {
                        core::ops::ControlFlow::Break(true)
                    }
                    _ => core::ops::ControlFlow::Continue(()),
                },
            )
            .unwrap_or(false)
        }

        struct PolarityScanCtx<'a> {
            target: crate::common::RowVarId,
            pos: bool,
            non_cov: bool,
            visited_pol: HashSet<(TyVarId, bool)>,
            visited_row_pol: HashSet<(RowVarId, bool)>,
            visited_eff: &'a mut super::walk::TyDagVisited,
        }

        impl PolarityScanCtx<'_> {
            fn scan(&mut self, u: &Unifier, ty: &Ty, covariant: bool, depth: usize) {
                if self.non_cov {
                    return;
                }
                if depth > 64 {
                    self.non_cov = true;
                    return;
                }
                match ty {
                    Ty::Var(id) => {
                        let mut cur_id = *id;
                        loop {
                            if !self.visited_pol.insert((cur_id, covariant)) {
                                return;
                            }
                            match u.arena.ty_vars.get(cur_id.0) {
                                Some(super::TyVarState::Link(Ty::Var(next))) => cur_id = *next,
                                Some(super::TyVarState::Link(target_ty)) => {
                                    self.scan(u, target_ty, covariant, depth + 1);
                                    return;
                                }
                                Some(super::TyVarState::Unbound {
                                    record: Some(rc), ..
                                }) => {
                                    for ft in rc.fields.values() {
                                        self.scan(u, ft, covariant, depth + 1);
                                    }
                                    if let Some(ref h) = rc.homogeneous {
                                        self.scan(u, h, covariant, depth + 1);
                                    }
                                    return;
                                }
                                _ => return,
                            }
                        }
                    }
                    Ty::Function { arg, ret, effect } => {
                        if u.flatten_effect_row(effect).1 == Some(self.target) {
                            if covariant {
                                self.pos = true;
                            } else {
                                self.non_cov = true;
                                return;
                            }
                        }
                        self.scan(u, arg, !covariant, depth + 1);
                        self.scan(u, ret, covariant, depth + 1);
                    }
                    Ty::Neg(inner) => self.scan(u, inner, !covariant, depth + 1),
                    Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            self.scan(u, x, covariant, depth + 1);
                        }
                    }
                    Ty::List(e) | Ty::Set(e) => self.scan(u, e, covariant, depth + 1),
                    Ty::Map(k, v) => {
                        if ty_contains_eff_rv(u, k, self.target, depth + 1, self.visited_eff) {
                            self.non_cov = true;
                            return;
                        }
                        self.scan(u, v, covariant, depth + 1);
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        let mut cur_row = row;
                        loop {
                            if self.non_cov {
                                break;
                            }
                            match cur_row {
                                FieldRow::Empty => break,
                                FieldRow::Extend { ty: ft, tail, .. } => {
                                    self.scan(u, ft, covariant, depth + 1);
                                    cur_row = tail;
                                }
                                FieldRow::Var(rv) => {
                                    if !self.visited_row_pol.insert((*rv, covariant)) {
                                        break;
                                    }
                                    match u.arena.row_vars.get(rv.0) {
                                        Some(super::RowVarState::LinkField(next)) => cur_row = next,
                                        Some(super::RowVarState::UnboundField {
                                            homogeneous: Some(h),
                                            ..
                                        }) => {
                                            self.scan(u, h, covariant, depth + 1);
                                            break;
                                        }
                                        _ => break,
                                    }
                                }
                            }
                        }
                    }
                    Ty::Named(ref name, ref args) => {
                        let variances = u.adt_param_variances_cached(name);
                        if variances.len() == args.len() {
                            for (arg, var) in args.iter().zip(variances) {
                                match var {
                                    super::hybrid::Variance::Bivariant => {}
                                    super::hybrid::Variance::Covariant => {
                                        self.scan(u, arg, covariant, depth + 1);
                                    }
                                    super::hybrid::Variance::Contravariant => {
                                        self.scan(u, arg, !covariant, depth + 1);
                                    }
                                    super::hybrid::Variance::Invariant => {
                                        if ty_contains_eff_rv(
                                            u,
                                            arg,
                                            self.target,
                                            depth + 1,
                                            self.visited_eff,
                                        ) {
                                            self.non_cov = true;
                                        }
                                    }
                                }
                            }
                        } else if args.iter().any(|a| {
                            ty_contains_eff_rv(u, a, self.target, depth + 1, self.visited_eff)
                        }) {
                            self.non_cov = true;
                        }
                    }
                    Ty::EffectHandle { arg, ret, .. }
                        if ty_contains_eff_rv(u, arg, self.target, depth + 1, self.visited_eff)
                            || ty_contains_eff_rv(
                                u,
                                ret,
                                self.target,
                                depth + 1,
                                self.visited_eff,
                            ) =>
                    {
                        self.non_cov = true;
                    }
                    _ => {}
                }
            }
        }

        if !candidates.is_empty() {
            let _ = self.ensure_variance_table();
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
            let mut visited_eff = super::walk::TyDagVisited::default();
            if ty_contains_eff_rv(self, arg_ty, rv, 0, &mut visited_eff) {
                continue;
            }
            let escaped_ty = (0..ty_vars_before.min(self.arena.ty_vars.len())).any(|i| {
                match self.arena.ty_vars.get(i) {
                    Some(
                        super::TyVarState::Link(_)
                        | super::TyVarState::Unbound {
                            record: Some(_), ..
                        },
                    ) => ty_contains_eff_rv(self, &Ty::Var(TyVarId(i)), rv, 0, &mut visited_eff),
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
                    Some(
                        super::RowVarState::LinkField(_)
                        | super::RowVarState::UnboundField {
                            homogeneous: Some(_),
                            ..
                        },
                    ) => ty_contains_eff_rv(
                        self,
                        &Ty::Record(FieldRow::Var(RowVarId(i))),
                        rv,
                        0,
                        &mut visited_eff,
                    ),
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
                        || ty_contains_eff_rv(self, &wc.ty, rv, 0, &mut visited_eff)
                })
            }) || self.traits.smartmatch_stack.iter().any(|frame| {
                frame.iter().any(|sm| {
                    self.flatten_effect_row(&sm.eff).1 == Some(rv)
                        || ty_contains_eff_rv(self, &sm.lhs_ty, rv, 0, &mut visited_eff)
                        || ty_contains_eff_rv(self, &sm.rhs_ty, rv, 0, &mut visited_eff)
                })
            }) || self.traits.tuple_index_stack.iter().any(|frame| {
                frame.iter().any(|ti| {
                    !self.traits.solved_tuple_indices.contains_key(&ti.id)
                        && (ty_contains_eff_rv(self, &ti.target_ty, rv, 0, &mut visited_eff)
                            || ty_contains_eff_rv(self, &ti.elem_ty, rv, 0, &mut visited_eff))
                })
            });
            if in_wanted {
                continue;
            }
            let mut scan_ctx = PolarityScanCtx {
                target: rv,
                pos: self.flatten_effect_row(fn_eff).1 == Some(rv),
                non_cov: false,
                visited_pol: HashSet::new(),
                visited_row_pol: HashSet::new(),
                visited_eff: &mut visited_eff,
            };
            scan_ctx.scan(self, fn_ret, true, 0);
            if scan_ctx.pos && !scan_ctx.non_cov {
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
                self.drain_active_tuple_indices(span)?;
                Ok(Ty::Bool)
            }
            BinOp::SmartMatch => {
                let id = self.alloc_constraint_id();
                let sm = super::DeferredSmartMatch {
                    id,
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
                crate::compiler::elaborate::collect_pattern_syms(&pat.item, out);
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

#[cfg(test)]
mod w12a_infer_tests {
    use super::*;
    use crate::common::{Source, Span};
    use crate::compiler::hoist::HoistMeta;
    use crate::compiler::unify::traits::DeferredSmartMatch;
    use crate::compiler::unify::TyVarState;

    #[test]
    fn w12a_clamp_wanted_from_compaction_safe_smartmatch_id_filtering() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Push two earlier DeferredSmartMatch entries at outer level 0.
        for _ in 0..2 {
            let id = u.alloc_constraint_id();
            let lhs_ty = u.fresh_ty_var(VarKind::Any);
            let rhs_ty = u.fresh_ty_var(VarKind::Any);
            if let Some(frame) = u.traits.smartmatch_stack.last_mut() {
                frame.push(DeferredSmartMatch {
                    id,
                    lhs_ty,
                    rhs_ty,
                    eff: EffectRow::Empty,
                    span: span.clone(),
                    lhs_span: span.clone(),
                    rhs_span: span.clone(),
                });
            }
        }

        // Snapshot monotonic constraint id before inner scope work.
        let prev_constraint_id = u.traits.next_constraint_id;

        // Simulate compaction removing the two earlier entries from the stack.
        if let Some(frame) = u.traits.smartmatch_stack.last_mut() {
            frame.clear();
        }

        // Push a newly created DeferredSmartMatch at inner level 1.
        u.arena.level += 1;
        let inner_var = u.fresh_ty_var(VarKind::Any);
        let inner_rhs = u.fresh_ty_var(VarKind::Any);
        let new_id = u.alloc_constraint_id();
        if let Some(frame) = u.traits.smartmatch_stack.last_mut() {
            frame.push(DeferredSmartMatch {
                id: new_id,
                lhs_ty: inner_var.clone(),
                rhs_ty: inner_rhs.clone(),
                eff: EffectRow::Empty,
                span: span.clone(),
                lhs_span: span.clone(),
                rhs_span: span.clone(),
            });
        }
        u.arena.level -= 1;

        // `clamp_wanted_from` must filter by monotonic `id >= prev_constraint_id`,
        // not by stale slice index `prev_sm_len == 2`, so `inner_var` is clamped to 0.
        u.clamp_wanted_from(prev_constraint_id, &span)
            .expect("clamp_wanted_from must succeed");

        let Ty::Var(lhs_id) = inner_var else { unreachable!() };
        let Ty::Var(rhs_id) = inner_rhs else { unreachable!() };
        let level_of = |id: TyVarId| match u.arena.ty_vars.get(id.0) {
            Some(TyVarState::Unbound { level, .. }) => *level,
            other => panic!("expected Unbound var, got {:?}", other),
        };
        assert_eq!(
            level_of(lhs_id),
            0,
            "newly added DeferredSmartMatch lhs var must be clamped even after earlier compaction"
        );
        assert_eq!(
            level_of(rhs_id),
            0,
            "newly added DeferredSmartMatch rhs var must be clamped even after earlier compaction"
        );
    }

    #[test]
    fn w12a_builtin_map_get_in_and_assoc_in_have_no_unconstrained_output_vars() {
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // `Builtin::MapGetIn` must be `List[k] -> Map[k, v] -> Option[v]`.
        let get_in_ty = u.infer_builtin(Builtin::MapGetIn);
        let Ty::Function { arg: p1, ret: r1, .. } = get_in_ty else {
            panic!("expected function type for MapGetIn, got {:?}", get_in_ty);
        };
        let Ty::List(k_list) = *p1 else {
            panic!("expected List[k] first arg for MapGetIn, got {:?}", p1);
        };
        let Ty::Function { arg: p2, ret: r2, .. } = *r1 else {
            panic!("expected second arrow for MapGetIn, got {:?}", r1);
        };
        let Ty::Map(k_map, v_map) = *p2 else {
            panic!("expected Map[k, v] second arg for MapGetIn, got {:?}", p2);
        };
        let opt_val_ty = match *r2 {
            Ty::Named(ref opt_name, ref opt_args) => {
                assert_eq!(opt_name, "Option");
                assert_eq!(opt_args.len(), 1);
                opt_args[0].clone()
            }
            Ty::Variant(ref row) => {
                let (fields, _) = u.flatten_field_row(row);
                fields
                    .get("Some")
                    .cloned()
                    .expect("Variant Option must contain Some constructor")
            }
            other => panic!("expected Option[v] return for MapGetIn, got {:?}", other),
        };
        assert_eq!(*k_list, *k_map, "MapGetIn path key must match map key");
        assert_eq!(
            opt_val_ty, *v_map,
            "MapGetIn return must be Option[v], not an unconstrained output variable"
        );

        // `Builtin::MapAssocIn` must be `List[k] -> v -> Map[k, v] -> Map[k, v]`.
        let assoc_in_ty = u.infer_builtin(Builtin::MapAssocIn);
        let Ty::Function { arg: ap1, ret: ar1, .. } = assoc_in_ty else {
            panic!("expected function type for MapAssocIn");
        };
        let Ty::List(ak_list) = *ap1 else {
            panic!("expected List[k] first arg for MapAssocIn");
        };
        let Ty::Function { arg: ap2, ret: ar2, .. } = *ar1 else {
            panic!("expected second arrow for MapAssocIn");
        };
        let Ty::Function { arg: ap3, ret: ar3, .. } = *ar2 else {
            panic!("expected third arrow for MapAssocIn");
        };
        let Ty::Map(ak_in, av_in) = *ap3 else {
            panic!("expected Map[k, v] third arg for MapAssocIn");
        };
        let Ty::Map(ak_out, av_out) = *ar3 else {
            panic!("expected Map[k, v] return for MapAssocIn");
        };
        assert_eq!(*ak_list, *ak_in);
        assert_eq!(*ak_in, *ak_out);
        assert_eq!(*ap2, *av_in);
        assert_eq!(
            *av_in, *av_out,
            "MapAssocIn return map value must match input value variable"
        );
    }

    #[test]
    fn w12a_nested_map_path_typing_positive_and_negative_cases() {
        let eval_ok = |code: &str| -> String {
            let mut host = crate::Host::sandbox(2_000_000);
            let bc = host
                .compile_bytecode(Source::source(code))
                .unwrap_or_else(|e| panic!("expected snippet to compile:\n{}\nerror: {}", code, e));
            let val = host
                .run_bytecode(bc)
                .unwrap_or_else(|e| panic!("expected snippet to run:\n{}\nerror: {}", code, e));
            format!("{}", val)
        };
        let must_fail = |code: &str, label: &str| {
            let host = crate::Host::sandbox(2_000_000);
            let res = host.compile_bytecode(Source::source(code));
            assert!(
                res.is_err(),
                "{} must be rejected at compile time:\n{}",
                label,
                code
            );
        };

        // 1. Empty path `[]`: sound root-map return for get-in, identity map for assoc-in/update-in.
        assert_eq!(
            eval_ok("x :: Option[Map[Keyword, Int]] = get-in [] { :a 1 }\nx"),
            "Some { :a: 1 }"
        );
        assert_eq!(
            eval_ok("x :: Map[Keyword, Int] = assoc-in [] 99 { :a 1 }\nx"),
            "{ :a: 1 }"
        );
        assert_eq!(
            eval_ok("x :: Map[Keyword, Int] = update-in [] { :z 0 } (m -> m) { :a 1 }\nx"),
            "{ :a: 1 }"
        );
        must_fail(
            "x :: Option[Int] = get-in [] { :a 1 }\nx",
            "empty-path get-in returning Option[Int]",
        );

        // 2. 3-segment literal paths `[:a, :b, :c]`: sound peeling, widening, and rejection of mismatches.
        assert_eq!(
            eval_ok("get-in [:a, :b, :c] { :a { :b { :c 42 } } } |> map-option inc"),
            "Some 43"
        );
        assert_eq!(
            eval_ok("assoc-in [:a, :b, :c] 99 { :a { :b { :c 1 } } } |> get-in [:a, :b, :c]"),
            "Some 99"
        );
        assert_eq!(
            eval_ok("update-in [:a, :b, :c] 0 inc { :a { :b { :c 41 } } } |> get-in [:a, :b, :c]"),
            "Some 42"
        );
        assert_eq!(
            eval_ok("assoc-in [:a, :b, :c] 99 { :a { :b { 1 2 } } } |> get-in [:a, :b, :c]"),
            "Some 99"
        );
        must_fail(
            "x :: Option[String] = get-in [:a, :b, :c] { :a { :b { :c 42 } } }\nx",
            "3-segment get-in type mismatch",
        );
        must_fail(
            "f :: Map[Keyword, not Int] -> Option[String]\nf = m -> get-in [:a, :b, :c] m\nf",
            "3-segment get-in unsafeCoerce through negated value that may be a Map",
        );
        must_fail(
            "f :: Map[Keyword, not Int] -> Map[Keyword, not Int]\nf = m -> assoc-in [:a, :b, :c] 1 m\nf",
            "3-segment assoc-in through negated value that may be a Map",
        );
        must_fail(
            "f :: Map[Keyword, a] -> Option[String]\nf = m -> get-in [:a, :b, :c] m\nf { :a { :b { :c 42 } } }",
            "3-segment get-in specialization rejecting Int leaf",
        );

        // Direct unit check: rigid `Ty::Skolem` inside a Map value is rejected by
        // `peel_nested_map_value` (3-segment and dynamic) and `widen_nested_map_ty`.
        {
            let src = Source::source("");
            let span = Span::point(&src, 0);
            let meta = HoistMeta::default();
            let mut u = Unifier::new(&meta);
            let sk_map = Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Skolem(1, "a".to_string())));
            assert!(
                u.peel_nested_map_value(&sk_map, Some(3), &Ty::Keyword, &span, &span)
                    .is_err(),
                "3-segment peel_nested_map_value must reject rigid Ty::Skolem value"
            );
            assert!(
                u.peel_nested_map_value(&sk_map, None, &Ty::Keyword, &span, &span)
                    .is_err(),
                "dynamic peel_nested_map_value must reject rigid Ty::Skolem value"
            );
            assert!(
                u.widen_nested_map_ty(&sk_map, 3, &Ty::Keyword, &Ty::Int, &span)
                    .is_err(),
                "3-segment widen_nested_map_ty must reject rigid Ty::Skolem value"
            );
        }

        // 3. Dynamic paths: get-in on concrete closed maps includes root map for `[]`;
        //    polymorphic/negated dynamic get-in and all dynamic assoc-in/update-in are rejected.
        assert_eq!(
            eval_ok(
                "f :: List[Keyword] -> Map[Keyword, Map[Keyword, Int]] -> Option[Map[Keyword, Map[Keyword, Int]] | Map[Keyword, Int] | Int]\n\
                 f = p m -> get-in p m\n\
                 f [:a, :b] { :a { :b 42 } }"
            ),
            "Some 42"
        );
        must_fail(
            "f :: List[Keyword] -> Map[Keyword, Int] -> Option[Int]\nf = p m -> get-in p m\nf",
            "dynamic get-in omitting root map for empty runtime path",
        );
        must_fail(
            "f :: List[Keyword] -> Map[Keyword, not Int] -> Option[String]\nf = p m -> get-in p m\nf",
            "dynamic get-in on negated map value that may be a Map",
        );
        must_fail(
            "p = [:a, :b]\nassoc-in p 1 { :a { :b 2 } }",
            "dynamic assoc-in",
        );
        must_fail(
            "p = [:a, :b]\nupdate-in p 0 inc { :a { :b 2 } }",
            "dynamic update-in",
        );

        // 4. Partial application on static literal paths works soundly; partial dynamic
        //    and bare unapplied references are rejected.
        assert_eq!(
            eval_ok("g1 = get-in [:a]\ng1 { :a 10 } |> map-option inc"),
            "Some 11"
        );
        assert_eq!(
            eval_ok("g0 = get-in []\ng0 { :a 10 }"),
            "Some { :a: 10 }"
        );
        assert_eq!(
            eval_ok("g3 = get-in [:a, :b, :c]\ng3 { :a { :b { :c 7 } } } |> map-option inc"),
            "Some 8"
        );
        assert_eq!(
            eval_ok("a1 = assoc-in [:a]\na1 99 { :a 1 } |> get-in [:a]"),
            "Some 99"
        );
        assert_eq!(
            eval_ok("a2 = assoc-in [:a, :b] 55\na2 { :a { :b 1 } } |> get-in [:a, :b]"),
            "Some 55"
        );
        assert_eq!(
            eval_ok("u1 = update-in [:a]\nu1 0 inc { :a 4 } |> get-in [:a]"),
            "Some 5"
        );
        assert_eq!(
            eval_ok("u2 = update-in [:a, :b] 0 inc\nu2 { :a { :b 4 } } |> get-in [:a, :b]"),
            "Some 5"
        );
        must_fail(
            "g = get-in [:a]\nx :: Option[String] = g { :a 10 }\nx",
            "partial get-in [:a] type mismatch",
        );
        must_fail(
            "p = [:a]\nget-in p",
            "1-arg partial dynamic get-in",
        );
        must_fail(
            "p = [:a]\nassoc-in p",
            "1-arg partial dynamic assoc-in",
        );
        must_fail("f = get-in\nf", "bare unapplied get-in");
        must_fail("f = std.map.get-in\nf", "bare unapplied std.map.get-in");
        must_fail("f = assoc-in\nf", "bare unapplied assoc-in");
        must_fail("f = update-in\nf", "bare unapplied update-in");

        // 5. Module re-export preserves static literal-path typing and blocks bare escape.
        assert_eq!(
            eval_ok(
                "m = mod do\n\
                     @pub use std.map.{ get-in, assoc-in, update-in }\n\
                 end\n\
                 m.get-in [:a, :b] { :a { :b 5 } } |> map-option inc"
            ),
            "Some 6"
        );
        must_fail(
            "m = mod do\n\
                 @pub use std.map.{ get-in }\n\
             end\n\
             x = m.get-in\n\
             x",
            "bare unapplied re-exported m.get-in",
        );

        // 6. Structural module record types exclude `std.map` path combinators
        //    (kinds 1..=3) so first-class module passing and record pattern
        //    destructuring cannot extract an unsound 1-level HM scheme, while
        //    direct calls, `use` imports, `std.json.get-in`, and `std.ii.get-in`
        //    continue working cleanly.
        assert_eq!(
            eval_ok("std.map.get-in [:a] { :a 10 } |> map-option inc"),
            "Some 11"
        );
        assert_eq!(
            eval_ok("use std.map as sm\nsm.get-in [:a, :b] { :a { :b 20 } } |> map-option inc"),
            "Some 21"
        );
        assert_eq!(
            eval_ok("use std.map.{ get-in as gi }\ngi [:a] { :a 30 } |> map-option inc"),
            "Some 31"
        );
        assert_eq!(
            eval_ok(
                "use std.json.{ parse, get-in }\n\
                 match parse \"{\\\"a\\\": \\\"ok\\\"}\" do\n\
                     | Ok j -> match get-in [\"a\"] j do | Some (Json-Str s) -> s | _ -> \"\" end\n\
                     | Err _ -> \"\"\n\
                 end"
            ),
            "ok"
        );
        assert_eq!(
            eval_ok(
                "use std.ii.{ parse, get-in }\n\
                 match parse \"{ :a 9 }\" do\n\
                     | Ok v -> match get-in [II-Keyword :a] v do | Some (II-Int n) -> n | _ -> 0 end\n\
                     | Err _ -> 0\n\
                 end"
            ),
            "9"
        );
        must_fail(
            "id = x -> x\n\
             m = id std.map\n\
             x :: Option[Int] = m.get-in [] { :a 1 }\n\
             x",
            "extracting std.map.get-in through id std.map",
        );
        must_fail(
            "extract = r -> r.get-in\n\
             g = extract std.map\n\
             x :: Option[Int] = g [] { :a 1 }\n\
             x",
            "extracting std.map.get-in through polymorphic record projection",
        );
        must_fail(
            "match std.map do\n\
                 | { get-in = g } -> (g [] { :a 1 }) :: Option[Int]\n\
                 | _ -> None\n\
             end",
            "destructuring std.map.get-in via record pattern",
        );
        must_fail(
            "id = x -> x\n\
             m = id std.map\n\
             r :: Map[Keyword, Int] = m.assoc-in [:a, :b] 1 { :a 2 }\n\
             r",
            "extracting multi-segment std.map.assoc-in through id std.map",
        );
        must_fail(
            "id = x -> x\n\
             u = mod do\n\
                 @pub use std.map.{ get-in, assoc-in, update-in }\n\
             end\n\
             x :: Option[Int] = (id u).get-in [] { :a 1 }\n\
             x",
            "extracting re-exported get-in through id on user module",
        );
        must_fail(
            "extract = r -> r.update-in\n\
             u = mod do\n\
                 @pub use std.map.{ update-in }\n\
             end\n\
             extract u",
            "extracting re-exported update-in through record projection",
        );
        must_fail(
            "u = mod do\n\
                 @pub use std.map.{ assoc-in }\n\
             end\n\
             match u do\n\
                 | { assoc-in = f } -> f [:a, :b] 1 { :a 2 }\n\
                 | _ -> {}\n\
             end",
            "destructuring re-exported assoc-in via record pattern",
        );
    }

    #[test]
    fn w12a_widen_nested_map_ty_pre_debits_deep_key_replication() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();

        // Build a wide key type whose cost (~1,500 nodes) fits easily in a
        // single resolution, yet replicating it `depth - 1 = 199` times would
        // exceed `MAX_UNIFY_STEPS` (~298,500 > 200,000).
        let big_key = Ty::Tuple((0..1_500).map(|_| Ty::Int).collect());
        let big_key_cost = super::super::cost::ty_cost_capped(&big_key, usize::MAX);
        assert!(big_key_cost >= 1_500);

        // 1. Non-map scalar value fallback arm fails closed before cloning `big_key` 199x.
        {
            let mut u = Unifier::new(&meta);
            let map_ty = Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Int));
            let err = u
                .widen_nested_map_ty(&map_ty, 200, &big_key, &Ty::String, &span)
                .expect_err("deep key replication in non-map fallback must fail closed");
            assert!(
                err.to_string().contains("unification complexity limit"),
                "unexpected error: {}",
                err
            );
        }

        // 2. Non-map `Ty::Union` fallback arm (`found_map == false`) also fails closed.
        {
            let mut u = Unifier::new(&meta);
            let union_val = Ty::union(vec![Ty::Int, Ty::Bool]);
            let map_ty = Ty::Map(Box::new(Ty::Keyword), Box::new(union_val));
            let err = u
                .widen_nested_map_ty(&map_ty, 200, &big_key, &Ty::String, &span)
                .expect_err("deep key replication in non-map union fallback must fail closed");
            assert!(
                err.to_string().contains("unification complexity limit"),
                "unexpected error: {}",
                err
            );
        }

        // 3. Moderate key type under a low remaining budget fails closed before cloning.
        let mod_key = Ty::Tuple((0..120).map(|_| Ty::Keyword).collect());
        let mod_key_cost = super::super::cost::ty_cost_capped(&mod_key, usize::MAX);
        {
            let mut u = Unifier::new(&meta);
            u.limits.unify_steps = super::super::MAX_UNIFY_STEPS - 1_000;
            let map_ty = Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Int));
            let err = u
                .widen_nested_map_ty(&map_ty, 20, &mod_key, &Ty::String, &span)
                .expect_err("low remaining budget must reject key replication before cloning");
            assert!(
                err.to_string().contains("unification complexity limit"),
                "unexpected error: {}",
                err
            );
        }

        // 4. Sufficient budget succeeds and charges at least `key_cost * (depth - 1)`.
        {
            let mut u = Unifier::new(&meta);
            let map_ty = Ty::Map(Box::new(Ty::Keyword), Box::new(Ty::Int));
            let widened = u
                .widen_nested_map_ty(&map_ty, 4, &mod_key, &Ty::String, &span)
                .expect("moderate nested widening must succeed with full budget");
            assert!(matches!(widened, Ty::Map(_, _)));
            assert!(
                u.limits.unify_steps >= mod_key_cost * 3,
                "expected unify_steps ({}) >= key_cost * (depth - 1) ({})",
                u.limits.unify_steps,
                mod_key_cost * 3
            );
        }

        // 5. `widen_resolved_ty_with_metered` meters union member deduplication
        //    and fails closed under tight remaining budget.
        {
            let mut u = Unifier::new(&meta);
            let wide_union = Ty::Union(
                (0..64)
                    .map(|i| Ty::Named(format!("Tag{}", i), Vec::new()))
                    .collect(),
            );
            u.limits.unify_steps = super::super::MAX_UNIFY_STEPS - 20;
            let err = u
                .widen_resolved_ty_with_metered(wide_union, Ty::String, &span)
                .expect_err("widen_resolved_ty_with_metered must fail closed under tight budget");
            assert!(
                err.to_string().contains("unification complexity limit"),
                "unexpected error: {}",
                err
            );
        }
    }

    #[test]
    fn w12c_grammar_reduce_flat_fail_closed_and_order_independent_proto_join() {
        use crate::construct::symbol::UniqueSymbol;

        let src = Source::source("");
        let sp = Span::point(&src, 0);
        let meta = HoistMeta::default();

        let sst_sym = |id: usize| Spanned::new(SST::Base(Base::Symbol(UniqueSymbol(id))), sp.clone());
        let sst_str = |s: &str| Spanned::new(SST::Base(Base::Lit(Lit::String(s.to_string()))), sp.clone());
        let sst_int = |n: i64| Spanned::new(SST::Base(Base::Lit(Lit::Integer(n))), sp.clone());
        let sst_bool = |b: bool| Spanned::new(SST::Base(Base::Lit(Lit::Boolean(b))), sp.clone());
        let sst_list = |xs: Vec<Spanned<SST>>| Spanned::new(SST::Base(Base::List(xs)), sp.clone());
        let sst_tuple = |xs: Vec<Spanned<SST>>| Spanned::new(SST::Base(Base::Tuple(xs)), sp.clone());
        let sst_call = |f: Spanned<SST>, a: Spanned<SST>| {
            Spanned::new(SST::Base(Base::Call(Box::new(f), Box::new(a))), sp.clone())
        };

        let mk_call = |g_sym: usize, start: &str, red_sym: usize, plan_sst: Spanned<SST>| {
            let b = Spanned::new(SST::Base(Base::Builtin(Builtin::GrammarReduceFlat)), sp.clone());
            let f1 = sst_call(b, sst_sym(g_sym));
            let f2 = sst_call(f1, sst_str(start));
            let f3 = sst_call(f2, sst_sym(red_sym));
            let fun = sst_call(f3, plan_sst);
            let input = sst_str("42");
            (fun, input)
        };

        let mk_ctx_fn = |u: &mut Unifier, ret: Ty| -> Ty {
            let arg = u.fresh_ty_var(VarKind::Any);
            Ty::Function {
                arg: Box::new(arg),
                ret: Box::new(ret),
                effect: EffectRow::Empty,
            }
        };

        let mk_grammar_ty = |rules: &[&str]| -> Ty {
            let mut fields = BTreeMap::new();
            for &r in rules {
                fields.insert(r.to_string(), Ty::Regex);
            }
            Ty::Record(FieldRow::from_fields(fields, None))
        };

        // 1. Non-literal schema plan symbol must fail closed (never forge polymorphic Result[a, Parse-Error]).
        {
            let mut u = Unifier::new(&meta);
            let g_sym = UniqueSymbol(1);
            let red_sym = UniqueSymbol(2);
            let plan_sym = UniqueSymbol(3);

            u.scopes
                .env
                .insert(g_sym, Scheme::mono(mk_grammar_ty(&["num"])));
            let mut red_fields = BTreeMap::new();
            red_fields.insert("num".to_string(), mk_ctx_fn(&mut u, Ty::Int));
            u.scopes.env.insert(
                red_sym,
                Scheme::mono(Ty::Record(FieldRow::from_fields(red_fields, None))),
            );
            let plan_ty = Ty::List(Box::new(Ty::Tuple(vec![
                Ty::String,
                Ty::Int,
                Ty::Bool,
                Ty::List(Box::new(Ty::String)),
                Ty::List(Box::new(Ty::Tuple(vec![Ty::String, Ty::Int]))),
                Ty::List(Box::new(Ty::Tuple(vec![Ty::String, Ty::String, Ty::Int]))),
            ])));
            u.scopes.env.insert(plan_sym, Scheme::mono(plan_ty));

            let (fun, input) = mk_call(1, "num", 2, sst_sym(3));
            let err = u
                .try_infer_grammar_reduce_flat_call(&fun, &input, &EffectRow::Empty, &sp)
                .expect_err("non-literal schema plan must fail closed");
            assert!(
                err.to_string().contains("static literal schema plan"),
                "unexpected error for non-literal schema plan: {}",
                err
            );
        }

        // Helper running `try_infer_grammar_reduce_flat_call` on a `proto` rule `lit`
        // with the given ordered `(variant_name, variant_return_ty)` list.
        let infer_proto_variants = |variants: Vec<(&str, Ty)>| -> Result<Ty, Syntax> {
            let mut u = Unifier::new(&meta);
            let g_sym = UniqueSymbol(10);
            let red_sym = UniqueSymbol(11);

            let mut rule_names: Vec<&str> = vec!["lit"];
            let mut red_fields = BTreeMap::new();
            let mut pv_asts = Vec::new();
            let mut plan_items = Vec::new();

            for (vname, vret) in &variants {
                rule_names.push(vname);
                red_fields.insert((*vname).to_string(), mk_ctx_fn(&mut u, vret.clone()));
                pv_asts.push(sst_str(vname));
                plan_items.push(sst_tuple(vec![
                    sst_str(vname),
                    sst_int(2),
                    sst_bool(false),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                ]));
            }
            plan_items.push(sst_tuple(vec![
                sst_str("lit"),
                sst_int(1),
                sst_bool(false),
                sst_list(pv_asts),
                sst_list(Vec::new()),
                sst_list(Vec::new()),
            ]));

            u.scopes
                .env
                .insert(g_sym, Scheme::mono(mk_grammar_ty(&rule_names)));
            u.scopes.env.insert(
                red_sym,
                Scheme::mono(Ty::Record(FieldRow::from_fields(red_fields, None))),
            );

            let (fun, input) = mk_call(10, "lit", 11, sst_list(plan_items));
            let ty = u
                .try_infer_grammar_reduce_flat_call(&fun, &input, &EffectRow::Empty, &sp)?
                .expect("call must match GrammarReduceFlat");
            Ok(u.resolve_ty(&ty))
        };

        // 2. Proto variants mixing concrete `Int` and explicit union supertype `Int | String`
        //    must infer identical `Result[Int | String, Parse-Error]` in either declaration order.
        let union_ty = Ty::union(vec![Ty::Int, Ty::String]);
        let res_ab = infer_proto_variants(vec![
            ("lit:sym<a>", Ty::Int),
            ("lit:sym<b>", union_ty.clone()),
        ])
        .expect("proto [Int, Int | String] must succeed");
        let res_ba = infer_proto_variants(vec![
            ("lit:sym<a>", union_ty.clone()),
            ("lit:sym<b>", Ty::Int),
        ])
        .expect("proto [Int | String, Int] must succeed");
        assert_eq!(res_ab, res_ba);
        assert!(
            res_ab.to_string().contains("Int | String")
                || res_ab.to_string().contains("String | Int"),
            "expected union result type, got {}",
            res_ab
        );

        // 3. Three-variant order independence: `[Int, String, Int | String]` and
        //    `[Int | String, Int, String]` both infer `Result[Int | String, Parse-Error]`.
        let res_3a = infer_proto_variants(vec![
            ("lit:sym<a>", Ty::Int),
            ("lit:sym<b>", Ty::String),
            ("lit:sym<c>", union_ty.clone()),
        ])
        .expect("proto [Int, String, Int | String] must succeed");
        let res_3b = infer_proto_variants(vec![
            ("lit:sym<a>", union_ty),
            ("lit:sym<b>", Ty::Int),
            ("lit:sym<c>", Ty::String),
        ])
        .expect("proto [Int | String, Int, String] must succeed");
        assert_eq!(res_3a, res_3b);
        assert_eq!(res_3a, res_ab);

        // 4. Negative control: disjoint concrete types `[Int, String]` without an explicit
        //    union supertype must fail closed identically in both orders.
        infer_proto_variants(vec![("lit:sym<a>", Ty::Int), ("lit:sym<b>", Ty::String)])
            .expect_err("proto [Int, String] must reject implicit union widening");
        infer_proto_variants(vec![("lit:sym<a>", Ty::String), ("lit:sym<b>", Ty::Int)])
            .expect_err("proto [String, Int] must reject implicit union widening");

        // 5. Omitted `start_name` absent from `rule_ret_tys` must directly infer `Ty::String`
        //    matching runtime `CompiledRulePlan::DefaultText`, even when `:sym<...>` variants
        //    exist in the grammar and schema plan.
        {
            let mut u = Unifier::new(&meta);
            let g_sym = UniqueSymbol(20);
            let red_sym = UniqueSymbol(21);
            u.scopes.env.insert(
                g_sym,
                Scheme::mono(mk_grammar_ty(&["lit", "lit:sym<a>", "lit:sym<b>"])),
            );
            let mut red_fields = BTreeMap::new();
            red_fields.insert("lit:sym<a>".to_string(), mk_ctx_fn(&mut u, Ty::Int));
            red_fields.insert("lit:sym<b>".to_string(), mk_ctx_fn(&mut u, Ty::Int));
            u.scopes.env.insert(
                red_sym,
                Scheme::mono(Ty::Record(FieldRow::from_fields(red_fields, None))),
            );
            let plan = sst_list(vec![
                sst_tuple(vec![
                    sst_str("lit:sym<a>"),
                    sst_int(2),
                    sst_bool(false),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                ]),
                sst_tuple(vec![
                    sst_str("lit:sym<b>"),
                    sst_int(2),
                    sst_bool(false),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                    sst_list(Vec::new()),
                ]),
            ]);
            let (fun, input) = mk_call(20, "lit", 21, plan);
            let ty = u
                .try_infer_grammar_reduce_flat_call(&fun, &input, &EffectRow::Empty, &sp)
                .expect("omitted start_name must infer cleanly")
                .expect("call must match GrammarReduceFlat");
            let resolved = u.resolve_ty(&ty);
            let err_ty = u.parse_error_ty();
            let expected_str = u.result_ty(Ty::String, err_ty.clone());
            let expected_int = u.result_ty(Ty::Int, err_ty);
            assert!(
                resolved.to_string().contains("Ok String"),
                "omitted start_name must infer Ok String, got {}",
                resolved
            );
            u.unify(&resolved, &expected_int, &sp)
                .expect_err("omitted start_name must not unify with Result[Int, Parse-Error]");
            u.unify(&resolved, &expected_str, &sp)
                .expect("omitted start_name must unify with Result[String, Parse-Error]");
        }

        // 6. Duplicate capture `cname` in `static_plan` must fail closed with Syntax error.
        {
            let mut u = Unifier::new(&meta);
            let g_sym = UniqueSymbol(30);
            let red_sym = UniqueSymbol(31);
            u.scopes
                .env
                .insert(g_sym, Scheme::mono(mk_grammar_ty(&["tok"])));
            let mut red_fields = BTreeMap::new();
            red_fields.insert("tok".to_string(), mk_ctx_fn(&mut u, Ty::String));
            u.scopes.env.insert(
                red_sym,
                Scheme::mono(Ty::Record(FieldRow::from_fields(red_fields, None))),
            );
            let dup_cap_plan = sst_list(vec![sst_tuple(vec![
                sst_str("tok"),
                sst_int(2),
                sst_bool(false),
                sst_list(Vec::new()),
                sst_list(vec![
                    sst_tuple(vec![sst_str("dup"), sst_int(0)]),
                    sst_tuple(vec![sst_str("dup"), sst_int(2)]),
                ]),
                sst_list(Vec::new()),
            ])]);
            let (fun, input) = mk_call(30, "tok", 31, dup_cap_plan);
            let err = u
                .try_infer_grammar_reduce_flat_call(&fun, &input, &EffectRow::Empty, &sp)
                .expect_err("duplicate capture name must fail closed");
            assert!(
                err.to_string().contains("duplicate capture"),
                "expected duplicate capture diagnostic, got: {}",
                err
            );
        }

        // 7. Duplicate subrule `fname` in `static_plan` must fail closed with Syntax error.
        {
            let mut u = Unifier::new(&meta);
            let g_sym = UniqueSymbol(40);
            let red_sym = UniqueSymbol(41);
            u.scopes
                .env
                .insert(g_sym, Scheme::mono(mk_grammar_ty(&["top", "num"])));
            let mut red_fields = BTreeMap::new();
            red_fields.insert("top".to_string(), mk_ctx_fn(&mut u, Ty::String));
            u.scopes.env.insert(
                red_sym,
                Scheme::mono(Ty::Record(FieldRow::from_fields(red_fields, None))),
            );
            let dup_sub_plan = sst_list(vec![sst_tuple(vec![
                sst_str("top"),
                sst_int(2),
                sst_bool(false),
                sst_list(Vec::new()),
                sst_list(Vec::new()),
                sst_list(vec![
                    sst_tuple(vec![sst_str("x"), sst_str("num"), sst_int(0)]),
                    sst_tuple(vec![sst_str("x"), sst_str("num"), sst_int(1)]),
                ]),
            ])]);
            let (fun, input) = mk_call(40, "top", 41, dup_sub_plan);
            let err = u
                .try_infer_grammar_reduce_flat_call(&fun, &input, &EffectRow::Empty, &sp)
                .expect_err("duplicate subrule field must fail closed");
            assert!(
                err.to_string().contains("duplicate subrule"),
                "expected duplicate subrule diagnostic, got: {}",
                err
            );
        }
    }
}
