use crate::{
    common::{
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
        ty::Ty,
    },
    compat::*,
    compiler::{exhaust, syntax::Syntax},
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{
            Base, BinOp, HandleArmMatch, MatchArm, Pattern, ProtocolDecl, ScopedHandle,
            ScopedLambda, ScopedModule, ScopedRestart, TypeDecl, TypeDeclBody, TypeExpr, UnaryOp,
            SST,
        },
    },
};

use super::{
    AdtDef, PolyTy, ProtocolDef, RecordOverlay, SimpleTy, TypeDef, TypePred, UnionChecker, VarId,
    MAX_ALIAS_DEPTH,
};

impl UnionChecker {
    pub(super) fn infer(&mut self, sst: &Spanned<SST>, eff: VarId) -> Result<SimpleTy, Syntax> {
        let span = &sst.span;
        match &sst.item {
            SST::Base(base) => match base {
                Base::Wildcard => Err(Syntax::error(
                    "`_` is a wildcard pattern and cannot be used as a value",
                    span,
                )),
                Base::Lit(lit) => Ok(match lit {
                    Lit::Unit => SimpleTy::Unit,
                    Lit::Integer(_) => SimpleTy::Int,
                    Lit::Float(_) => SimpleTy::Float,
                    Lit::Rat(_) | Lit::Decimal(_) => SimpleTy::Rat,
                    Lit::Regex(_) => SimpleTy::Regex,
                    Lit::Boolean(_) => SimpleTy::Bool,
                    Lit::String(_) => SimpleTy::String,
                }),
                Base::Symbol(sym) => {
                    let poly = self.env.get(sym).cloned().ok_or_else(|| {
                        let name = self
                            .symbol_names
                            .get(sym)
                            .map(String::as_str)
                            .unwrap_or("symbol");
                        Syntax::error(
                            &format!("Unbound variable `{}` during union type checking", name),
                            span,
                        )
                    })?;
                    Ok(self.instantiate(&poly))
                }
                Base::Label(_, name) => {
                    if let Some((payload_ty, adt_ty, is_nullary)) =
                        self.instantiate_adt_ctor(name)?
                    {
                        if is_nullary {
                            return Ok(adt_ty);
                        } else {
                            let fn_eff = self.fresh_var_id();
                            return Ok(SimpleTy::Function {
                                arg: Box::new(payload_ty),
                                ret: Box::new(adt_ty),
                                eff: fn_eff,
                            });
                        }
                    }
                    Ok(SimpleTy::Label(name.clone(), Box::new(SimpleTy::Unit)))
                }
                Base::Tuple(elems) => {
                    let mut out = Vec::with_capacity(elems.len());
                    for e in elems {
                        out.push(self.infer(e, eff)?);
                    }
                    Ok(SimpleTy::Tuple(out))
                }
                Base::List(items) => {
                    let elem = self.fresh_var();
                    for item in items {
                        let t = self.infer(item, eff)?;
                        self.constrain(&t, &elem, &item.span)?;
                    }
                    Ok(SimpleTy::List(Box::new(elem)))
                }
                Base::Record(fields) => {
                    let mut map = BTreeMap::new();
                    for (k, v) in fields {
                        map.insert(k.clone(), self.infer(v, eff)?);
                    }
                    Ok(SimpleTy::Record(map))
                }
                // Row-preserving polar record overlay `{ ..base, k1: v1, ... }`:
                // serves updated/added keys from `written` and forwards all
                // untouched keys directly to `base` — handling BOTH polymorphic
                // overrides AND brand-new field extension without HM row vars.
                Base::RecordUpdate(base, fields) => {
                    let base_ty = self.infer(base, eff)?;
                    let mut written = BTreeMap::new();
                    for (k, v) in fields {
                        written.insert(k.clone(), self.infer(v, eff)?);
                    }
                    // Verify `base` is at least a record `{}`.
                    self.constrain(&base_ty, &SimpleTy::Record(BTreeMap::new()), &base.span)?;

                    // Concrete record literal base merges eagerly in O(K);
                    // abstract/variable base installs a `RecordOverlay` preserving
                    // every untouched field across arbitrary pipeline stages.
                    if let SimpleTy::Record(mut existing) = base_ty {
                        for (k, v) in written {
                            existing.insert(k, v);
                        }
                        return Ok(SimpleTy::Record(existing));
                    }

                    let src_var = match base_ty {
                        SimpleTy::Var(v) => v,
                        other => {
                            let sv = self.fresh_var_id();
                            self.constrain(&other, &SimpleTy::Var(sv), &base.span)?;
                            sv
                        }
                    };
                    let res_var = self.fresh_var_id();
                    self.vars[res_var.0].record_overlay = Some(RecordOverlay {
                        written,
                        src: src_var,
                    });
                    Ok(SimpleTy::Var(res_var))
                }
                Base::Field(rec, field_name) => {
                    if let Some(poly) = self.lookup_module_field_scheme(rec, field_name) {
                        return Ok(self.instantiate(&poly));
                    }
                    let rec_ty = self.infer(rec, eff)?;
                    let field_ty = self.fresh_var();
                    let mut req = BTreeMap::new();
                    req.insert(field_name.clone(), field_ty.clone());
                    self.constrain(&rec_ty, &SimpleTy::Record(req), span)?;
                    Ok(field_ty)
                }
                Base::Block(stmts) => self.infer_block(stmts, eff),
                Base::Assign(pat, expr) => {
                    self.infer_assign(pat, expr, eff)?;
                    Ok(SimpleTy::Unit)
                }
                Base::DeclareMut(_, _) | Base::MutAssign(_, _) | Base::Use(_) | Base::Module(_) => {
                    Ok(SimpleTy::Unit)
                }
                Base::Effect(sym, name) => {
                    let arg = self.fresh_var();
                    let ret = self.fresh_var();
                    let ty = SimpleTy::EffectHandle {
                        name: name.clone(),
                        arg: Box::new(arg),
                        ret: Box::new(ret),
                    };
                    self.env.insert(
                        *sym,
                        PolyTy {
                            level: self.level,
                            body: ty,
                        },
                    );
                    Ok(SimpleTy::Unit)
                }
                Base::Builtin(b) => Ok(self.infer_builtin(*b)),
                Base::TypeDecl(td) => {
                    self.register_type_decl(td, span)?;
                    self.validate_type_decl(td)?;
                    self.recompute_adt_variances();
                    Ok(SimpleTy::Unit)
                }
                Base::Protocol(decl) => {
                    self.infer_protocol(decl)?;
                    Ok(SimpleTy::Unit)
                }
                Base::Extend {
                    target,
                    target_span,
                    protocol,
                    methods,
                } => {
                    self.infer_extend(target, target_span, protocol, methods, eff, span)?;
                    Ok(SimpleTy::Unit)
                }
                Base::TypeAscribe(expr, ty_expr) => {
                    let expr_ty = self.infer(expr, eff)?;
                    let ann_ty = self.lower_type_expr(ty_expr)?;
                    self.constrain(&expr_ty, &ann_ty, &ty_expr.span)?;
                    Ok(ann_ty)
                }
                Base::Raise(expr) => {
                    let _ = self.infer(expr, eff)?;
                    self.constrain(
                        &SimpleTy::EffectTag("Condition".into()),
                        &SimpleTy::Var(eff),
                        span,
                    )?;
                    Ok(SimpleTy::Bot)
                }
                Base::Warn(expr) => {
                    let _ = self.infer(expr, eff)?;
                    self.constrain(
                        &SimpleTy::EffectTag("Warning".into()),
                        &SimpleTy::Var(eff),
                        span,
                    )?;
                    Ok(SimpleTy::Unit)
                }
                Base::Defer(expr) => {
                    let _ = self.infer(expr, eff)?;
                    Ok(SimpleTy::Unit)
                }
                Base::Call(fun, arg) => self.infer_call(fun, arg, eff, span),
                Base::BinOp(op, left, right) => self.infer_binop(*op, left, right, eff, span),
                Base::UnaryOp(UnaryOp::Neg, operand) => {
                    let t = self.infer(operand, eff)?;
                    let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                    self.constrain(&t, &num, span)?;
                    Ok(t)
                }
                // True set-theoretic union on branches + flow-sensitive
                // occurrence typing for `if is-* x { ... } else { ... }`
                Base::If(cond, then_b, else_b) => self.infer_if(cond, then_b, else_b, eff),
                Base::Match(scrutinee, arms) => self.infer_match(scrutinee, arms, eff, span),
                Base::Restart { body, arms } => {
                    let res = self.fresh_var();
                    let bt = self.infer(body, eff)?;
                    self.constrain(&bt, &res, &body.span)?;
                    for arm in arms {
                        let p_ty = self.fresh_var();
                        self.bind_pattern(&arm.pattern, &p_ty)?;
                        let at = self.infer(&arm.body, eff)?;
                        self.constrain(&at, &res, &arm.body.span)?;
                    }
                    Ok(res)
                }
                Base::Handle { body, arms, .. } => {
                    let res = self.fresh_var();
                    let bt = self.infer(body, eff)?;
                    self.constrain(&bt, &res, &body.span)?;
                    for arm in arms {
                        let p_ty = self.fresh_var();
                        self.bind_pattern(&arm.pattern, &p_ty)?;
                        let at = self.infer(&arm.body, eff)?;
                        self.constrain(&at, &res, &arm.body.span)?;
                    }
                    Ok(res)
                }
            },
            SST::ScopedLambda(sl) => self.infer_lambda(sl),
            SST::ScopedDefer(sd) => {
                let _ = self.infer(&sd.body, eff)?;
                Ok(SimpleTy::Unit)
            }
            SST::ScopedModule(sm) => self.infer_module(sm, eff),
            SST::ScopedRestart(sr) => self.infer_restart(sr, eff),
            SST::ScopedHandle(sh) => self.infer_handle(sh, eff, span),
        }
    }

    fn infer_if(
        &mut self,
        cond: &Spanned<SST>,
        then_b: &Spanned<SST>,
        else_b: &Spanned<SST>,
        eff: VarId,
    ) -> Result<SimpleTy, Syntax> {
        let c_ty = self.infer(cond, eff)?;
        self.constrain(&c_ty, &SimpleTy::Bool, &cond.span)?;

        // Flow-sensitive occurrence typing: `if is-string x { ... } else { ... }`
        if let Some((sym, pred)) = extract_type_guard(cond) {
            if let Some(orig_poly) = self.env.get(&sym).cloned() {
                let orig_ty = self.instantiate(&orig_poly);
                let src_var = match orig_ty {
                    SimpleTy::Var(v) => v,
                    other => {
                        let sv = self.fresh_var_id();
                        self.constrain(&other, &SimpleTy::Var(sv), &cond.span)?;
                        sv
                    }
                };
                let then_var = self.fresh_var_id();
                self.add_include_filter(src_var, pred, then_var, &cond.span)?;
                if let Some(scalar_lb) = scalar_pred_ty(pred) {
                    self.constrain(&scalar_lb, &SimpleTy::Var(then_var), &cond.span)?;
                }

                let else_var = self.fresh_var_id();
                self.add_exclude_filter(src_var, pred, else_var, &cond.span)?;

                self.env.insert(
                    sym,
                    PolyTy {
                        level: self.level,
                        body: SimpleTy::Var(then_var),
                    },
                );
                let t_res = self.infer(then_b, eff);

                self.env.insert(
                    sym,
                    PolyTy {
                        level: self.level,
                        body: SimpleTy::Var(else_var),
                    },
                );
                let e_res = self.infer(else_b, eff);

                self.env.insert(sym, orig_poly);

                let t_ty = t_res?;
                let e_ty = e_res?;
                let res = self.fresh_var();
                self.constrain(&t_ty, &res, &then_b.span)?;
                self.constrain(&e_ty, &res, &else_b.span)?;
                return Ok(res);
            }
        }

        let t_ty = self.infer(then_b, eff)?;
        let e_ty = self.infer(else_b, eff)?;
        let res = self.fresh_var();
        self.constrain(&t_ty, &res, &then_b.span)?;
        self.constrain(&e_ty, &res, &else_b.span)?;
        Ok(res)
    }

    fn infer_block(&mut self, stmts: &[Spanned<SST>], eff: VarId) -> Result<SimpleTy, Syntax> {
        if stmts.is_empty() {
            return Ok(SimpleTy::Unit);
        }

        // Pre-register all `type` declarations in this block so mutually
        // recursive ADTs and forward type references resolve cleanly.
        let mut saw_type_decl = false;
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.register_type_decl(td, &stmt.span)?;
                saw_type_decl = true;
            }
        }
        for stmt in stmts {
            if let SST::Base(Base::TypeDecl(td)) = &stmt.item {
                self.validate_type_decl(td)?;
            }
        }
        if saw_type_decl {
            self.recompute_adt_variances();
        }

        // Pre-bind forward-referenced top-level function definitions so
        // mutually recursive functions (`even`/`odd`) typecheck cleanly.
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
                    if idx <= def_idx && !self.mutable_symbols.contains(&r) {
                        forward_syms.insert(r);
                    }
                }
            }
        }

        let outer_lvl = self.level;
        let mut forward_active = false;
        let mut remaining_forward = 0usize;
        if !forward_syms.is_empty() {
            forward_active = true;
            remaining_forward = forward_syms.len();
            self.level += 1;
            for &sym in &forward_syms {
                let placeholder = self.fresh_var();
                self.env.insert(
                    sym,
                    PolyTy {
                        level: self.level,
                        body: placeholder,
                    },
                );
            }
        }
        let mut forward_gen: Vec<(UniqueSymbol, SimpleTy)> = Vec::new();

        let mut last = SimpleTy::Unit;
        for stmt in stmts {
            if forward_active {
                if let SST::Base(Base::Assign(pat, expr)) = &stmt.item {
                    if let Some(sym) = single_pattern_sym(&pat.item) {
                        if forward_syms.contains(&sym) {
                            let existing = self.env[&sym].body.clone();
                            let rhs = self.infer(expr, eff)?;
                            if let Pattern::Typed(_, ann) = &pat.item {
                                self.ann_var_scopes.push(HashMap::new());
                                let ann_ty = self.lower_type_expr(ann);
                                self.ann_var_scopes.pop();
                                let ann_ty = ann_ty?;
                                self.constrain(&rhs, &ann_ty, &ann.span)?;
                            } else if self.strict_exports
                                && self.in_export_scope
                                && !expr_has_explicit_return_annot(expr)
                                && pat.span.source_name() != "<prelude>"
                            {
                                let name = self
                                    .symbol_names
                                    .get(&sym)
                                    .cloned()
                                    .unwrap_or_else(|| "<export>".to_string());
                                self.unannotated_exports.push((name, sym, pat.span.clone()));
                            }
                            self.constrain(&rhs, &existing, &pat.span)?;
                            if is_non_expansive(expr) {
                                forward_gen.push((sym, existing));
                            } else {
                                self.clamp_levels(&existing, outer_lvl);
                                self.env.insert(
                                    sym,
                                    PolyTy {
                                        level: outer_lvl,
                                        body: existing,
                                    },
                                );
                            }
                            remaining_forward -= 1;
                            if remaining_forward == 0 {
                                self.level = outer_lvl;
                                forward_active = false;
                                for (gsym, gty) in forward_gen.drain(..) {
                                    self.env.insert(
                                        gsym,
                                        PolyTy {
                                            level: outer_lvl,
                                            body: gty,
                                        },
                                    );
                                }
                            }
                            last = SimpleTy::Unit;
                            continue;
                        }
                    }
                }
            }
            last = self.infer(stmt, eff)?;
        }

        if forward_active {
            self.level = outer_lvl;
        }
        Ok(last)
    }

    fn infer_assign(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expr: &Spanned<SST>,
        eff: VarId,
    ) -> Result<(), Syntax> {
        // Preserve polymorphic schemes when importing via `use m.{a, b}`
        if let Pattern::Record(ref field_pats) = pat.item {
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
                let all_sym = field_pats
                    .iter()
                    .all(|(f, p)| matches!(p.item, Pattern::Symbol(_)) && schemes.contains_key(f));
                if all_sym {
                    for (field, sub_pat) in field_pats {
                        if let Pattern::Symbol(local_sym) = sub_pat.item {
                            self.env.insert(local_sym, schemes[field].clone());
                            if let SST::Base(Base::Symbol(parent_sym)) = &expr.item {
                                if let Some(sub_mod) = self
                                    .nested_module_schemes
                                    .get(parent_sym)
                                    .and_then(|m| m.get(field))
                                    .cloned()
                                {
                                    self.module_schemes.insert(local_sym, sub_mod);
                                }
                            }
                        }
                    }
                    return Ok(());
                }
            }
        }

        let single = match &pat.item {
            Pattern::Symbol(sym) => Some((*sym, None)),
            Pattern::Typed(inner, ann) => match &inner.item {
                Pattern::Symbol(sym) => Some((*sym, Some(ann))),
                _ => None,
            },
            _ => None,
        };

        if let Some((sym, ty_ann)) = single {
            let is_mut = self.mutable_symbols.contains(&sym);
            let existing = self.env.get(&sym).cloned();

            // Value Restriction on `mut`: mutable cells NEVER generalize.
            if is_mut {
                let rhs = self.infer(expr, eff)?;
                if let Some(ann) = ty_ann {
                    self.ann_var_scopes.push(HashMap::new());
                    let ann_ty = self.lower_type_expr(ann);
                    self.ann_var_scopes.pop();
                    let ann_ty = ann_ty?;
                    self.constrain(&rhs, &ann_ty, &ann.span)?;
                }
                if let Some(prev) = existing {
                    self.constrain(&rhs, &prev.body, &pat.span)?;
                } else {
                    let cell = self.fresh_var();
                    self.constrain(&rhs, &cell, &pat.span)?;
                    self.clamp_levels(&cell, self.level);
                    self.env.insert(
                        sym,
                        PolyTy {
                            level: self.level,
                            body: cell,
                        },
                    );
                }
                return Ok(());
            }

            // Re-assignment (or shadowing) of an already-bound symbol
            let non_exp = is_non_expansive(expr);
            let outer_lvl = self.level;
            if non_exp {
                self.level += 1;
            }
            self.ann_var_scopes.push(HashMap::new());
            let ann_ty = match ty_ann {
                Some(ann) => Some(self.lower_type_expr(ann)),
                None => None,
            };
            let ann_ty = match ann_ty {
                Some(Ok(t)) => Some(t),
                Some(Err(e)) => {
                    self.ann_var_scopes.pop();
                    if non_exp {
                        self.level = outer_lvl;
                    }
                    return Err(e);
                }
                None => None,
            };

            let (rhs, mod_exports, nested_exports) = match &expr.item {
                SST::ScopedModule(sm) => {
                    let res = self.infer_module_detailed(sm, eff);
                    self.ann_var_scopes.pop();
                    if non_exp {
                        self.level = outer_lvl;
                    }
                    let (t, ex, nx) = res?;
                    (t, Some(ex), Some(nx))
                }
                SST::Base(Base::Symbol(other)) => {
                    let res = self.infer(expr, eff);
                    self.ann_var_scopes.pop();
                    if non_exp {
                        self.level = outer_lvl;
                    }
                    let t = res?;
                    let ex = self.module_schemes.get(other).cloned();
                    let nx = self.nested_module_schemes.get(other).cloned();
                    (t, ex, nx)
                }
                _ => {
                    let res = self.infer(expr, eff);
                    self.ann_var_scopes.pop();
                    if non_exp {
                        self.level = outer_lvl;
                    }
                    (res?, None, None)
                }
            };

            if let Some(ann) = ann_ty {
                self.constrain(&rhs, &ann, &ty_ann.unwrap().span)?;
            }
            if let Some(prev) = existing {
                if prev.level <= outer_lvl {
                    self.constrain(&rhs, &prev.body, &pat.span)?;
                }
            }
            if !non_exp {
                self.clamp_levels(&rhs, outer_lvl);
            }
            self.env.insert(
                sym,
                PolyTy {
                    level: outer_lvl,
                    body: rhs,
                },
            );
            if self.strict_exports
                && self.in_export_scope
                && ty_ann.is_none()
                && !expr_has_explicit_return_annot(expr)
                && mod_exports.is_none()
                && pat.span.source_name() != "<prelude>"
            {
                let name = self
                    .symbol_names
                    .get(&sym)
                    .cloned()
                    .unwrap_or_else(|| "<export>".to_string());
                self.unannotated_exports.push((name, sym, pat.span.clone()));
            }
            if let Some(exports) = mod_exports {
                self.module_schemes.insert(sym, exports);
            }
            if let Some(nested) = nested_exports {
                if !nested.is_empty() {
                    self.nested_module_schemes.insert(sym, nested);
                }
            }
            return Ok(());
        }

        let non_exp = is_non_expansive(expr) && !pattern_has_mut(&pat.item, &self.mutable_symbols);
        let outer_lvl = self.level;
        if non_exp {
            self.level += 1;
        }
        let rhs = self.infer(expr, eff)?;
        if non_exp {
            self.level = outer_lvl;
        } else {
            self.clamp_levels(&rhs, outer_lvl);
        }
        self.bind_pattern_at_level(pat, &rhs, outer_lvl)
    }

    fn infer_lambda(&mut self, sl: &ScopedLambda<Spanned<SST>>) -> Result<SimpleTy, Syntax> {
        self.ann_var_scopes.push(HashMap::new());
        let arg_ty = self.fresh_var();
        if let Err(e) = self.bind_pattern(&sl.arg, &arg_ty) {
            self.ann_var_scopes.pop();
            return Err(e);
        }
        let prev_export = self.in_export_scope;
        self.in_export_scope = false;
        let body_eff = self.fresh_var_id();
        let ret_res = self.infer(&sl.body, body_eff);
        self.in_export_scope = prev_export;
        self.ann_var_scopes.pop();
        let ret_ty = ret_res?;
        Ok(SimpleTy::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty),
            eff: body_eff,
        })
    }

    fn infer_module(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: VarId,
    ) -> Result<SimpleTy, Syntax> {
        let (ty, _, _) = self.infer_module_detailed(sm, eff)?;
        Ok(ty)
    }

    fn infer_module_detailed(
        &mut self,
        sm: &ScopedModule<Spanned<SST>>,
        eff: VarId,
    ) -> Result<
        (
            SimpleTy,
            HashMap<String, PolyTy>,
            HashMap<String, HashMap<String, PolyTy>>,
        ),
        Syntax,
    > {
        let prev_export = self.in_export_scope;
        self.in_export_scope = true;
        let body_res = self.infer(&sm.body, eff);
        self.in_export_scope = prev_export;
        let _ = body_res?;
        let mut fields = BTreeMap::new();
        let mut export_schemes = HashMap::new();
        let mut nested = HashMap::new();
        for (name, unique) in &sm.exports {
            let poly = self.env.get(unique).cloned().unwrap_or_else(|| PolyTy {
                level: self.level,
                body: self.fresh_var(),
            });
            let ty = self.instantiate(&poly);
            fields.insert(name.clone(), ty);
            export_schemes.insert(name.clone(), poly);
            if let Some(sub) = self.module_schemes.get(unique).cloned() {
                nested.insert(name.clone(), sub);
            }
        }
        Ok((SimpleTy::Record(fields), export_schemes, nested))
    }

    fn lookup_module_field_scheme(&self, rec: &Spanned<SST>, field: &str) -> Option<PolyTy> {
        match &rec.item {
            SST::Base(Base::Symbol(sym)) => self
                .module_schemes
                .get(sym)
                .and_then(|m| m.get(field))
                .cloned(),
            SST::Base(Base::Field(outer, seg)) => {
                if let SST::Base(Base::Symbol(sym)) = &outer.item {
                    self.nested_module_schemes
                        .get(sym)
                        .and_then(|m| m.get(seg))
                        .and_then(|sub| sub.get(field))
                        .cloned()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn infer_call(
        &mut self,
        fun: &Spanned<SST>,
        arg: &Spanned<SST>,
        eff: VarId,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        // Direct `record-to-map`: produces exact union `Map String (T1 | T2 | ...)`
        // for concrete records and `Map String Any` for abstract records.
        if let SST::Base(Base::Builtin(Builtin::RecordToMap)) = &fun.item {
            let arg_ty = self.infer(arg, eff)?;
            self.constrain(&arg_ty, &SimpleTy::Record(BTreeMap::new()), &arg.span)?;
            let val_ty = self.record_values_union(&arg_ty, &arg.span)?;
            return Ok(SimpleTy::Map(Box::new(SimpleTy::String), Box::new(val_ty)));
        }

        // Direct `seal-protocol` validation
        if let SST::Base(Base::Builtin(Builtin::SealProtocol)) = &fun.item {
            let arg_ty = self.infer(arg, eff)?;
            match arg_ty {
                SimpleTy::ProtocolHandle(_, _) | SimpleTy::Var(_) => return Ok(SimpleTy::Unit),
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "`seal-protocol` expects a protocol handle, found `{}`",
                            self.render_ty(&other, true)
                        ),
                        &arg.span,
                    ))
                }
            }
        }

        // Direct nominal label or declared ADT constructor application
        if let SST::Base(Base::Label(_, tag)) = &fun.item {
            let arg_ty = self.infer(arg, eff)?;
            if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag)? {
                if is_nullary {
                    self.constrain(&arg_ty, &SimpleTy::Unit, &arg.span)?;
                } else {
                    self.constrain(&arg_ty, &payload_ty, &arg.span)?;
                }
                return Ok(adt_ty);
            }
            return Ok(SimpleTy::Label(tag.clone(), Box::new(arg_ty)));
        }

        let fun_ty = self.infer(fun, eff)?;
        let arg_ty = self.infer(arg, eff)?;

        if let SimpleTy::EffectHandle {
            name,
            arg: ea,
            ret: er,
        } = &fun_ty
        {
            self.constrain(&SimpleTy::EffectTag(name.clone()), &SimpleTy::Var(eff), span)?;
            self.constrain(&arg_ty, ea, &arg.span)?;
            return Ok((**er).clone());
        }

        let ret_ty = self.fresh_var();
        let expected = SimpleTy::Function {
            arg: Box::new(arg_ty),
            ret: Box::new(ret_ty.clone()),
            eff,
        };
        self.constrain(&fun_ty, &expected, span)?;
        Ok(ret_ty)
    }

    fn record_values_union(&mut self, rec_ty: &SimpleTy, span: &Span) -> Result<SimpleTy, Syntax> {
        match rec_ty {
            SimpleTy::Record(fields) => {
                if fields.is_empty() {
                    return Ok(SimpleTy::Bot);
                }
                let val_var = self.fresh_var();
                for v in fields.values() {
                    self.constrain(v, &val_var, span)?;
                }
                Ok(val_var)
            }
            SimpleTy::Var(id) => {
                if let Some(ov) = self.vars[id.0].record_overlay.clone() {
                    let src_vals = self.record_values_union(&SimpleTy::Var(ov.src), span)?;
                    if matches!(src_vals, SimpleTy::Top) {
                        return Ok(SimpleTy::Top);
                    }
                    let val_var = self.fresh_var();
                    self.constrain(&src_vals, &val_var, span)?;
                    for v in ov.written.values() {
                        self.constrain(v, &val_var, span)?;
                    }
                    return Ok(val_var);
                }
                let lbs = self.vars[id.0].lower_bounds.clone();
                if lbs.is_empty() {
                    return Ok(self.fresh_var());
                }
                let val_var = self.fresh_var();
                for lb in &lbs {
                    let sub = self.record_values_union(lb, span)?;
                    if matches!(sub, SimpleTy::Top) {
                        return Ok(SimpleTy::Top);
                    }
                    self.constrain(&sub, &val_var, span)?;
                }
                Ok(val_var)
            }
            _ => Ok(SimpleTy::Top),
        }
    }

    fn infer_binop(
        &mut self,
        op: BinOp,
        left: &Spanned<SST>,
        right: &Spanned<SST>,
        eff: VarId,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        let lt = self.infer(left, eff)?;
        let rt = self.infer(right, eff)?;
        match op {
            BinOp::Add => {
                let addable = SimpleTy::Union(vec![
                    SimpleTy::Int,
                    SimpleTy::Float,
                    SimpleTy::Rat,
                    SimpleTy::String,
                    SimpleTy::Bytes,
                    SimpleTy::List(Box::new(self.fresh_var())),
                ]);
                let res = self.fresh_homogeneous_var(span);
                self.constrain(&res, &addable, span)?;
                self.constrain(&lt, &res, &left.span)?;
                self.constrain(&rt, &res, &right.span)?;
                match (&lt, &rt) {
                    (SimpleTy::Int, _) | (_, SimpleTy::Int) => {
                        self.constrain(&res, &SimpleTy::Int, span)?;
                    }
                    (SimpleTy::Float, _) | (_, SimpleTy::Float) => {
                        self.constrain(&res, &SimpleTy::Float, span)?;
                    }
                    (SimpleTy::Rat, _) | (_, SimpleTy::Rat) => {
                        self.constrain(&res, &SimpleTy::Rat, span)?;
                    }
                    (SimpleTy::String, _) | (_, SimpleTy::String) => {
                        self.constrain(&res, &SimpleTy::String, span)?;
                    }
                    (SimpleTy::Bytes, _) | (_, SimpleTy::Bytes) => {
                        self.constrain(&res, &SimpleTy::Bytes, span)?;
                    }
                    _ => {}
                }
                Ok(res)
            }
            BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow => {
                let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                let res = self.fresh_homogeneous_var(span);
                self.constrain(&res, &num, span)?;
                self.constrain(&lt, &res, &left.span)?;
                self.constrain(&rt, &res, &right.span)?;
                match (&lt, &rt) {
                    (SimpleTy::Int, _) | (_, SimpleTy::Int) => {
                        self.constrain(&res, &SimpleTy::Int, span)?;
                    }
                    (SimpleTy::Float, _) | (_, SimpleTy::Float) => {
                        self.constrain(&res, &SimpleTy::Float, span)?;
                    }
                    (SimpleTy::Rat, _) | (_, SimpleTy::Rat) => {
                        self.constrain(&res, &SimpleTy::Rat, span)?;
                    }
                    _ => {}
                }
                Ok(res)
            }
            BinOp::Less | BinOp::LessEqual | BinOp::Greater | BinOp::GreaterEqual => {
                let num = SimpleTy::Union(vec![SimpleTy::Int, SimpleTy::Float, SimpleTy::Rat]);
                let joined = self.fresh_homogeneous_var(span);
                self.constrain(&joined, &num, span)?;
                self.constrain(&lt, &joined, &left.span)?;
                self.constrain(&rt, &joined, &right.span)?;
                Ok(SimpleTy::Bool)
            }
            BinOp::Equal | BinOp::NotEqual => Ok(SimpleTy::Bool),
        }
    }

    fn infer_match(
        &mut self,
        scrutinee: &Spanned<SST>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        eff: VarId,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        let scrut_ty = self.infer(scrutinee, eff)?;
        let res = self.fresh_var();

        // Mode 1: Declared ADT match — share ONE parameterized `Named(adt, params)`
        // across all arms so type parameters flow into every branch without
        // union backtracking, and check Maranget exhaustiveness.
        let adt_name_opt: Option<String> = arms
            .iter()
            .find_map(|a| match &a.pattern.item {
                Pattern::Label(tag, _) => self.ctor_to_adt.get(tag).cloned(),
                _ => None,
            })
            .or_else(|| match &scrut_ty {
                SimpleTy::Named(n, _) => Some(n.clone()),
                _ => None,
            });

        if let Some(adt_name) = adt_name_opt {
            if let Some(TypeDef::Adt(adt)) = self.type_defs.get(&adt_name).cloned() {
                let shared_params: Vec<SimpleTy> =
                    adt.params.iter().map(|_| self.fresh_var()).collect();
                let shared_adt_ty = SimpleTy::Named(adt.name.clone(), shared_params.clone());
                self.constrain(&scrut_ty, &shared_adt_ty, span)?;

                for arm in arms {
                    self.bind_adt_arm_pattern(&arm.pattern, &adt, &shared_params, &shared_adt_ty)?;
                    if let Some(guard) = &arm.guard {
                        let g_ty = self.infer(guard, eff)?;
                        self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
                    }
                    let body_ty = self.infer(&arm.body, eff)?;
                    self.constrain(&body_ty, &res, &arm.body.span)?;
                }

                let scrut_union = self.render_ty(&shared_adt_ty, true);
                let exhaust_ty = self.union_ty_to_exhaust_ty(&scrut_union);
                exhaust::check_match(arms, &exhaust_ty, span, &mut |name, args| {
                    self.resolve_adt_ctors_for_exhaust(name, args)
                })?;
                return Ok(res);
            }
        }

        // Mode 2: Flow-sensitive occurrence-typing match (`| s if is-string s -> ...`).
        let has_type_guard = arms.iter().any(|arm| {
            if let (Some(sym), Some(guard)) = (single_pattern_sym(&arm.pattern.item), &arm.guard) {
                matches!(extract_type_guard(guard), Some((gsym, _)) if gsym == sym)
            } else {
                false
            }
        });

        if has_type_guard {
            let mut rem_var = match &scrut_ty {
                SimpleTy::Var(v) => *v,
                other => {
                    let sv = self.fresh_var_id();
                    self.constrain(other, &SimpleTy::Var(sv), span)?;
                    sv
                }
            };
            let mut has_unconditional_fallback = false;
            let mut covered_preds: Vec<TypePred> = Vec::new();

            for arm in arms {
                if let (Some(sym), Some(guard)) =
                    (single_pattern_sym(&arm.pattern.item), &arm.guard)
                {
                    if let Some((gsym, pred)) = extract_type_guard(guard) {
                        if gsym == sym {
                            let narrow_var = self.fresh_var_id();
                            self.add_include_filter(rem_var, pred, narrow_var, &guard.span)?;
                            if let Some(scalar_lb) = scalar_pred_ty(pred) {
                                self.constrain(&scalar_lb, &SimpleTy::Var(narrow_var), &guard.span)?;
                            }
                            self.env.insert(
                                sym,
                                PolyTy {
                                    level: self.level,
                                    body: SimpleTy::Var(narrow_var),
                                },
                            );
                            let g_ty = self.infer(guard, eff)?;
                            self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
                            let body_ty = self.infer(&arm.body, eff)?;
                            self.constrain(&body_ty, &res, &arm.body.span)?;

                            let next_rem = self.fresh_var_id();
                            self.add_exclude_filter(rem_var, pred, next_rem, &guard.span)?;
                            rem_var = next_rem;
                            covered_preds.push(pred);
                            continue;
                        }
                    }
                }

                // Non-type-guarded arm (e.g. fallback `| ts -> ...` or `| _ -> ...`)
                if arm.guard.is_none() && is_unconditional_wildcard(&arm.pattern.item) {
                    has_unconditional_fallback = true;
                }
                self.bind_pattern(&arm.pattern, &SimpleTy::Var(rem_var))?;
                if let Some(guard) = &arm.guard {
                    let g_ty = self.infer(guard, eff)?;
                    self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
                }
                let body_ty = self.infer(&arm.body, eff)?;
                self.constrain(&body_ty, &res, &arm.body.span)?;
            }

            // If there is no unguarded wildcard/symbol fallback, verify that no
            // uncovered concrete union member flows into `rem_var`
            if !has_unconditional_fallback {
                // Constrain `rem_var <: Bot` so any concrete uncovered union
                // member (even one passed later at a polymorphic call site) is
                // rejected statically.
                self.constrain(&SimpleTy::Var(rem_var), &SimpleTy::Bot, span)
                    .map_err(|_| {
                        let uncovered = self.render_ty(&SimpleTy::Var(rem_var), true);
                        Syntax::error(
                            &format!(
                                "Non-exhaustive match: union member `{}` is not covered by guards ({})",
                                uncovered,
                                covered_preds
                                    .iter()
                                    .map(|p| p.display_name())
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                            span,
                        )
                    })?;
            }
            return Ok(res);
        }

        // Mode 3: General structural / open-label / list / tuple / primitive match
        let shared_list_elem: Option<SimpleTy> = if arms
            .iter()
            .any(|a| matches!(a.pattern.item, Pattern::List { .. }))
        {
            Some(self.fresh_var())
        } else {
            None
        };
        let mut pushed_list_arm = false;
        let mut expected_arms = Vec::new();
        let has_unguarded_catch_all = arms
            .iter()
            .any(|a| a.guard.is_none() && is_unconditional_wildcard(&a.pattern.item));

        for arm in arms {
            let pat_ty = match (&arm.pattern.item, &shared_list_elem) {
                (Pattern::List { head, rest }, Some(elem)) => {
                    let list_ty = SimpleTy::List(Box::new(elem.clone()));
                    for h in head {
                        self.bind_pattern(h, elem)?;
                    }
                    if let Some(r) = rest {
                        self.bind_pattern(r, &list_ty)?;
                    }
                    if !pushed_list_arm {
                        pushed_list_arm = true;
                        expected_arms.push(list_ty);
                    }
                    if let Some(guard) = &arm.guard {
                        let g_ty = self.infer(guard, eff)?;
                        self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
                    }
                    let body_ty = self.infer(&arm.body, eff)?;
                    self.constrain(&body_ty, &res, &arm.body.span)?;
                    continue;
                }
                _ => self.pattern_type(&arm.pattern)?,
            };

            if single_pattern_sym(&arm.pattern.item).is_some() {
                self.constrain(&scrut_ty, &pat_ty, &arm.pattern.span)?;
            }
            // Only unguarded arms expand the accepted scrutinee domain when
            // checking missing-arm exhaustiveness on open unions/labels.
            if arm.guard.is_none() || !has_unguarded_catch_all {
                expected_arms.push(pat_ty);
            }
            if let Some(guard) = &arm.guard {
                let g_ty = self.infer(guard, eff)?;
                self.constrain(&g_ty, &SimpleTy::Bool, &guard.span)?;
            }
            let body_ty = self.infer(&arm.body, eff)?;
            self.constrain(&body_ty, &res, &arm.body.span)?;
        }

        if !expected_arms.is_empty() {
            let union_pats = if expected_arms.len() == 1 {
                expected_arms.pop().unwrap()
            } else {
                SimpleTy::Union(expected_arms)
            };
            self.constrain(&scrut_ty, &union_pats, span)?;
        }

        // Run Maranget exhaustiveness & redundancy checking.
        let scrut_union = self.render_ty(&scrut_ty, true);
        let exhaust_ty = self.infer_exhaust_ty_from_scrut_and_arms(&scrut_union, arms);
        exhaust::check_match(arms, &exhaust_ty, span, &mut |name, args| {
            self.resolve_adt_ctors_for_exhaust(name, args)
        })?;

        Ok(res)
    }

    fn infer_exhaust_ty_from_scrut_and_arms(
        &self,
        scrut_union: &super::UnionTy,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
    ) -> Ty {
        // When `scrut_ty` is still an unconstrained positive variable (e.g. inside
        // a polymorphic function `f = xs -> match xs { | [] -> ... | [(a, b), ..t] -> ... }`),
        // infer the finite structural shape from the arm patterns so Maranget
        // checks exhaustiveness & redundancy accurately at definition time.
        if matches!(scrut_union, super::UnionTy::Bot | super::UnionTy::Var(_)) {
            let has_catch = arms
                .iter()
                .any(|a| a.guard.is_none() && is_unconditional_wildcard(&a.pattern.item));
            // Check for list match first (combining empty `[]` + non-empty `[pat, ..rest]` arms)
            if arms
                .iter()
                .any(|a| matches!(a.pattern.item, Pattern::List { .. }))
            {
                let mut elem_ty = Ty::Var(crate::common::ty::TyVarId(0));
                for a in arms {
                    if let Pattern::List { head, .. } = &a.pattern.item {
                        if let Some(first_elem) = head.first() {
                            let candidate = pattern_to_exhaust_ty(&first_elem.item);
                            if !matches!(candidate, Ty::Var(_)) {
                                elem_ty = candidate;
                                break;
                            }
                        }
                    }
                }
                return Ty::List(Box::new(elem_ty));
            }
            // Check for open-label match without catch-all
            if !has_catch
                && arms
                    .iter()
                    .any(|a| matches!(a.pattern.item, Pattern::Label(_, _)))
            {
                let mut fields = BTreeMap::new();
                for a in arms {
                    if let Pattern::Label(tag, inner) = &a.pattern.item {
                        let payload_ty = pattern_to_exhaust_ty(&inner.item);
                        fields
                            .entry(tag.clone())
                            .and_modify(|cur| {
                                if matches!(cur, Ty::Var(_)) && !matches!(payload_ty, Ty::Var(_)) {
                                    *cur = payload_ty.clone();
                                }
                            })
                            .or_insert(payload_ty);
                    }
                }
                return Ty::Variant(crate::common::ty::FieldRow::from_fields(fields, None));
            }
            for a in arms {
                let t = pattern_to_exhaust_ty(&a.pattern.item);
                if !matches!(t, Ty::Var(_)) {
                    return t;
                }
            }
        }
        self.union_ty_to_exhaust_ty(scrut_union)
    }

    fn infer_restart(
        &mut self,
        sr: &ScopedRestart<Spanned<SST>>,
        eff: VarId,
    ) -> Result<SimpleTy, Syntax> {
        let res = self.fresh_var();
        let bt = self.infer(&sr.body, eff)?;
        self.constrain(&bt, &res, &sr.body.span)?;
        for arm in &sr.arms {
            let p_ty = self.fresh_var();
            self.bind_pattern(&arm.pattern, &p_ty)?;
            let at = self.infer(&arm.body, eff)?;
            self.constrain(&at, &res, &arm.body.span)?;
        }
        Ok(res)
    }

    fn infer_handle(
        &mut self,
        sh: &ScopedHandle<Spanned<SST>>,
        outer_eff: VarId,
        span: &Span,
    ) -> Result<SimpleTy, Syntax> {
        let body_eff = self.fresh_var_id();
        let res = self.fresh_var();
        let bt = self.infer(&sh.body, body_eff)?;
        self.constrain(&bt, &res, &sh.body.span)?;

        let mut discharged: BTreeSet<String> = BTreeSet::new();

        let has_ty = SimpleTy::Function {
            arg: Box::new(SimpleTy::String),
            ret: Box::new(SimpleTy::Bool),
            eff: self.fresh_var_id(),
        };
        let avail_ty = SimpleTy::List(Box::new(SimpleTy::String));
        self.env.insert(
            sh.caps.has_restart,
            PolyTy {
                level: self.level,
                body: has_ty,
            },
        );
        self.env.insert(
            sh.caps.available_restarts,
            PolyTy {
                level: self.level,
                body: avail_ty,
            },
        );

        for arm in &sh.arms {
            let arm_irrefutable = is_irrefutable_handle_pattern(&arm.pattern.item);

            let inv_ty = SimpleTy::Function {
                arg: Box::new(self.fresh_var()),
                ret: Box::new(res.clone()),
                eff: outer_eff,
            };
            self.env.insert(
                sh.caps.invoke_restart,
                PolyTy {
                    level: self.level,
                    body: inv_ty,
                },
            );

            let (resume_arg, decline_eff_name) = match &arm.matcher {
                HandleArmMatch::Effect(eff_expr) => {
                    let eh = self.infer(eff_expr, outer_eff)?;
                    match eh {
                        SimpleTy::EffectHandle { name, arg, ret } => {
                            if arm_irrefutable {
                                discharged.insert(name.clone());
                            }
                            self.bind_pattern(&arm.pattern, &arg)?;
                            (*ret, name)
                        }
                        other => {
                            return Err(Syntax::error(
                                &format!(
                                    "Expected an algebraic effect handle in `handle` arm, found `{}`",
                                    self.render_ty(&other, true)
                                ),
                                &eff_expr.span,
                            ))
                        }
                    }
                }
                HandleArmMatch::AnyCondition => {
                    if arm_irrefutable {
                        discharged.insert("Condition".into());
                        discharged.insert("Warning".into());
                    }
                    let p_ty = self.fresh_var();
                    self.bind_pattern(&arm.pattern, &p_ty)?;
                    (self.fresh_var(), "Condition".into())
                }
                HandleArmMatch::AnyWarning => {
                    if arm_irrefutable {
                        discharged.insert("Warning".into());
                    }
                    let p_ty = self.fresh_var();
                    self.bind_pattern(&arm.pattern, &p_ty)?;
                    (SimpleTy::Unit, "Warning".into())
                }
                HandleArmMatch::ConditionLabel(_) => {
                    let p_ty = self.fresh_var();
                    self.bind_pattern(&arm.pattern, &p_ty)?;
                    (self.fresh_var(), "Condition".into())
                }
            };

            let resume_ty = SimpleTy::Function {
                arg: Box::new(resume_arg),
                ret: Box::new(res.clone()),
                eff: outer_eff,
            };
            let decline_eff = self.fresh_var_id();
            self.constrain(
                &SimpleTy::EffectTag(decline_eff_name),
                &SimpleTy::Var(decline_eff),
                &arm.body.span,
            )?;
            let decline_ty = SimpleTy::Function {
                arg: Box::new(SimpleTy::Unit),
                ret: Box::new(res.clone()),
                eff: decline_eff,
            };

            self.env.insert(
                sh.caps.resume,
                PolyTy {
                    level: self.level,
                    body: resume_ty,
                },
            );
            self.env.insert(
                sh.caps.decline,
                PolyTy {
                    level: self.level,
                    body: decline_ty,
                },
            );

            let at = self.infer(&arm.body, outer_eff)?;
            self.constrain(&at, &res, &arm.body.span)?;
        }

        // Propagate every effect from `body_eff` NOT unconditionally discharged
        // into `outer_eff`
        self.add_effect_filter(body_eff, discharged, outer_eff, span)?;
        Ok(res)
    }

    // -------------------------------------------------------------------------
    // Type Declarations, Protocols & Extensions (Full Parity with HM)
    // -------------------------------------------------------------------------

    fn register_type_decl(&mut self, td: &TypeDecl, span: &Span) -> Result<(), Syntax> {
        if matches!(
            td.name.as_str(),
            "Int" | "Float" | "Rat" | "Bool" | "String" | "Bytes" | "F64Array" | "Map" | "Set"
        ) {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in type `{}`", td.name),
                span,
            ));
        }
        match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut constructors = BTreeMap::new();
                let mut ctor_order = Vec::with_capacity(variants.len());
                for v in variants {
                    constructors.insert(v.name.clone(), v.payload.clone());
                    ctor_order.push(v.name.clone());
                    self.ctor_to_adt.insert(v.name.clone(), td.name.clone());
                }
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Adt(AdtDef {
                        name: td.name.clone(),
                        params: td.params.clone(),
                        variances: vec![super::Variance::Bivariant; td.params.len()],
                        constructors,
                        ctor_order,
                    }),
                );
            }
            TypeDeclBody::Alias(target) => {
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Alias {
                        params: td.params.clone(),
                        target: target.clone(),
                    },
                );
            }
        }
        Ok(())
    }

    fn validate_type_decl(&mut self, td: &TypeDecl) -> Result<(), Syntax> {
        let mut scope = HashMap::new();
        for &p in &td.params {
            scope.insert(p, self.fresh_var());
        }
        self.ann_var_scopes.push(scope);
        let res = match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut out = Ok(());
                for v in variants {
                    if let Some(payload_te) = &v.payload {
                        if let Err(err) = self.lower_type_expr(payload_te) {
                            out = Err(err);
                            break;
                        }
                    }
                }
                out
            }
            TypeDeclBody::Alias(target) => self.lower_type_expr(target).map(|_| ()),
        };
        self.ann_var_scopes.pop();
        res
    }

    fn instantiate_adt_ctor(
        &mut self,
        ctor_name: &str,
    ) -> Result<Option<(SimpleTy, SimpleTy, bool)>, Syntax> {
        let Some(adt_name) = self.ctor_to_adt.get(ctor_name).cloned() else {
            return Ok(None);
        };
        let Some(TypeDef::Adt(adt)) = self.type_defs.get(&adt_name).cloned() else {
            return Ok(None);
        };
        let params: Vec<SimpleTy> = adt.params.iter().map(|_| self.fresh_var()).collect();
        let adt_ty = SimpleTy::Named(adt.name.clone(), params.clone());
        let (payload_ty, is_nullary) = self.instantiate_adt_ctor_with_params(&adt, ctor_name, &params)?;
        Ok(Some((payload_ty, adt_ty, is_nullary)))
    }

    fn instantiate_adt_ctor_with_params(
        &mut self,
        adt: &AdtDef,
        ctor_name: &str,
        params: &[SimpleTy],
    ) -> Result<(SimpleTy, bool), Syntax> {
        let Some(payload_opt) = adt.constructors.get(ctor_name).cloned() else {
            return Ok((SimpleTy::Unit, true));
        };
        match payload_opt {
            None => Ok((SimpleTy::Unit, true)),
            Some(payload_te) => {
                let mut scope = HashMap::new();
                for (&sym, ty) in adt.params.iter().zip(params.iter()) {
                    scope.insert(sym, ty.clone());
                }
                self.ann_var_scopes.push(scope);
                let res = self.lower_type_expr(&payload_te);
                self.ann_var_scopes.pop();
                Ok((res?, false))
            }
        }
    }

    fn bind_adt_arm_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        adt: &AdtDef,
        shared_params: &[SimpleTy],
        shared_adt_ty: &SimpleTy,
    ) -> Result<(), Syntax> {
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                self.env.insert(
                    *sym,
                    PolyTy {
                        level: self.level,
                        body: shared_adt_ty.clone(),
                    },
                );
                Ok(())
            }
            Pattern::Label(tag, inner) => {
                if !adt.constructors.contains_key(tag) {
                    return Err(Syntax::error(
                        &format!(
                            "Constructor `{}` does not belong to type `{}`",
                            tag, adt.name
                        ),
                        &pat.span,
                    ));
                }
                let (payload_ty, is_nullary) =
                    self.instantiate_adt_ctor_with_params(adt, tag, shared_params)?;
                if is_nullary {
                    self.bind_pattern(inner, &SimpleTy::Unit)
                } else {
                    self.bind_pattern(inner, &payload_ty)
                }
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann = self.lower_type_expr(ty_expr)?;
                self.constrain(shared_adt_ty, &ann, &ty_expr.span)?;
                self.bind_adt_arm_pattern(inner, adt, shared_params, shared_adt_ty)
            }
            _ => self.bind_pattern(pat, shared_adt_ty),
        }
    }

    fn resolve_adt_ctors_for_exhaust(
        &mut self,
        name: &str,
        args: &[Ty],
    ) -> Option<Vec<(String, Ty, bool)>> {
        let TypeDef::Adt(adt) = self.type_defs.get(name)?.clone() else {
            return None;
        };
        let mut out = Vec::with_capacity(adt.ctor_order.len());
        for ctor in &adt.ctor_order {
            let payload_opt = adt.constructors.get(ctor)?;
            match payload_opt {
                None => out.push((ctor.clone(), Ty::Unit, true)),
                Some(payload_te) => {
                    let payload_ty = self.type_expr_to_exhaust_ty(payload_te, &adt.params, args);
                    out.push((ctor.clone(), payload_ty, false));
                }
            }
        }
        Some(out)
    }

    fn type_expr_to_exhaust_ty(
        &self,
        te: &Spanned<TypeExpr>,
        params: &[SharedSymbol],
        args: &[Ty],
    ) -> Ty {
        match &te.item {
            TypeExpr::Unit => Ty::Unit,
            TypeExpr::Int => Ty::Int,
            TypeExpr::Float => Ty::Float,
            TypeExpr::Bool => Ty::Bool,
            TypeExpr::String => Ty::String,
            TypeExpr::Var(sym) => params
                .iter()
                .position(|p| p == sym)
                .and_then(|i| args.get(i).cloned())
                .unwrap_or(Ty::Var(crate::common::ty::TyVarId(0))),
            TypeExpr::Tuple(xs) => Ty::Tuple(
                xs.iter()
                    .map(|x| self.type_expr_to_exhaust_ty(x, params, args))
                    .collect(),
            ),
            TypeExpr::List(e) => {
                Ty::List(Box::new(self.type_expr_to_exhaust_ty(e, params, args)))
            }
            TypeExpr::Record { fields, .. } => {
                let mapped: BTreeMap<String, Ty> = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.type_expr_to_exhaust_ty(v, params, args)))
                    .collect();
                Ty::Record(crate::common::ty::FieldRow::from_fields(mapped, None))
            }
            TypeExpr::Named(n, sub) => match n.as_str() {
                "Rat" if sub.is_empty() => Ty::Rat,
                "Bytes" if sub.is_empty() => Ty::Bytes,
                "F64Array" if sub.is_empty() => Ty::FloatArray,
                "Map" if sub.len() == 2 => Ty::Map(
                    Box::new(self.type_expr_to_exhaust_ty(&sub[0], params, args)),
                    Box::new(self.type_expr_to_exhaust_ty(&sub[1], params, args)),
                ),
                "Set" if sub.len() == 1 => {
                    Ty::Set(Box::new(self.type_expr_to_exhaust_ty(&sub[0], params, args)))
                }
                _ => Ty::Named(
                    n.clone(),
                    sub.iter()
                        .map(|a| self.type_expr_to_exhaust_ty(a, params, args))
                        .collect(),
                ),
            },
            _ => Ty::Var(crate::common::ty::TyVarId(0)),
        }
    }

    fn infer_protocol(&mut self, decl: &ProtocolDecl<UniqueSymbol>) -> Result<(), Syntax> {
        let id = self.next_protocol_id;
        self.next_protocol_id += 1;

        let mut method_defs = Vec::with_capacity(decl.methods.len());
        for m in &decl.methods {
            let outer_lvl = self.level;
            self.level += 1;
            self.ann_var_scopes.push(HashMap::new());
            let resolved = self.lower_type_expr(&m.ty);
            self.ann_var_scopes.pop();
            self.level = outer_lvl;
            let resolved = resolved?;
            if !matches!(resolved, SimpleTy::Function { .. }) {
                return Err(Syntax::error(
                    &format!(
                        "Protocol method `{}.{}` must have a function type (e.g. `a -> String`), found `{}`",
                        decl.name,
                        m.name,
                        self.render_ty(&resolved, true)
                    ),
                    &m.ty.span,
                ));
            }
            self.env.insert(
                m.sym.item,
                PolyTy {
                    level: outer_lvl,
                    body: resolved,
                },
            );
            method_defs.push((m.name.clone(), m.ty.clone()));
        }

        self.protocols.insert(
            id,
            ProtocolDef {
                name: decl.name.clone(),
                methods: method_defs,
            },
        );
        self.env.insert(
            decl.sym.item,
            PolyTy {
                level: self.level,
                body: SimpleTy::ProtocolHandle(id, decl.name.clone()),
            },
        );
        Ok(())
    }

    fn resolve_extend_target_ty(&mut self, target: &str) -> Result<SimpleTy, Syntax> {
        match target {
            "Int" => Ok(SimpleTy::Int),
            "Float" => Ok(SimpleTy::Float),
            "Rat" => Ok(SimpleTy::Rat),
            "Bool" => Ok(SimpleTy::Bool),
            "String" => Ok(SimpleTy::String),
            "Bytes" => Ok(SimpleTy::Bytes),
            "F64Array" => Ok(SimpleTy::FloatArray),
            "Regex" => Ok(SimpleTy::Regex),
            "Unit" => Ok(SimpleTy::Unit),
            "List" => Ok(SimpleTy::List(Box::new(self.fresh_skolem("a")))),
            "Map" => Ok(SimpleTy::Map(
                Box::new(self.fresh_skolem("k")),
                Box::new(self.fresh_skolem("v")),
            )),
            "Set" => Ok(SimpleTy::Set(Box::new(self.fresh_skolem("a")))),
            "Record" => Ok(self.fresh_skolem_record("Record")),
            "Tuple" => Ok(self.fresh_skolem("Tuple")),
            "Function" => Ok(self.fresh_skolem("Function")),
            "Any" => Ok(self.fresh_skolem("Any")),
            other => {
                if let Some(TypeDef::Adt(adt)) = self.type_defs.get(other).cloned() {
                    let params = adt
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, _)| self.fresh_skolem(&format!("t{}", i)))
                        .collect();
                    return Ok(SimpleTy::Named(adt.name, params));
                }
                if let Some((_, adt_ty, _)) = self.instantiate_adt_ctor(other)? {
                    return Ok(adt_ty);
                }
                Ok(SimpleTy::Label(
                    other.to_string(),
                    Box::new(self.fresh_var()),
                ))
            }
        }
    }

    fn infer_extend(
        &mut self,
        target: &str,
        _target_span: &Span,
        protocol: &Spanned<SST>,
        methods: &[(String, Spanned<SST>)],
        eff: VarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        let proto_ty = self.infer(protocol, eff)?;
        let proto_id = match proto_ty {
            SimpleTy::ProtocolHandle(id, _) => id,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a protocol handle after `with`, found `{}`",
                        self.render_ty(&other, true)
                    ),
                    &protocol.span,
                ))
            }
        };
        let proto_def = self
            .protocols
            .get(&proto_id)
            .cloned()
            .ok_or_else(|| Syntax::error("Unknown protocol handle in `extend`", &protocol.span))?;

        let sig_map: HashMap<&str, &Spanned<TypeExpr>> = proto_def
            .methods
            .iter()
            .map(|(n, ty)| (n.as_str(), ty))
            .collect();

        let mut provided: HashSet<&str> = HashSet::new();
        for (m_name, m_expr) in methods {
            if !sig_map.contains_key(m_name.as_str()) {
                return Err(Syntax::error(
                    &format!("Protocol `{}` has no method `{}`", proto_def.name, m_name),
                    &m_expr.span,
                ));
            }
            provided.insert(m_name.as_str());
        }
        for (req_name, _) in &proto_def.methods {
            if !provided.contains(req_name.as_str()) {
                return Err(Syntax::error(
                    &format!(
                        "Missing implementation of method `{}` when extending `{}` with protocol `{}`",
                        req_name, target, proto_def.name
                    ),
                    span,
                ));
            }
        }

        for (m_name, m_expr) in methods {
            let target_ty = self.resolve_extend_target_ty(target)?;
            let sig_te = sig_map[m_name.as_str()];

            // Bind the first parameter type variable (e.g. `a` in `a -> String`
            // or `a -> a`) directly to `target_ty` so both parameter and return
            // positions enforce the exact target type.
            let mut scope = HashMap::new();
            if let TypeExpr::Function { arg, .. } = &sig_te.item {
                if let TypeExpr::Var(sym) = &arg.item {
                    scope.insert(*sym, target_ty.clone());
                } else if let TypeExpr::Tuple(elems) = &arg.item {
                    if let Some(first) = elems.first() {
                        if let TypeExpr::Var(sym) = &first.item {
                            scope.insert(*sym, target_ty.clone());
                        }
                    }
                }
            }
            self.ann_var_scopes.push(scope);
            let sig_ty = self.lower_type_expr(sig_te);
            self.ann_var_scopes.pop();
            let sig_ty = sig_ty?;

            let impl_ty = self.infer(m_expr, eff)?;
            self.constrain(&impl_ty, &sig_ty, &m_expr.span)?;
        }

        Ok(())
    }

    // -------------------------------------------------------------------------
    // Patterns & Surface TypeExpr Lowering
    // -------------------------------------------------------------------------

    fn pattern_type(&mut self, pat: &Spanned<Pattern<UniqueSymbol>>) -> Result<SimpleTy, Syntax> {
        match &pat.item {
            Pattern::Wildcard => Ok(SimpleTy::Top),
            Pattern::Symbol(sym) => {
                let v = self.fresh_var();
                self.env.insert(
                    *sym,
                    PolyTy {
                        level: self.level,
                        body: v.clone(),
                    },
                );
                Ok(v)
            }
            Pattern::Lit(lit) => Ok(match lit {
                Lit::Unit => SimpleTy::Unit,
                Lit::Integer(_) => SimpleTy::Int,
                Lit::Float(_) => SimpleTy::Float,
                Lit::Rat(_) | Lit::Decimal(_) => SimpleTy::Rat,
                Lit::Regex(_) => SimpleTy::Regex,
                Lit::Boolean(_) => SimpleTy::Bool,
                Lit::String(_) => SimpleTy::String,
            }),
            Pattern::Label(tag, inner) => {
                if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag)? {
                    if is_nullary {
                        self.bind_pattern(inner, &SimpleTy::Unit)?;
                    } else {
                        self.bind_pattern(inner, &payload_ty)?;
                    }
                    return Ok(adt_ty);
                }
                let p = self.pattern_type(inner)?;
                Ok(SimpleTy::Label(tag.clone(), Box::new(p)))
            }
            Pattern::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.pattern_type(e)?);
                }
                Ok(SimpleTy::Tuple(out))
            }
            Pattern::List { head, rest } => {
                let elem = self.fresh_var();
                for h in head {
                    let ht = self.pattern_type(h)?;
                    self.constrain(&elem, &ht, &h.span)?;
                }
                let list_ty = SimpleTy::List(Box::new(elem));
                if let Some(r) = rest {
                    self.bind_pattern(r, &list_ty)?;
                }
                Ok(list_ty)
            }
            Pattern::Record(fields) => {
                let mut map = BTreeMap::new();
                for (k, sub) in fields {
                    map.insert(k.clone(), self.pattern_type(sub)?);
                }
                Ok(SimpleTy::Record(map))
            }
            Pattern::Typed(inner, ty_expr) => {
                let t = self.lower_type_expr(ty_expr)?;
                self.bind_pattern(inner, &t)?;
                Ok(t)
            }
        }
    }

    fn bind_pattern(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &SimpleTy,
    ) -> Result<(), Syntax> {
        let lvl = self.level;
        self.bind_pattern_at_level(pat, expected, lvl)
    }

    fn bind_pattern_at_level(
        &mut self,
        pat: &Spanned<Pattern<UniqueSymbol>>,
        expected: &SimpleTy,
        bind_level: usize,
    ) -> Result<(), Syntax> {
        let span = &pat.span;
        match &pat.item {
            Pattern::Wildcard => Ok(()),
            Pattern::Symbol(sym) => {
                self.env.insert(
                    *sym,
                    PolyTy {
                        level: bind_level,
                        body: expected.clone(),
                    },
                );
                Ok(())
            }
            Pattern::Lit(lit) => {
                let lt = match lit {
                    Lit::Unit => SimpleTy::Unit,
                    Lit::Integer(_) => SimpleTy::Int,
                    Lit::Float(_) => SimpleTy::Float,
                    Lit::Rat(_) | Lit::Decimal(_) => SimpleTy::Rat,
                    Lit::Regex(_) => SimpleTy::Regex,
                    Lit::Boolean(_) => SimpleTy::Bool,
                    Lit::String(_) => SimpleTy::String,
                };
                self.constrain(expected, &lt, span)
            }
            Pattern::Label(tag, inner) => {
                if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(tag)? {
                    self.constrain(expected, &adt_ty, span)?;
                    if is_nullary {
                        return self.bind_pattern_at_level(inner, &SimpleTy::Unit, bind_level);
                    } else {
                        return self.bind_pattern_at_level(inner, &payload_ty, bind_level);
                    }
                }
                let payload = self.fresh_var();
                self.constrain(
                    expected,
                    &SimpleTy::Label(tag.clone(), Box::new(payload.clone())),
                    span,
                )?;
                self.bind_pattern_at_level(inner, &payload, bind_level)
            }
            Pattern::Tuple(elems) => {
                let elem_vars: Vec<SimpleTy> = elems.iter().map(|_| self.fresh_var()).collect();
                self.constrain(expected, &SimpleTy::Tuple(elem_vars.clone()), span)?;
                for (e, v) in elems.iter().zip(elem_vars.iter()) {
                    self.bind_pattern_at_level(e, v, bind_level)?;
                }
                Ok(())
            }
            Pattern::List { head, rest } => {
                let elem = self.fresh_var();
                let list_ty = SimpleTy::List(Box::new(elem.clone()));
                self.constrain(expected, &list_ty, span)?;
                for h in head {
                    self.bind_pattern_at_level(h, &elem, bind_level)?;
                }
                if let Some(r) = rest {
                    self.bind_pattern_at_level(r, &list_ty, bind_level)?;
                }
                Ok(())
            }
            Pattern::Record(fields) => {
                let mut req = BTreeMap::new();
                let mut pairs = Vec::with_capacity(fields.len());
                for (k, sub) in fields {
                    let v = self.fresh_var();
                    req.insert(k.clone(), v.clone());
                    pairs.push((sub, v));
                }
                self.constrain(expected, &SimpleTy::Record(req), span)?;
                for (sub, v) in pairs {
                    self.bind_pattern_at_level(sub, &v, bind_level)?;
                }
                Ok(())
            }
            Pattern::Typed(inner, ty_expr) => {
                let ann = self.lower_type_expr(ty_expr)?;
                self.constrain(expected, &ann, &ty_expr.span)?;
                self.bind_pattern_at_level(inner, &ann, bind_level)
            }
        }
    }

    fn lower_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<SimpleTy, Syntax> {
        let span = &te.span;
        match &te.item {
            TypeExpr::Unit => Ok(SimpleTy::Unit),
            TypeExpr::Int => Ok(SimpleTy::Int),
            TypeExpr::Float => Ok(SimpleTy::Float),
            TypeExpr::Bool => Ok(SimpleTy::Bool),
            TypeExpr::String => Ok(SimpleTy::String),
            TypeExpr::Wildcard => Ok(self.fresh_var()),
            TypeExpr::Var(sym) => {
                for scope in self.ann_var_scopes.iter().rev() {
                    if let Some(ty) = scope.get(sym) {
                        return Ok(ty.clone());
                    }
                }
                let fresh = self.fresh_var();
                if let Some(top) = self.ann_var_scopes.last_mut() {
                    top.insert(*sym, fresh.clone());
                }
                Ok(fresh)
            }
            TypeExpr::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.lower_type_expr(x)?);
                }
                Ok(SimpleTy::Tuple(out))
            }
            TypeExpr::List(e) => Ok(SimpleTy::List(Box::new(self.lower_type_expr(e)?))),
            TypeExpr::Record { fields, .. } => {
                let mut map = BTreeMap::new();
                for (k, v) in fields {
                    map.insert(k.clone(), self.lower_type_expr(v)?);
                }
                Ok(SimpleTy::Record(map))
            }
            TypeExpr::Function { arg, ret, effects } => {
                let a = self.lower_type_expr(arg)?;
                let r = self.lower_type_expr(ret)?;
                let fn_eff = self.fresh_var_id();
                if let Some(eff_names) = effects {
                    for name in eff_names {
                        let tag = SimpleTy::EffectTag(name.clone());
                        if !self.vars[fn_eff.0].lower_bounds.contains(&tag) {
                            self.vars[fn_eff.0].lower_bounds.push(tag);
                        }
                    }
                }
                Ok(SimpleTy::Function {
                    arg: Box::new(a),
                    ret: Box::new(r),
                    eff: fn_eff,
                })
            }
            TypeExpr::Named(name, args) => match name.as_str() {
                "Rat" if args.is_empty() => Ok(SimpleTy::Rat),
                "Bytes" if args.is_empty() => Ok(SimpleTy::Bytes),
                "F64Array" if args.is_empty() => Ok(SimpleTy::FloatArray),
                "Regex" if args.is_empty() => Ok(SimpleTy::Regex),
                "Map" => {
                    if args.len() != 2 {
                        return Err(Syntax::error(
                            &format!(
                                "Built-in type `Map` expects 2 type arguments (`Map k v`), found {}",
                                args.len()
                            ),
                            span,
                        ));
                    }
                    Ok(SimpleTy::Map(
                        Box::new(self.lower_type_expr(&args[0])?),
                        Box::new(self.lower_type_expr(&args[1])?),
                    ))
                }
                "Set" => {
                    if args.len() != 1 {
                        return Err(Syntax::error(
                            &format!(
                                "Built-in type `Set` expects 1 type argument (`Set a`), found {}",
                                args.len()
                            ),
                            span,
                        ));
                    }
                    Ok(SimpleTy::Set(Box::new(self.lower_type_expr(&args[0])?)))
                }
                other => match self.type_defs.get(other).cloned() {
                    Some(TypeDef::Adt(adt)) => {
                        if args.len() != adt.params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` expects {} type argument(s), found {}",
                                    adt.name,
                                    adt.params.len(),
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut lowered = Vec::with_capacity(args.len());
                        for a in args {
                            lowered.push(self.lower_type_expr(a)?);
                        }
                        Ok(SimpleTy::Named(adt.name, lowered))
                    }
                    Some(TypeDef::Alias { params, target }) => {
                        if args.len() != params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type alias `{}` expects {} type argument(s), found {}",
                                    other,
                                    params.len(),
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        if self.alias_depth >= MAX_ALIAS_DEPTH {
                            return Err(Syntax::error(
                                &format!("Cyclic type alias detected while expanding `{}`", other),
                                span,
                            ));
                        }
                        let mut scope = HashMap::new();
                        for (&p, a) in params.iter().zip(args.iter()) {
                            scope.insert(p, self.lower_type_expr(a)?);
                        }
                        self.alias_depth += 1;
                        self.ann_var_scopes.push(scope);
                        let res = self.lower_type_expr(&target);
                        self.ann_var_scopes.pop();
                        self.alias_depth -= 1;
                        res
                    }
                    None => Err(Syntax::error(
                        &format!("Unknown type `{}` in type annotation", other),
                        span,
                    )),
                },
            },
            TypeExpr::Union(members) => {
                let mut lowered = Vec::with_capacity(members.len());
                for m in members {
                    lowered.push(self.lower_type_expr(m)?);
                }
                match lowered.len() {
                    0 => Ok(SimpleTy::Bot),
                    1 => Ok(lowered.pop().unwrap()),
                    _ => Ok(SimpleTy::Union(lowered)),
                }
            }
        }
    }

    /// Computes fixed-point parameter variance (`Bivariant`, `Covariant`,
    /// `Contravariant`, `Invariant`) for every declared ADT so contravariant
    /// ADTs such as `type Sink a = | Sink (a -> ())` are checked soundly.
    fn recompute_adt_variances(&mut self) {
        let adt_names: Vec<String> = self
            .type_defs
            .iter()
            .filter_map(|(k, v)| matches!(v, TypeDef::Adt(_)).then_some(k.clone()))
            .collect();
        if adt_names.is_empty() {
            return;
        }
        let max_iters = adt_names.len() * 4 + 4;
        for _ in 0..max_iters {
            let mut changed = false;
            let snapshot = self.type_defs.clone();
            for name in &adt_names {
                let Some(TypeDef::Adt(adt)) = snapshot.get(name) else {
                    continue;
                };
                let mut next = vec![super::Variance::Bivariant; adt.params.len()];
                for payload_opt in adt.constructors.values() {
                    if let Some(te) = payload_opt {
                        collect_type_expr_variance(
                            &te.item,
                            &adt.params,
                            super::Variance::Covariant,
                            &snapshot,
                            &mut next,
                            0,
                        );
                    }
                }
                if let Some(TypeDef::Adt(live)) = self.type_defs.get_mut(name) {
                    if live.variances != next {
                        live.variances = next;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn infer_builtin(&mut self, builtin: Builtin) -> SimpleTy {
        let pure_fn = |u: &mut Self, a: SimpleTy, r: SimpleTy| SimpleTy::Function {
            arg: Box::new(a),
            ret: Box::new(r),
            eff: u.fresh_var_id(),
        };
        let cond_fn = |u: &mut Self, a: SimpleTy, r: SimpleTy| {
            let eff = u.fresh_var_id();
            u.vars[eff.0]
                .lower_bounds
                .push(SimpleTy::EffectTag("Condition".into()));
            SimpleTy::Function {
                arg: Box::new(a),
                ret: Box::new(r),
                eff,
            }
        };
        match builtin {
            Builtin::MapEmpty => pure_fn(
                self,
                SimpleTy::Unit,
                SimpleTy::Map(Box::new(SimpleTy::Bot), Box::new(SimpleTy::Bot)),
            ),
            Builtin::MapFrom => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::List(Box::new(SimpleTy::Tuple(vec![k.clone(), v.clone()]))),
                    SimpleTy::Map(Box::new(k), Box::new(v)),
                )
            }
            Builtin::MapGet => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Tuple(vec![
                        SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone())),
                        k,
                    ]),
                    SimpleTy::Union(vec![
                        SimpleTy::Label("Some".into(), Box::new(v)),
                        SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                    ]),
                )
            }
            Builtin::MapAssoc => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone()));
                pure_fn(self, SimpleTy::Tuple(vec![m.clone(), k, v]), m)
            }
            Builtin::MapDissoc => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k.clone()), Box::new(v));
                pure_fn(self, SimpleTy::Tuple(vec![m.clone(), k]), m)
            }
            Builtin::MapMerge => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                let m = SimpleTy::Map(Box::new(k), Box::new(v));
                pure_fn(self, SimpleTy::Tuple(vec![m.clone(), m.clone()]), m)
            }
            Builtin::MapHas => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Tuple(vec![SimpleTy::Map(Box::new(k.clone()), Box::new(v)), k]),
                    SimpleTy::Bool,
                )
            }
            Builtin::MapCount => pure_fn(
                self,
                SimpleTy::Map(Box::new(SimpleTy::Top), Box::new(SimpleTy::Top)),
                SimpleTy::Int,
            ),
            Builtin::MapKeys => {
                let k = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Map(Box::new(k.clone()), Box::new(SimpleTy::Top)),
                    SimpleTy::List(Box::new(k)),
                )
            }
            Builtin::MapVals => {
                let v = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Map(Box::new(SimpleTy::Top), Box::new(v.clone())),
                    SimpleTy::List(Box::new(v)),
                )
            }
            Builtin::MapEntries => {
                let k = self.fresh_var();
                let v = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Map(Box::new(k.clone()), Box::new(v.clone())),
                    SimpleTy::List(Box::new(SimpleTy::Tuple(vec![k, v]))),
                )
            }
            Builtin::SetEmpty => pure_fn(self, SimpleTy::Unit, SimpleTy::Set(Box::new(SimpleTy::Bot))),
            Builtin::SetFrom => {
                let a = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::List(Box::new(a.clone())),
                    SimpleTy::Set(Box::new(a)),
                )
            }
            Builtin::SetConj | Builtin::SetDisj => {
                let a = self.fresh_var();
                let s = SimpleTy::Set(Box::new(a.clone()));
                pure_fn(self, SimpleTy::Tuple(vec![s.clone(), a]), s)
            }
            Builtin::SetHas => {
                let a = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Tuple(vec![SimpleTy::Set(Box::new(a.clone())), a]),
                    SimpleTy::Bool,
                )
            }
            Builtin::SetCount => pure_fn(self, SimpleTy::Set(Box::new(SimpleTy::Top)), SimpleTy::Int),
            Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDiff => {
                let a = self.fresh_var();
                let s = SimpleTy::Set(Box::new(a));
                pure_fn(self, SimpleTy::Tuple(vec![s.clone(), s.clone()]), s)
            }
            Builtin::SetToList => {
                let a = self.fresh_var();
                pure_fn(
                    self,
                    SimpleTy::Set(Box::new(a.clone())),
                    SimpleTy::List(Box::new(a)),
                )
            }
            Builtin::StrLen => pure_fn(self, SimpleTy::String, SimpleTy::Int),
            Builtin::StrSplit => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String]),
                SimpleTy::List(Box::new(SimpleTy::String)),
            ),
            Builtin::StrJoin => pure_fn(
                self,
                SimpleTy::Tuple(vec![
                    SimpleTy::String,
                    SimpleTy::List(Box::new(SimpleTy::String)),
                ]),
                SimpleTy::String,
            ),
            Builtin::StrTrim | Builtin::StrUpper | Builtin::StrLower => {
                pure_fn(self, SimpleTy::String, SimpleTy::String)
            }
            Builtin::StrContains | Builtin::StrStartsWith | Builtin::StrEndsWith => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String]),
                SimpleTy::Bool,
            ),
            Builtin::StrReplace => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::String, SimpleTy::String]),
                SimpleTy::String,
            ),
            Builtin::StrChars | Builtin::StrScalars | Builtin::StrGraphemes => {
                pure_fn(self, SimpleTy::String, SimpleTy::List(Box::new(SimpleTy::String)))
            }
            Builtin::StrBytes => {
                pure_fn(self, SimpleTy::String, SimpleTy::List(Box::new(SimpleTy::Int)))
            }
            Builtin::StrSlice => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::String, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::String,
            ),
            Builtin::ToString => pure_fn(self, SimpleTy::Top, SimpleTy::String),
            Builtin::Abs => {
                let a = self.fresh_numeric_var();
                pure_fn(self, a.clone(), a)
            }
            Builtin::Min | Builtin::Max => {
                let a = self.fresh_numeric_var();
                pure_fn(self, SimpleTy::Tuple(vec![a.clone(), a.clone()]), a)
            }
            Builtin::Clamp => {
                let a = self.fresh_numeric_var();
                pure_fn(self, SimpleTy::Tuple(vec![a.clone(), a.clone(), a.clone()]), a)
            }
            Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::FloatToInt => {
                cond_fn(self, SimpleTy::Float, SimpleTy::Int)
            }
            Builtin::Sqrt
            | Builtin::Exp
            | Builtin::Ln
            | Builtin::Sin
            | Builtin::Cos
            | Builtin::Tan => pure_fn(self, SimpleTy::Float, SimpleTy::Float),
            Builtin::IntToFloat => pure_fn(self, SimpleTy::Int, SimpleTy::Float),
            Builtin::ParseInt => pure_fn(
                self,
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Int)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::ParseFloat => pure_fn(
                self,
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Float)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BitAnd
            | Builtin::BitOr
            | Builtin::BitXor
            | Builtin::BitShl
            | Builtin::BitShr => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Int,
            ),
            Builtin::BitNot => pure_fn(self, SimpleTy::Int, SimpleTy::Int),
            Builtin::RecordKeys => pure_fn(
                self,
                SimpleTy::Record(BTreeMap::new()),
                SimpleTy::List(Box::new(SimpleTy::String)),
            ),
            Builtin::RecordHas => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Record(BTreeMap::new()), SimpleTy::String]),
                SimpleTy::Bool,
            ),
            Builtin::RecordToMap => pure_fn(
                self,
                SimpleTy::Record(BTreeMap::new()),
                SimpleTy::Map(Box::new(SimpleTy::String), Box::new(SimpleTy::Top)),
            ),
            Builtin::SealProtocol => pure_fn(self, SimpleTy::Top, SimpleTy::Unit),
            Builtin::RatFromInt => pure_fn(self, SimpleTy::Int, SimpleTy::Rat),
            Builtin::RatNum | Builtin::RatDen => cond_fn(self, SimpleTy::Rat, SimpleTy::Int),
            Builtin::RatToFloat => pure_fn(self, SimpleTy::Rat, SimpleTy::Float),
            Builtin::BytesEmpty => pure_fn(self, SimpleTy::Unit, SimpleTy::Bytes),
            Builtin::BytesFromList => cond_fn(self, SimpleTy::List(Box::new(SimpleTy::Int)), SimpleTy::Bytes),
            Builtin::BytesToList => {
                pure_fn(self, SimpleTy::Bytes, SimpleTy::List(Box::new(SimpleTy::Int)))
            }
            Builtin::BytesFromStr => pure_fn(self, SimpleTy::String, SimpleTy::Bytes),
            Builtin::BytesToStr => pure_fn(
                self,
                SimpleTy::Bytes,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::String)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BytesLen => pure_fn(self, SimpleTy::Bytes, SimpleTy::Int),
            Builtin::BytesGet | Builtin::BytesReadU32Be | Builtin::BytesReadU64Be => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int]),
                SimpleTy::Union(vec![
                    SimpleTy::Label("Some".into(), Box::new(SimpleTy::Int)),
                    SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                ]),
            ),
            Builtin::BytesSet => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesPush => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesSlice => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesXor => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Bytes, SimpleTy::Bytes]),
                SimpleTy::Bytes,
            ),
            Builtin::BytesToHex => pure_fn(self, SimpleTy::Bytes, SimpleTy::String),
            Builtin::BytesFromHex => pure_fn(
                self,
                SimpleTy::String,
                SimpleTy::Union(vec![
                    SimpleTy::Label("Ok".into(), Box::new(SimpleTy::Bytes)),
                    SimpleTy::Label("Err".into(), Box::new(SimpleTy::String)),
                ]),
            ),
            Builtin::BytesWriteU32Be => cond_fn(self, SimpleTy::Int, SimpleTy::Bytes),
            Builtin::BytesWriteU64Be => pure_fn(self, SimpleTy::Int, SimpleTy::Bytes),
            Builtin::F64Zeros => cond_fn(self, SimpleTy::Int, SimpleTy::FloatArray),
            Builtin::F64FromList => pure_fn(
                self,
                SimpleTy::List(Box::new(SimpleTy::Float)),
                SimpleTy::FloatArray,
            ),
            Builtin::F64ToList => pure_fn(
                self,
                SimpleTy::FloatArray,
                SimpleTy::List(Box::new(SimpleTy::Float)),
            ),
            Builtin::F64Len => pure_fn(self, SimpleTy::FloatArray, SimpleTy::Int),
            Builtin::F64Get => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int]),
                SimpleTy::Union(vec![
                    SimpleTy::Label("Some".into(), Box::new(SimpleTy::Float)),
                    SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                ]),
            ),
            Builtin::F64Set => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int, SimpleTy::Float]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Push => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Float]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Slice => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::Int, SimpleTy::Int]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Sum => pure_fn(self, SimpleTy::FloatArray, SimpleTy::Float),
            Builtin::F64Dot => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::FloatArray]),
                SimpleTy::Float,
            ),
            Builtin::F64Add => cond_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::FloatArray, SimpleTy::FloatArray]),
                SimpleTy::FloatArray,
            ),
            Builtin::F64Scale => pure_fn(
                self,
                SimpleTy::Tuple(vec![SimpleTy::Float, SimpleTy::FloatArray]),
                SimpleTy::FloatArray,
            ),
            Builtin::ListReverse => {
                let a = self.fresh_var();
                let list = SimpleTy::List(Box::new(a));
                pure_fn(self, list.clone(), list)
            }
            Builtin::U64Add
            | Builtin::U64Sub
            | Builtin::U64Mul
            | Builtin::U64Shr
            | Builtin::U64Rotl
            | Builtin::U64Rotr => {
                pure_fn(self, SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]), SimpleTy::Int)
            }
            Builtin::U64Div | Builtin::U64Rem => {
                cond_fn(self, SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]), SimpleTy::Int)
            }
            Builtin::U64Lt | Builtin::U64Le => {
                pure_fn(self, SimpleTy::Tuple(vec![SimpleTy::Int, SimpleTy::Int]), SimpleTy::Bool)
            }
            Builtin::U64ToString => pure_fn(self, SimpleTy::Int, SimpleTy::String),
            Builtin::RegexMatch
            | Builtin::RegexFindAll
            | Builtin::RegexReplace
            | Builtin::GrammarParse
            | Builtin::GrammarTrace => cond_fn(self, SimpleTy::Top, SimpleTy::Top),
            Builtin::GrammarParseTree => cond_fn(
                self,
                SimpleTy::Top,
                SimpleTy::Union(vec![
                    SimpleTy::Label(
                        "Some".into(),
                        Box::new(SimpleTy::Named("Parse-Node".into(), vec![])),
                    ),
                    SimpleTy::Label("None".into(), Box::new(SimpleTy::Unit)),
                ]),
            ),
            Builtin::IsUnit
            | Builtin::IsInt
            | Builtin::IsFloat
            | Builtin::IsRat
            | Builtin::IsBool
            | Builtin::IsString
            | Builtin::IsList
            | Builtin::IsRecord
            | Builtin::IsMap
            | Builtin::IsSet
            | Builtin::IsBytes
            | Builtin::IsFloatArray
            | Builtin::IsRegex => pure_fn(self, SimpleTy::Top, SimpleTy::Bool),
        }
    }
}

fn extract_type_guard(expr: &Spanned<SST>) -> Option<(UniqueSymbol, TypePred)> {
    if let SST::Base(Base::Call(fun, arg)) = &expr.item {
        if let (SST::Base(Base::Builtin(b)), SST::Base(Base::Symbol(sym))) = (&fun.item, &arg.item)
        {
            return TypePred::from_builtin(*b).map(|pred| (*sym, pred));
        }
    }
    None
}

fn scalar_pred_ty(pred: TypePred) -> Option<SimpleTy> {
    match pred {
        TypePred::Unit => Some(SimpleTy::Unit),
        TypePred::Int => Some(SimpleTy::Int),
        TypePred::Float => Some(SimpleTy::Float),
        TypePred::Rat => Some(SimpleTy::Rat),
        TypePred::Bool => Some(SimpleTy::Bool),
        TypePred::String => Some(SimpleTy::String),
        TypePred::List | TypePred::Record | TypePred::Map | TypePred::Set => None,
    }
}

fn pattern_to_exhaust_ty(pat: &Pattern<UniqueSymbol>) -> Ty {
    match pat {
        Pattern::Lit(Lit::Unit) => Ty::Unit,
        Pattern::Lit(Lit::Boolean(_)) => Ty::Bool,
        Pattern::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| pattern_to_exhaust_ty(&e.item))
                .collect(),
        ),
        Pattern::List { head, .. } => {
            let elem = head
                .first()
                .map(|e| pattern_to_exhaust_ty(&e.item))
                .unwrap_or(Ty::Var(crate::common::ty::TyVarId(0)));
            Ty::List(Box::new(elem))
        }
        Pattern::Record(fields) => {
            let mapped: BTreeMap<String, Ty> = fields
                .iter()
                .map(|(k, sub)| (k.clone(), pattern_to_exhaust_ty(&sub.item)))
                .collect();
            Ty::Record(crate::common::ty::FieldRow::from_fields(mapped, None))
        }
        Pattern::Typed(inner, _) => pattern_to_exhaust_ty(&inner.item),
        _ => Ty::Var(crate::common::ty::TyVarId(0)),
    }
}

fn single_pattern_sym(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) => single_pattern_sym(&inner.item),
        _ => None,
    }
}

fn is_unconditional_wildcard(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) => true,
        Pattern::Typed(inner, _) => is_unconditional_wildcard(&inner.item),
        _ => false,
    }
}

fn is_irrefutable_handle_pattern(pat: &Pattern<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(Lit::Unit) => true,
        Pattern::Typed(inner, _) => is_irrefutable_handle_pattern(&inner.item),
        Pattern::Tuple(elems) => elems.iter().all(|e| is_irrefutable_handle_pattern(&e.item)),
        Pattern::Record(fields) => fields
            .iter()
            .all(|(_, p)| is_irrefutable_handle_pattern(&p.item)),
        Pattern::Lit(_) | Pattern::Label(_, _) | Pattern::List { .. } => false,
    }
}

fn is_non_expansive(sst: &Spanned<SST>) -> bool {
    match &sst.item {
        SST::ScopedLambda(_) | SST::ScopedModule(_) => true,
        SST::Base(base) => match base {
            Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Builtin(_)
            | Base::Wildcard => true,
            Base::Tuple(xs) | Base::List(xs) => xs.iter().all(is_non_expansive),
            Base::Record(fs) => fs.iter().all(|(_, v)| is_non_expansive(v)),
            Base::TypeAscribe(inner, _) => is_non_expansive(inner),
            _ => false,
        },
        _ => false,
    }
}

fn pattern_has_mut(pat: &Pattern<UniqueSymbol>, mutable: &HashSet<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Symbol(sym) => mutable.contains(sym),
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            pattern_has_mut(&inner.item, mutable)
        }
        Pattern::Tuple(xs) => {
            xs.iter().any(|x| pattern_has_mut(&x.item, mutable))
        }
        Pattern::List { head, rest } => {
            head.iter().any(|x| pattern_has_mut(&x.item, mutable))
                || rest
                    .as_ref()
                    .is_some_and(|r| pattern_has_mut(&r.item, mutable))
        }
        Pattern::Record(fs) => fs.iter().any(|(_, p)| pattern_has_mut(&p.item, mutable)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

fn collect_sst_refs(sst: &Spanned<SST>, refs: &mut HashSet<UniqueSymbol>) {
    match &sst.item {
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::Builtin(_)
            | Base::TypeDecl(_)
            | Base::Protocol(_)
            | Base::Use(_) => {}
            Base::Extend {
                protocol, methods, ..
            } => {
                collect_sst_refs(protocol, refs);
                for (_, expr) in methods {
                    collect_sst_refs(expr, refs);
                }
            }
            Base::Symbol(sym) => {
                refs.insert(*sym);
            }
            Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
                for x in xs {
                    collect_sst_refs(x, refs);
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::RecordUpdate(base, fs) => {
                collect_sst_refs(base, refs);
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::Field(r, _)
            | Base::Module(r)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => collect_sst_refs(r, refs),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_sst_refs(a, refs);
                collect_sst_refs(b, refs);
            }
            Base::If(c, t, e) => {
                collect_sst_refs(c, refs);
                collect_sst_refs(t, refs);
                collect_sst_refs(e, refs);
            }
            Base::Match(s, arms) => {
                collect_sst_refs(s, refs);
                for a in arms {
                    if let Some(g) = &a.guard {
                        collect_sst_refs(g, refs);
                    }
                    collect_sst_refs(&a.body, refs);
                }
            }
            Base::Restart { body, arms } => {
                collect_sst_refs(body, refs);
                for a in arms {
                    collect_sst_refs(&a.body, refs);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_sst_refs(body, refs);
                for a in arms {
                    collect_sst_refs(&a.effect, refs);
                    collect_sst_refs(&a.body, refs);
                }
            }
        },
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => collect_sst_refs(&sl.body, refs),
        SST::ScopedModule(sm) => collect_sst_refs(&sm.body, refs),
        SST::ScopedHandle(sh) => {
            collect_sst_refs(&sh.body, refs);
            for a in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &a.matcher {
                    collect_sst_refs(eff, refs);
                }
                collect_sst_refs(&a.body, refs);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_sst_refs(&sr.body, refs);
            for a in &sr.arms {
                collect_sst_refs(&a.body, refs);
            }
        }
    }
}

/// Returns `true` when `expr` carries an explicit top-level or lambda-return
/// type ascription (`expr: T` or `x -> (body: T)`).
fn expr_has_explicit_return_annot(expr: &Spanned<SST>) -> bool {
    match &expr.item {
        SST::Base(Base::TypeAscribe(_, _)) => true,
        SST::ScopedLambda(sl) => expr_has_explicit_return_annot(&sl.body),
        SST::Base(Base::Block(stmts)) => stmts
            .last()
            .is_some_and(|s| expr_has_explicit_return_annot(s)),
        _ => false,
    }
}

/// Accumulates parameter polarity across a `TypeExpr` for ADT variance inference.
fn collect_type_expr_variance(
    te: &TypeExpr,
    params: &[SharedSymbol],
    pol: super::Variance,
    type_defs: &HashMap<String, TypeDef>,
    out: &mut [super::Variance],
    depth: usize,
) {
    if depth > super::MAX_ALIAS_DEPTH {
        return;
    }
    match te {
        TypeExpr::Unit
        | TypeExpr::Int
        | TypeExpr::Float
        | TypeExpr::Bool
        | TypeExpr::String
        | TypeExpr::Wildcard => {}
        TypeExpr::Var(sym) => {
            if let Some(idx) = params.iter().position(|p| p == sym) {
                out[idx] = out[idx].join(pol);
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) => {
            for x in xs {
                collect_type_expr_variance(&x.item, params, pol, type_defs, out, depth + 1);
            }
        }
        TypeExpr::List(e) => {
            collect_type_expr_variance(&e.item, params, pol, type_defs, out, depth + 1);
        }
        TypeExpr::Record { fields, .. } => {
            for (_, v) in fields {
                collect_type_expr_variance(&v.item, params, pol, type_defs, out, depth + 1);
            }
        }
        TypeExpr::Function { arg, ret, .. } => {
            collect_type_expr_variance(&arg.item, params, pol.flip(), type_defs, out, depth + 1);
            collect_type_expr_variance(&ret.item, params, pol, type_defs, out, depth + 1);
        }
        TypeExpr::Named(name, args) => match type_defs.get(name) {
            Some(TypeDef::Adt(target)) => {
                for (i, a) in args.iter().enumerate() {
                    let arg_v = target
                        .variances
                        .get(i)
                        .copied()
                        .unwrap_or(super::Variance::Covariant);
                    collect_type_expr_variance(
                        &a.item,
                        params,
                        pol.compose(arg_v),
                        type_defs,
                        out,
                        depth + 1,
                    );
                }
            }
            Some(TypeDef::Alias {
                params: alias_params,
                target,
            }) => {
                // Compute variance of each alias parameter inside `target`, then compose.
                let mut alias_v = vec![super::Variance::Bivariant; alias_params.len()];
                collect_type_expr_variance(
                    &target.item,
                    alias_params,
                    super::Variance::Covariant,
                    type_defs,
                    &mut alias_v,
                    depth + 1,
                );
                for (i, a) in args.iter().enumerate() {
                    let av = alias_v
                        .get(i)
                        .copied()
                        .unwrap_or(super::Variance::Covariant);
                    collect_type_expr_variance(
                        &a.item,
                        params,
                        pol.compose(av),
                        type_defs,
                        out,
                        depth + 1,
                    );
                }
            }
            None => {
                // Built-in immutable containers (`Map`, `Set`) are covariant in all arguments.
                for a in args {
                    collect_type_expr_variance(&a.item, params, pol, type_defs, out, depth + 1);
                }
            }
        },
    }
}
