//! Dotty-style Hybrid B opt-in set-theoretic unions (`A | B`) and flow-sensitive
//! occurrence typing inside [`Unifier`].
//!
//! Unlike Polar Algebraic Subtyping (`Simple-Sub` / Hybrid A), Hybrid B keeps
//! strict Hindley-Milner inference by default: unannotated branch mismatches
//! (`if flag { 443 } else { "8080" }`) remain immediate compile errors. Unions
//! are introduced only through explicit type annotations (`Int | String`,
//! `String | [String]`, `Map String (Int | String)`), verified bidirectionally,
//! and safely narrowed via `is-*` type predicates in `if` and `match` guards.

use crate::{
    common::{
        data::Builtin,
        lit::Lit,
        span::{Span, Spanned},
        ty::{EffectRow, Scheme, Ty},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, MatchArm, Pattern, ScopedLambda, SST},
    },
};

use super::Unifier;

/// Runtime type-test predicates recognized for flow-sensitive occurrence typing
/// inside `if is-* x { ... } else { ... }` and `match` guards.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TypePred {
    Unit,
    Int,
    Float,
    Rat,
    Bool,
    String,
    List,
    Record,
    Map,
    Set,
    Bytes,
    FloatArray,
    Regex,
}

impl TypePred {
    pub(super) fn from_builtin(b: Builtin) -> Option<Self> {
        match b {
            Builtin::IsUnit => Some(TypePred::Unit),
            Builtin::IsInt => Some(TypePred::Int),
            Builtin::IsFloat => Some(TypePred::Float),
            Builtin::IsRat => Some(TypePred::Rat),
            Builtin::IsBool => Some(TypePred::Bool),
            Builtin::IsString => Some(TypePred::String),
            Builtin::IsList => Some(TypePred::List),
            Builtin::IsRecord => Some(TypePred::Record),
            Builtin::IsMap => Some(TypePred::Map),
            Builtin::IsSet => Some(TypePred::Set),
            Builtin::IsBytes => Some(TypePred::Bytes),
            Builtin::IsFloatArray => Some(TypePred::FloatArray),
            Builtin::IsRegex => Some(TypePred::Regex),
            _ => None,
        }
    }
}

/// Extracts `(symbol, pred)` from a condition like `is-string x`.
pub(super) fn extract_type_guard(cond: &Spanned<SST>) -> Option<(UniqueSymbol, TypePred)> {
    match &cond.item {
        SST::Base(Base::Call(fun, arg)) => {
            let pred = match &fun.item {
                SST::Base(Base::Builtin(b)) => TypePred::from_builtin(*b)?,
                _ => return None,
            };
            if let SST::Base(Base::Symbol(sym)) = &arg.item {
                Some((*sym, pred))
            } else {
                None
            }
        }
        _ => None,
    }
}

impl Unifier {
    /// Returns `true` if `ty` (after pruning links) contains any `Ty::Union`.
    pub(super) fn ty_contains_union(&self, ty: &Ty) -> bool {
        match self.prune_ty(ty) {
            Ty::Union(_) => true,
            Ty::Tuple(xs) => xs.iter().any(|x| self.ty_contains_union(x)),
            Ty::List(e) | Ty::Set(e) => self.ty_contains_union(&e),
            Ty::Map(k, v) => self.ty_contains_union(&k) || self.ty_contains_union(&v),
            Ty::Function { arg, ret, .. } => {
                self.ty_contains_union(&arg) || self.ty_contains_union(&ret)
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                fields.values().any(|v| self.ty_contains_union(v))
            }
            Ty::Named(_, args) => args.iter().any(|a| self.ty_contains_union(a)),
            Ty::EffectHandle { arg, ret, .. } => {
                self.ty_contains_union(&arg) || self.ty_contains_union(&ret)
            }
            _ => false,
        }
    }

    fn ty_matches_pred(&self, ty: &Ty, pred: TypePred) -> bool {
        match (self.prune_ty(ty), pred) {
            (Ty::Unit, TypePred::Unit) => true,
            (Ty::Int, TypePred::Int) => true,
            (Ty::Float, TypePred::Float) => true,
            (Ty::Rat, TypePred::Rat) => true,
            (Ty::Bool, TypePred::Bool) => true,
            (Ty::String, TypePred::String) => true,
            (Ty::List(_), TypePred::List) => true,
            (Ty::Record(_), TypePred::Record) => true,
            (Ty::Map(_, _), TypePred::Map) => true,
            (Ty::Set(_), TypePred::Set) => true,
            (Ty::Bytes, TypePred::Bytes) => true,
            (Ty::FloatArray, TypePred::FloatArray) => true,
            (Ty::Regex, TypePred::Regex) => true,
            _ => false,
        }
    }

    fn partition_union_by_pred(&self, members: &[Ty], pred: TypePred) -> (Vec<Ty>, Vec<Ty>) {
        let mut matched = Vec::new();
        let mut rest = Vec::new();
        for m in members {
            if self.ty_matches_pred(m, pred) {
                matched.push(m.clone());
            } else {
                rest.push(m.clone());
            }
        }
        (matched, rest)
    }

    /// Checks `actual <: expected` in Hybrid B mode, using transactional
    /// unification snapshots when checking against explicit `Ty::Union` members.
    pub(super) fn check_subtype(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        if !self.hybrid_unions
            || (!self.ty_contains_union(actual) && !self.ty_contains_union(expected))
        {
            return self.unify(actual, expected, span);
        }

        let a = self.prune_ty(actual);
        let b = self.prune_ty(expected);

        match (a, b) {
            // Passing a union into a polymorphic type variable (`is-int x`, `to-string x`, `id x`):
            // bind directly (bind_ty_var still rejects `Addable` / `Numeric` vars soundly).
            (Ty::Union(lhs_members), Ty::Var(v)) => {
                self.unify(&Ty::Union(lhs_members), &Ty::Var(v), span)
            }
            // Left union: EVERY member of `lhs_members` must satisfy `rhs`.
            (Ty::Union(lhs_members), rhs) => {
                for m in &lhs_members {
                    self.check_subtype(m, &rhs, span)?;
                }
                Ok(())
            }
            // Right union: `lhs` must satisfy at least one member of `rhs_members`.
            (lhs, Ty::Union(rhs_members)) => {
                if let Ty::Var(_) = lhs {
                    return self.unify(&lhs, &Ty::Union(rhs_members), span);
                }
                let snap_ty = self.ty_vars.clone();
                let snap_row = self.row_vars.clone();
                for candidate in &rhs_members {
                    if self.check_subtype(&lhs, candidate, span).is_ok() {
                        return Ok(());
                    }
                    self.ty_vars = snap_ty.clone();
                    self.row_vars = snap_row.clone();
                }
                Err(Syntax::error(
                    &format!(
                        "Type mismatch: `{}` is not a member of union `{}`",
                        self.resolve_ty(&lhs),
                        self.resolve_ty(&Ty::Union(rhs_members))
                    ),
                    span,
                ))
            }
            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => {
                self.check_subtype(&x, &y, span)
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.check_subtype(&k1, &k2, span)?;
                self.check_subtype(&v1, &v2, span)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.check_subtype(x, y, span)?;
                }
                Ok(())
            }
            (
                Ty::Function {
                    arg: a1,
                    ret: r1,
                    effect: e1,
                },
                Ty::Function {
                    arg: a2,
                    ret: r2,
                    effect: e2,
                },
            ) => {
                // Contravariant argument, covariant return, unified effects.
                self.check_subtype(&a2, &a1, span)?;
                self.check_subtype(&r1, &r2, span)?;
                self.unify_effect_row(&e1, &e2, span)
            }
            (Ty::Record(r1), Ty::Record(r2)) => {
                let (f1, t1) = self.flatten_field_row(&r1);
                let (f2, t2) = self.flatten_field_row(&r2);
                for (k, exp_ty) in &f2 {
                    match f1.get(k) {
                        Some(act_ty) => self.check_subtype(act_ty, exp_ty, span)?,
                        None => {
                            if t1.is_some() {
                                self.unify(&Ty::Record(r1.clone()), &Ty::Record(r2.clone()), span)?;
                                return Ok(());
                            }
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` is missing required field `{}`",
                                    self.resolve_ty(&Ty::Record(r1)),
                                    k
                                ),
                                span,
                            ));
                        }
                    }
                }
                if t2.is_none() {
                    for k in f1.keys() {
                        if !f2.contains_key(k) {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` has unexpected extra field `{}` (expected `{}`)",
                                    self.resolve_ty(&Ty::Record(r1)),
                                    k,
                                    self.resolve_ty(&Ty::Record(r2))
                                ),
                                span,
                            ));
                        }
                    }
                }
                Ok(())
            }
            (lhs, rhs) => self.unify(&lhs, &rhs, span),
        }
    }

    /// Bidirectional expression checking against an expected type containing an
    /// explicit Hybrid B union (`Int | String`, `[Int | String]`,
    /// `Map String (Int | String)`, `Bool -> Int | String`, etc.).
    pub(super) fn check_expr(
        &mut self,
        expr: &Spanned<SST>,
        expected: &Ty,
        eff: &EffectRow,
    ) -> Result<(), Syntax> {
        let exp = self.prune_ty(expected);
        if !self.hybrid_unions || !self.ty_contains_union(&exp) {
            let actual = self.infer(expr, eff)?;
            return self.unify(&actual, &exp, &expr.span);
        }

        match (&expr.item, &exp) {
            (SST::Base(Base::Block(stmts)), _) => {
                if stmts.is_empty() {
                    return self.check_subtype(&Ty::Unit, &exp, &expr.span);
                }
                let last_idx = stmts.len() - 1;
                if last_idx > 0 {
                    let _ = self.infer_block(&stmts[..last_idx], eff)?;
                }
                self.check_expr(&stmts[last_idx], &exp, eff)
            }
            (SST::Base(Base::If(cond, then_b, else_b)), _) => {
                let _ = self.infer_if_hybrid(cond, then_b, else_b, Some(&exp), eff, &expr.span)?;
                Ok(())
            }
            (SST::Base(Base::Match(scrutinee, arms)), _) => {
                let _ = self.infer_match_with_expected(
                    scrutinee,
                    arms,
                    Some(&exp),
                    eff,
                    &expr.span,
                )?;
                Ok(())
            }
            (
                SST::ScopedLambda(ScopedLambda { arg, body, .. }),
                Ty::Function {
                    arg: exp_arg,
                    ret: exp_ret,
                    effect: exp_eff,
                },
            ) => {
                self.ann_var_scopes.push(HashMap::new());
                let mut bound = Vec::new();
                if let Err(err) = self.bind_pattern(arg, exp_arg, &mut bound, false) {
                    self.ann_var_scopes.pop();
                    return Err(err);
                }
                let mut saved = Vec::with_capacity(bound.len());
                for (sym, ty) in bound {
                    saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
                }
                let res = self.check_expr(body, exp_ret, exp_eff);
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
                self.ann_var_scopes.pop();
                res
            }
            (SST::Base(Base::List(items)), Ty::List(elem_exp)) => {
                for item in items {
                    self.check_expr(item, elem_exp, eff)?;
                }
                Ok(())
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
                                self.resolve_ty(&exp)
                            ),
                            &v.span,
                        ));
                    }
                }
                for req_k in exp_fields.keys() {
                    if !fields.iter().any(|(k, _)| k == req_k) {
                        return Err(Syntax::error(
                            &format!("Record literal is missing required field `{}`", req_k),
                            &expr.span,
                        ));
                    }
                }
                Ok(())
            }
            (SST::Base(Base::Call(fun, arg)), Ty::Map(k_exp, v_exp)) => match &fun.item {
                SST::Base(Base::Builtin(Builtin::MapFrom)) => {
                    let entries_exp = Ty::List(Box::new(Ty::Tuple(vec![
                        (**k_exp).clone(),
                        (**v_exp).clone(),
                    ])));
                    self.check_expr(arg, &entries_exp, eff)
                }
                SST::Base(Base::Builtin(Builtin::MapAssoc)) => {
                    let tuple_exp = Ty::Tuple(vec![
                        exp.clone(),
                        (**k_exp).clone(),
                        (**v_exp).clone(),
                    ]);
                    self.check_expr(arg, &tuple_exp, eff)
                }
                SST::Base(Base::Builtin(Builtin::RecordToMap)) => {
                    self.check_subtype(&Ty::String, k_exp, &expr.span)?;
                    let rec_ty = self.infer(arg, eff)?;
                    let open_row = self.fresh_field_row();
                    self.unify(&rec_ty, &Ty::Record(open_row), &arg.span)?;
                    if let Ty::Record(row) = self.prune_ty(&rec_ty) {
                        let (fields, _) = self.flatten_field_row(&row);
                        for (_, field_ty) in fields {
                            self.check_subtype(&field_ty, v_exp, &arg.span)?;
                        }
                    }
                    Ok(())
                }
                _ => {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                }
            },
            (SST::Base(Base::Call(fun, arg)), Ty::Set(elem_exp)) => match &fun.item {
                SST::Base(Base::Builtin(Builtin::SetFrom)) => {
                    let list_exp = Ty::List(elem_exp.clone());
                    self.check_expr(arg, &list_exp, eff)
                }
                _ => {
                    let actual = self.infer(expr, eff)?;
                    self.check_subtype(&actual, &exp, &expr.span)
                }
            },
            (SST::Base(Base::TypeAscribe(inner, ty_expr)), _) => {
                let ann_ty = self.resolve_type_expr(ty_expr)?;
                self.check_expr(inner, &ann_ty, eff)?;
                self.check_subtype(&ann_ty, &exp, &ty_expr.span)
            }
            _ => {
                let actual = self.infer(expr, eff)?;
                self.check_subtype(&actual, &exp, &expr.span)
            }
        }
    }

    /// Hybrid B `if` inference with flow-sensitive occurrence typing on
    /// `if is-* x { ... } else { ... }` and optional bidirectional target type.
    pub(super) fn infer_if_hybrid(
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

        // Flow-sensitive narrowing when `cond` is `is-* x` and `x` has a `Ty::Union`.
        if self.hybrid_unions {
            if let Some((sym, pred)) = extract_type_guard(cond) {
                if let Some(orig_scheme) = self.env.get(&sym).cloned() {
                    if let Ty::Union(members) = self.prune_ty(&orig_scheme.ty) {
                        let (matched, rest) = self.partition_union_by_pred(&members, pred);
                        if !matched.is_empty() {
                            self.env.insert(sym, Scheme::mono(Ty::union(matched)));
                        }
                        let then_res = match expected {
                            Some(exp) => self.check_expr(then_b, exp, eff).map(|()| exp.clone()),
                            None => self.infer(then_b, eff),
                        };

                        if !rest.is_empty() {
                            self.env.insert(sym, Scheme::mono(Ty::union(rest)));
                        } else {
                            self.env.insert(sym, orig_scheme.clone());
                        }
                        let else_res = match expected {
                            Some(exp) => self.check_expr(else_b, exp, eff).map(|()| exp.clone()),
                            None => self.infer(else_b, eff),
                        };

                        self.env.insert(sym, orig_scheme);

                        let then_ty = then_res?;
                        let else_ty = else_res?;
                        if expected.is_none() {
                            self.unify(&then_ty, &else_ty, span)?;
                        }
                        return Ok(then_ty);
                    }
                }
            }
        }

        if let Some(exp) = expected {
            self.check_expr(then_b, exp, eff)?;
            self.check_expr(else_b, exp, eff)?;
            Ok(exp.clone())
        } else {
            let then_ty = self.infer(then_b, eff)?;
            let else_ty = self.infer(else_b, eff)?;
            self.unify(&then_ty, &else_ty, span)?;
            Ok(then_ty)
        }
    }

    /// Flow-sensitive occurrence-typed `match` over a `Ty::Union` scrutinee in
    /// Hybrid B mode, verifying both arm narrowing and union exhaustiveness.
    pub(super) fn infer_union_match_hybrid(
        &mut self,
        scrut_members: Vec<Ty>,
        arms: &[MatchArm<Spanned<SST>, UniqueSymbol>],
        expected: Option<&Ty>,
        eff: &EffectRow,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut remaining = scrut_members;
        let result_ty = match expected {
            Some(exp) => exp.clone(),
            None => self.fresh_ty_var(crate::common::ty::VarKind::Any),
        };

        for arm in arms {
            if remaining.is_empty() {
                return Err(Syntax::error(
                    "Unreachable match arm: all union members have already been covered",
                    &arm.pattern.span,
                ));
            }

            // Case 1: Type-predicate guarded binder `| s if is-string s -> ...`
            if let (Pattern::Symbol(sym), Some(guard)) = (&arm.pattern.item, &arm.guard) {
                if let Some((guard_sym, pred)) = extract_type_guard(guard) {
                    if guard_sym == *sym {
                        let (matched, rest) = self.partition_union_by_pred(&remaining, pred);
                        if matched.is_empty() {
                            return Err(Syntax::error(
                                "Unreachable match arm: no remaining union member matches this type guard",
                                &guard.span,
                            ));
                        }
                        let narrowed = Ty::union(matched);
                        let prev = self.env.insert(*sym, Scheme::mono(narrowed));
                        let g_res = self
                            .infer(guard, eff)
                            .and_then(|g_ty| self.unify(&g_ty, &Ty::Bool, &guard.span));
                        let body_res = g_res.and_then(|()| match expected {
                            Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                            None => self.infer(&arm.body, eff),
                        });
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        remaining = rest;
                        continue;
                    }
                }
            }

            // Case 2: Unconditional catch-all (`_` or bare symbol `x` without guard)
            if arm.guard.is_none() {
                match &arm.pattern.item {
                    Pattern::Wildcard => {
                        let body_ty = match expected {
                            Some(exp) => {
                                self.check_expr(&arm.body, exp, eff)?;
                                exp.clone()
                            }
                            None => self.infer(&arm.body, eff)?,
                        };
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        remaining.clear();
                        continue;
                    }
                    Pattern::Symbol(sym) => {
                        let cur_ty = Ty::union(remaining.clone());
                        let prev = self.env.insert(*sym, Scheme::mono(cur_ty));
                        let body_res = match expected {
                            Some(exp) => self.check_expr(&arm.body, exp, eff).map(|()| exp.clone()),
                            None => self.infer(&arm.body, eff),
                        };
                        match prev {
                            Some(old) => {
                                self.env.insert(*sym, old);
                            }
                            None => {
                                self.env.remove(sym);
                            }
                        }
                        let body_ty = body_res?;
                        if expected.is_none() {
                            self.unify(&result_ty, &body_ty, &arm.body.span)?;
                        }
                        remaining.clear();
                        continue;
                    }
                    _ => {}
                }
            }

            // Case 3: Concrete literal / structural pattern matching a member of `remaining`.
            let pat_pred = pattern_type_pred(&arm.pattern.item);
            let target_ty = if let Some(pred) = pat_pred {
                let (matched, _) = self.partition_union_by_pred(&remaining, pred);
                if matched.is_empty() {
                    return Err(Syntax::error(
                        "Pattern does not match any remaining member of union type",
                        &arm.pattern.span,
                    ));
                }
                Ty::union(matched)
            } else {
                Ty::union(remaining.clone())
            };

            let mut bound = Vec::new();
            self.bind_pattern(&arm.pattern, &target_ty, &mut bound, true)?;
            let mut saved = Vec::with_capacity(bound.len());
            for (sym, ty) in bound {
                saved.push((sym, self.env.insert(sym, Scheme::mono(ty))));
            }
            let arm_res = (|| -> Result<Ty, Syntax> {
                if let Some(guard) = &arm.guard {
                    let g_ty = self.infer(guard, eff)?;
                    self.unify(&g_ty, &Ty::Bool, &guard.span)?;
                }
                match expected {
                    Some(exp) => {
                        self.check_expr(&arm.body, exp, eff)?;
                        Ok(exp.clone())
                    }
                    None => self.infer(&arm.body, eff),
                }
            })();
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
            let body_ty = arm_res?;
            if expected.is_none() {
                self.unify(&result_ty, &body_ty, &arm.body.span)?;
            }
        }

        if !remaining.is_empty() {
            let missing: Vec<String> = remaining
                .iter()
                .map(|m| self.resolve_ty(m).to_string())
                .collect();
            return Err(Syntax::error(
                &format!(
                    "Non-exhaustive match on union: unhandled type(s): {}",
                    missing.join(", ")
                ),
                span,
            ));
        }

        Ok(result_ty)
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
        Pattern::List { .. } => Some(TypePred::List),
        Pattern::Record(_) => Some(TypePred::Record),
        _ => None,
    }
}
