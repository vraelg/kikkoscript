use crate::{
    common::{
        Span,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, SingletonTy, Ty, TyVarId,
        VarKind,
    },
    compat::*,
    compiler::syntax::Syntax,
};

use super::{RowVarState, TyVarState, TypeDef, Unifier, MAX_TY_WALK_DEPTH, MAX_UNIFY_STEPS};

impl Unifier {
    // -------------------------------------------------------------------------
    // Unification (Values, Constrained Kinds, Rémy Field Rows, Effect Rows)
    // -------------------------------------------------------------------------

    pub(super) fn unify(&mut self, t1: &Ty, t2: &Ty, span: &Span) -> Result<(), Syntax> {
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        if self.limits.unify_depth >= MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum nesting depth during unification",
                span,
            ));
        }
        self.limits.unify_depth += 1;
        let res = self.unify_inner(t1, t2, span);
        self.limits.unify_depth -= 1;
        res
    }

    #[inline(never)]
    fn unify_inner(&mut self, t1: &Ty, t2: &Ty, span: &Span) -> Result<(), Syntax> {
        if let (Some(id1), Some(id2)) = (
            self.follow_ty_var_link_chain(t1),
            self.follow_ty_var_link_chain(t2),
        ) {
            if id1 == id2 {
                return Ok(());
            }
        }
        let a = self.prune_ty(t1);
        let b = self.prune_ty(t2);

        match (a, b) {
            (Ty::Unit, Ty::Unit)
            | (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Rat, Ty::Rat)
            | (Ty::Bool, Ty::Bool)
            | (Ty::String, Ty::String)
            | (Ty::Keyword, Ty::Keyword)
            | (Ty::Bytes, Ty::Bytes)
            | (Ty::FloatArray, Ty::FloatArray)
            | (Ty::Regex, Ty::Regex) => Ok(()),

            (Ty::Var(v1), Ty::Var(v2)) if v1 == v2 => Ok(()),
            (Ty::Var(v), other) => self.bind_ty_var(v, other, span),
            (other, Ty::Var(v)) => self.bind_ty_var(v, other, span),

            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return self.unify_tuple_len_err(xs, ys, span);
                }
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }

            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => self.unify(&x, &y, span),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify(&k1, &k2, span)?;
                self.unify(&v1, &v2, span)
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
                self.unify(&a1, &a2, span)?;
                self.unify(&r1, &r2, span)?;
                self.unify_effect_row(&e1, &e2, span)
            }

            // First-class callable keywords: `:key` acts as a pure lookup function
            // `Map Keyword v -> Option v` when passed to higher-order functions like
            // `map :host cfgs` or piped as `cfg |> :host`.
            (
                Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)),
                Ty::Function { arg, ret, effect },
            )
            | (
                Ty::Function { arg, ret, effect },
                Ty::Keyword | Ty::Singleton(SingletonTy::Keyword(_)),
            ) => self.unify_callable_keyword(arg, ret, effect, span),

            // First-class callable sets: `Set a` acts as a pure membership predicate
            // `a -> Bool` when passed to higher-order functions like `filter #{:dev, :prod}`.
            (Ty::Set(elem_ty), Ty::Function { arg, ret, effect })
            | (Ty::Function { arg, ret, effect }, Ty::Set(elem_ty)) => {
                self.unify(&arg, &elem_ty, span)?;
                self.unify(&ret, &Ty::Bool, span)?;
                self.check_effect_subtype(&EffectRow::Empty, &effect, span)
            }

            // First-class callable regexes: `Regex` acts as a pure `String -> Bool`
            // matching predicate when passed to higher-order functions like `filter /^foo/ xs`.
            (Ty::Regex, Ty::Function { arg, ret, effect })
            | (Ty::Function { arg, ret, effect }, Ty::Regex) => {
                self.unify(&arg, &Ty::String, span)?;
                self.unify(&ret, &Ty::Bool, span)?;
                self.check_effect_subtype(&EffectRow::Empty, &effect, span)
            }

            (Ty::Record(r1), Ty::Record(r2)) => self.unify_field_row(&r1, &r2, false, span),
            (Ty::Variant(r1), Ty::Variant(r2)) => self.unify_field_row(&r1, &r2, true, span),

            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.unify(x, y, span)?;
                }
                Ok(())
            }

            (Ty::Named(n, args), other) => self.unify_named_with_other(n, args, other, span),
            (other, Ty::Named(n, args)) => self.unify_other_with_named(other, n, args, span),

            (
                Ty::EffectHandle {
                    tag: tag1,
                    arg: a1,
                    ret: r1,
                },
                Ty::EffectHandle {
                    tag: tag2,
                    arg: a2,
                    ret: r2,
                },
            ) => self.unify_effect_handles(tag1, a1, r1, tag2, a2, r2, span),

            // First-class effect handle passed where a function is expected
            // (e.g. `map Ask [1, 2, 3]`): unifies arg/ret and adds `tag` to effect row.
            (
                Ty::EffectHandle {
                    tag,
                    arg: ea,
                    ret: er,
                },
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: fe,
                },
            )
            | (
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: fe,
                },
                Ty::EffectHandle {
                    tag,
                    arg: ea,
                    ret: er,
                },
            ) => {
                self.unify(&ea, &fa, span)?;
                self.unify(&er, &fr, span)?;
                self.add_effect_tag(&fe, tag, span)
            }

            // First-class bare label constructor passed where a function is
            // expected (e.g. `map Some [1, 2, 3]`): a single unit-payload
            // open label `[Tag () | r]` acts as `a -> [Tag a | r']`.
            (
                Ty::Variant(row),
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: _,
                },
            )
            | (
                Ty::Function {
                    arg: fa,
                    ret: fr,
                    effect: _,
                },
                Ty::Variant(row),
            ) if self.is_bare_label_ctor(&row) => self.unify_bare_label_ctor_fn(row, fa, fr, span),

            (Ty::Skolem(id1, _), Ty::Skolem(id2, _)) if id1 == id2 => Ok(()),

            (Ty::Never, Ty::Never) => Ok(()),
            (Ty::Singleton(s1), Ty::Singleton(s2)) if s1 == s2 => Ok(()),
            (Ty::Neg(a), Ty::Neg(b)) => self.unify(&a, &b, span),
            (Ty::Intersection(i1), Ty::Intersection(i2)) => {
                self.unify_intersections(i1, i2, span)
            }
            (Ty::Union(u1), Ty::Union(u2)) => self.unify_unions(u1, u2, span),
            (left, right) => self.unify_mismatch_err(left, right, span),
        }
    }

    #[inline(never)]
    fn unify_tuple_len_err(&self, xs: Vec<Ty>, ys: Vec<Ty>, span: &Span) -> Result<(), Syntax> {
        Err(Syntax::error(
            &format!(
                "Type mismatch: expected {}-element tuple `{}`, found {}-element tuple `{}`",
                xs.len(),
                self.resolve_ty(&Ty::Tuple(xs)),
                ys.len(),
                self.resolve_ty(&Ty::Tuple(ys))
            ),
            span,
        ))
    }

    #[inline(never)]
    fn unify_callable_keyword(
        &mut self,
        arg: Box<Ty>,
        ret: Box<Ty>,
        effect: EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let val_ty = self.fresh_ty_var(VarKind::Any);
        self.unify(
            &arg,
            &Ty::Map(Box::new(Ty::Keyword), Box::new(val_ty.clone())),
            span,
        )?;
        let opt_ty = self.option_ty(val_ty);
        self.unify(&ret, &opt_ty, span)?;
        self.check_effect_subtype(&EffectRow::Empty, &effect, span)
    }

    #[inline(never)]
    fn unify_named_with_other(
        &mut self,
        n: String,
        args: Vec<Ty>,
        other: Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Some(unsealed) = self.unseal_opaque_alias_ty(&n, &args) {
            return self.unify(&unsealed, &other, span);
        }
        if let Ty::Named(n2, a2) = &other {
            if let Some(unsealed2) = self.unseal_opaque_alias_ty(n2, a2) {
                return self.unify(&Ty::Named(n, args), &unsealed2, span);
            }
        }
        if let Ty::Variant(ref row) = other {
            return self.unify_named_with_variant(&n, &args, row, span);
        }
        Err(Syntax::error(
            &format!(
                "Type mismatch: cannot unify `{}` with `{}`",
                self.resolve_ty(&Ty::Named(n, args)),
                self.resolve_ty(&other)
            ),
            span,
        ))
    }

    #[inline(never)]
    fn unify_other_with_named(
        &mut self,
        other: Ty,
        n: String,
        args: Vec<Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Some(unsealed) = self.unseal_opaque_alias_ty(&n, &args) {
            return self.unify(&other, &unsealed, span);
        }
        if let Ty::Variant(ref row) = other {
            return self.unify_named_with_variant(&n, &args, row, span);
        }
        Err(Syntax::error(
            &format!(
                "Type mismatch: cannot unify `{}` with `{}`",
                self.resolve_ty(&other),
                self.resolve_ty(&Ty::Named(n, args))
            ),
            span,
        ))
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn unify_effect_handles(
        &mut self,
        tag1: EffectTag,
        a1: Box<Ty>,
        r1: Box<Ty>,
        tag2: EffectTag,
        a2: Box<Ty>,
        r2: Box<Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if tag1 != tag2 {
            return Err(Syntax::error(
                &format!(
                    "Type mismatch: cannot unify effect `{}` with distinct effect `{}`",
                    tag1.name, tag2.name
                ),
                span,
            ));
        }
        self.unify(&a1, &a2, span)?;
        self.unify(&r1, &r2, span)
    }

    #[inline(never)]
    fn unify_bare_label_ctor_fn(
        &mut self,
        row: FieldRow,
        fa: Box<Ty>,
        fr: Box<Ty>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (fields, tail) = self.flatten_field_row(&row);
        // Close the bare label's variant tail so a value that may also
        // carry another label (`Other 42`) can never be called as a constructor.
        if let Some(rv) = tail {
            self.unify_field_row(&FieldRow::Var(rv), &FieldRow::Empty, false, span)?;
        }
        let tag = fields.into_keys().next().unwrap();
        let open_tail = self.fresh_field_row();
        let constructed = Ty::Variant(FieldRow::Extend {
            label: tag,
            ty: fa,
            tail: Box::new(open_tail),
        });
        self.unify(&constructed, &fr, span)
    }

    #[inline(never)]
    fn unify_intersections(&mut self, i1: Vec<Ty>, i2: Vec<Ty>, span: &Span) -> Result<(), Syntax> {
        self.check_subtype(
            &Ty::Intersection(i1.clone()),
            &Ty::Intersection(i2.clone()),
            span,
        )?;
        self.check_subtype(&Ty::Intersection(i2), &Ty::Intersection(i1), span)
    }

    #[inline(never)]
    fn unify_unions(&mut self, u1: Vec<Ty>, u2: Vec<Ty>, span: &Span) -> Result<(), Syntax> {
        for m in &u1 {
            self.check_subtype(m, &Ty::Union(u2.clone()), span)?;
        }
        for m in &u2 {
            self.check_subtype(m, &Ty::Union(u1.clone()), span)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn unify_mismatch_err(&self, left: Ty, right: Ty, span: &Span) -> Result<(), Syntax> {
        Err(Syntax::error(
            &format!(
                "Type mismatch: cannot unify `{}` with `{}`",
                self.resolve_ty(&left),
                self.resolve_ty(&right)
            ),
            span,
        ))
    }

    pub(super) fn is_bare_label_ctor(&self, row: &FieldRow) -> bool {
        let (fields, tail) = self.flatten_field_row(row);
        tail.is_some()
            && fields.len() == 1
            && matches!(self.prune_ty(fields.values().next().unwrap()), Ty::Unit)
    }

    /// Bridges a structural host `Ty::Variant` row (emitted by `#[derive(Inject)]`
    /// on Rust enums) against a declared, unsealed KikkoScript `type` ADT.
    ///
    /// Enforces exact constructor-set equality (sound in both argument and return
    /// positions) and recursively bridges unsealed contract-free record payloads.
    pub(super) fn unify_named_with_variant(
        &mut self,
        adt_name: &str,
        args: &[Ty],
        variant_row: &FieldRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (row_fields, row_tail) = self.flatten_field_row(variant_row);
        let adt_constructors = {
            let Some(def) = self.lookup_canonical_type_def(adt_name) else {
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: cannot unify `{}` with `{}`",
                        self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec())),
                        self.resolve_ty(&Ty::Variant(variant_row.clone()))
                    ),
                    span,
                ));
            };
            let TypeDef::Adt(adt_def) = def else {
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: cannot unify `{}` with `{}`",
                        self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec())),
                        self.resolve_ty(&Ty::Variant(variant_row.clone()))
                    ),
                    span,
                ));
            };
            if (adt_def.is_opaque && adt_def.sealed) || adt_def.param_count != args.len() {
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: cannot unify `{}` with `{}`",
                        self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec())),
                        self.resolve_ty(&Ty::Variant(variant_row.clone()))
                    ),
                    span,
                ));
            }
            for ctor_name in adt_def.constructors.keys() {
                if !row_fields.contains_key(ctor_name) {
                    let missing = ctor_name.clone();
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: declared ADT `{}` defines constructor `{}`, which is absent in host variant `{}`",
                            self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec())),
                            missing,
                            self.resolve_ty(&Ty::Variant(variant_row.clone()))
                        ),
                        span,
                    ));
                }
            }
            for host_tag in row_fields.keys() {
                if !adt_def.constructors.contains_key(host_tag) {
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: host variant defines constructor `{}`, which is not declared on ADT `{}`",
                            host_tag,
                            self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec()))
                        ),
                        span,
                    ));
                }
            }
            let clone_cost = Self::type_def_clone_cost_capped(
                def,
                self.limits.resolve_type_budget.saturating_add(1),
            );
            if clone_cost > self.limits.resolve_type_budget {
                (clone_cost, BTreeMap::new())
            } else {
                (clone_cost, adt_def.constructors.clone())
            }
        };
        Self::debit_resolve_type_budget(
            &mut self.limits.resolve_type_budget,
            adt_constructors.0,
            span,
        )?;

        for (ctor_name, payload_opt) in &adt_constructors.1 {
            let adt_payload = match payload_opt {
                None => Ty::Unit,
                Some(pte) => self.resolve_portable_type_expr(pte, args, None, span)?,
            };
            let host_payload = &row_fields[ctor_name];
            self.unify_host_boundary_ty(&adt_payload, host_payload, false, span)?;
        }

        if let Some(rv) = row_tail {
            self.unify_field_row(&FieldRow::Var(rv), &FieldRow::Empty, false, span)?;
        }
        Ok(())
    }

    /// Recursively unifies a script type against a Rust host `Inject::ty()` type
    /// across `Host::on_effect` and derived enum variant payloads, bridging
    /// declared unsealed, contract-free `record`s (`Ty::Named`) against structural
    /// `Ty::Record` rows and declared `type` ADTs against `Ty::Variant` rows.
    pub(super) fn unify_host_boundary_ty(
        &mut self,
        script_ty: &Ty,
        host_ty: &Ty,
        allow_open_record: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        let a = self.prune_ty(script_ty);
        let b = self.prune_ty(host_ty);
        match (a, b) {
            (Ty::Named(rname, rargs), Ty::Record(host_row)) => {
                let rec_fields_pte = match self.lookup_canonical_type_def(&rname) {
                    Some(TypeDef::Record(rdef))
                        if !(rdef.is_opaque && rdef.sealed)
                            && rdef.contract.is_none()
                            && rdef.param_count == rargs.len() =>
                    {
                        Some(rdef.fields.clone())
                    }
                    _ => None,
                };
                if let Some(rdef_fields) = rec_fields_pte {
                    {
                        let mut rec_fields = BTreeMap::new();
                        for (fname, fte) in &rdef_fields {
                            let ft = self.resolve_portable_type_expr(fte, &rargs, None, span)?;
                            rec_fields.insert(fname.clone(), ft);
                        }
                        let (host_fields, host_tail) = self.flatten_field_row(&host_row);
                        for (hk, hv) in &host_fields {
                            let Some(sv) = rec_fields.get(hk) else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Type mismatch: record `{}` is missing field `{}` required by host type",
                                        self.resolve_ty(&Ty::Named(rname, rargs)),
                                        hk
                                    ),
                                    span,
                                ));
                            };
                            self.unify_host_boundary_ty(sv, hv, allow_open_record, span)?;
                        }
                        if !allow_open_record && host_tail.is_none() {
                            for sk in rec_fields.keys() {
                                if !host_fields.contains_key(sk) {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Type mismatch: host record is missing field `{}` declared on record `{}`",
                                            sk,
                                            self.resolve_ty(&Ty::Named(rname, rargs))
                                        ),
                                        span,
                                    ));
                                }
                            }
                        }
                        if let Some(rv) = host_tail {
                            let extra: BTreeMap<String, Ty> = rec_fields
                                .into_iter()
                                .filter(|(k, _)| !host_fields.contains_key(k))
                                .collect();
                            self.unify_field_row(
                                &FieldRow::Var(rv),
                                &FieldRow::from_fields(extra, None),
                                false,
                                span,
                            )?;
                        }
                        return Ok(());
                    }
                }
                self.unify(&Ty::Named(rname, rargs), &Ty::Record(host_row), span)
            }
            (Ty::Record(script_row), Ty::Named(rname, rargs))
                if !rname.contains(crate::common::NOMINAL_PROVENANCE_SEP) =>
            {
                let rec_fields_pte = match self.lookup_canonical_type_def(&rname) {
                    Some(TypeDef::Record(rdef))
                        if !rdef.is_opaque
                            && !rdef.sealed
                            && rdef.contract.is_none()
                            && rdef.param_count == rargs.len() =>
                    {
                        Some(rdef.fields.clone())
                    }
                    _ => None,
                };
                if let Some(rdef_fields) = rec_fields_pte {
                    {
                        let mut host_fields = BTreeMap::new();
                        for (fname, fte) in &rdef_fields {
                            let ft = self.resolve_portable_type_expr(fte, &rargs, None, span)?;
                            host_fields.insert(fname.clone(), ft);
                        }
                        let (script_fields, script_tail) = self.flatten_field_row(&script_row);
                        for (hk, hv) in &host_fields {
                            let Some(sv) = script_fields.get(hk) else {
                                return Err(Syntax::error(
                                    &format!(
                                        "Type mismatch: record is missing field `{}` required by `{}`",
                                        hk,
                                        self.resolve_ty(&Ty::Named(rname, rargs))
                                    ),
                                    span,
                                ));
                            };
                            self.unify_host_boundary_ty(sv, hv, allow_open_record, span)?;
                        }
                        if !allow_open_record {
                            for sk in script_fields.keys() {
                                if !host_fields.contains_key(sk) {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Type mismatch: unexpected field `{}` not declared on `{}`",
                                            sk,
                                            self.resolve_ty(&Ty::Named(rname, rargs))
                                        ),
                                        span,
                                    ));
                                }
                            }
                            if let Some(rv) = script_tail {
                                self.unify_field_row(&FieldRow::Var(rv), &FieldRow::Empty, false, span)?;
                            }
                        }
                        return Ok(());
                    }
                }
                self.unify(&Ty::Record(script_row), &Ty::Named(rname, rargs), span)
            }
            (Ty::Named(n, args), Ty::Variant(row)) => {
                self.unify_named_with_variant(&n, &args, &row, span)
            }
            (Ty::Variant(row), Ty::Named(n, args)) => {
                self.unify_named_with_variant(&n, &args, &row, span)
            }
            (Ty::Named(n1, a1), Ty::Named(n2, a2))
                if self.named_types_match(&n1, &n2) && a1.len() == a2.len() =>
            {
                for (x, y) in a1.iter().zip(a2.iter()) {
                    self.unify_host_boundary_ty(x, y, allow_open_record, span)?;
                }
                Ok(())
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys.iter()) {
                    self.unify_host_boundary_ty(x, y, allow_open_record, span)?;
                }
                Ok(())
            }
            (Ty::List(x), Ty::List(y)) | (Ty::Set(x), Ty::Set(y)) => {
                self.unify_host_boundary_ty(&x, &y, allow_open_record, span)
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.unify_host_boundary_ty(&k1, &k2, allow_open_record, span)?;
                self.unify_host_boundary_ty(&v1, &v2, allow_open_record, span)
            }
            (sa, hb) => {
                if self.ty_needs_bidirectional(&sa) || self.ty_needs_bidirectional(&hb) {
                    if allow_open_record {
                        self.check_subtype(&sa, &hb, span)
                    } else {
                        self.check_subtype(&hb, &sa, span)
                    }
                } else {
                    self.unify(&sa, &hb, span)
                }
            }
        }
    }

    pub(super) fn attach_record_constraint(
        &mut self,
        ty: &Ty,
        rc: RecordConstraint,
        span: &Span,
    ) -> Result<(), Syntax> {
        let req = self.fresh_record_var_checked(rc, span)?;
        self.unify(ty, &req, span)
    }

    pub(super) fn check_record_constraint_against(
        &mut self,
        target: &Ty,
        rc: &RecordConstraint,
        span: &Span,
    ) -> Result<(), Syntax> {
        let pruned = self.prune_ty(target);
        match pruned {
            Ty::Var(other) => self.attach_record_constraint(&Ty::Var(other), rc.clone(), span),
            Ty::Named(ref n, ref args) => {
                enum RecordCheckTarget {
                    Record {
                        is_sealed: bool,
                        param_count: usize,
                        name: String,
                        fields: Vec<(String, super::PortableTypeExpr)>,
                    },
                    Alias,
                    Contract {
                        is_sealed: bool,
                        param_count: usize,
                        base: Option<super::PortableTypeExpr>,
                    },
                    Other,
                }
                let target = match self.lookup_canonical_type_def(n) {
                    Some(TypeDef::Record(rdef)) => {
                        let is_sealed = rdef.is_opaque && rdef.sealed;
                        let fields = if is_sealed || rdef.param_count != args.len() {
                            Vec::new()
                        } else {
                            rdef.fields.clone()
                        };
                        RecordCheckTarget::Record {
                            is_sealed,
                            param_count: rdef.param_count,
                            name: rdef.name.clone(),
                            fields,
                        }
                    }
                    Some(TypeDef::Alias { .. }) => RecordCheckTarget::Alias,
                    Some(TypeDef::Contract {
                        base,
                        is_opaque,
                        sealed,
                        param_count,
                        ..
                    }) => {
                        let is_sealed = *is_opaque && *sealed;
                        RecordCheckTarget::Contract {
                            is_sealed,
                            param_count: *param_count,
                            base: (!is_sealed && *param_count == args.len()).then(|| base.clone()),
                        }
                    }
                    _ => RecordCheckTarget::Other,
                };
                match target {
                    RecordCheckTarget::Record {
                        is_sealed,
                        param_count,
                        name: rec_name,
                        fields: rdef_fields,
                    } => {
                        if is_sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot access fields of sealed opaque record `{}` outside its defining module",
                                    self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                                ),
                                span,
                            ));
                        }
                        if param_count != args.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` expects {} type argument(s), found {}",
                                    rec_name,
                                    param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut rec_fields = BTreeMap::new();
                        for (fname, fte) in &rdef_fields {
                            let fty = self.resolve_portable_type_expr(fte, args, None, span)?;
                            rec_fields.insert(fname.clone(), fty);
                        }
                        let mut missing: Vec<&str> = Vec::new();
                        for req_key in rc.fields.keys() {
                            if !rec_fields.contains_key(req_key) {
                                missing.push(req_key.as_str());
                            }
                        }
                        if !missing.is_empty() {
                            let resolved_fields: BTreeMap<String, Ty> = rec_fields
                                .iter()
                                .map(|(k, v)| (k.clone(), self.resolve_ty(v)))
                                .collect();
                            let shape = Ty::Record(FieldRow::from_fields(resolved_fields, None));
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` ({}) is missing required field(s): {}",
                                    self.resolve_ty(&Ty::Named(n.clone(), args.clone())),
                                    shape,
                                    missing.join(", ")
                                ),
                                span,
                            ));
                        }
                        for (k, req_ty) in &rc.fields {
                            self.unify(&rec_fields[k], req_ty, span)?;
                        }
                        if let Some(ref hom_ty) = rc.homogeneous {
                            for fty in rec_fields.values() {
                                self.unify(fty, hom_ty, span)?;
                            }
                        }
                        Ok(())
                    }
                    RecordCheckTarget::Alias => {
                        if let Some(unsealed) = self.unseal_opaque_alias_ty(n, args) {
                            return self.check_record_constraint_against(&unsealed, rc, span);
                        }
                        Err(Syntax::error(
                            &format!(
                                "Cannot access fields of opaque type `{}` outside its defining module",
                                self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                            ),
                            span,
                        ))
                    }
                    RecordCheckTarget::Contract {
                        is_sealed,
                        param_count,
                        base,
                    } => {
                        if !is_sealed && param_count == args.len() {
                            if let Some(base) = base {
                                let resolved_base =
                                    self.resolve_portable_type_expr(&base, args, None, span)?;
                                return self.check_record_constraint_against(&resolved_base, rc, span);
                            }
                        }
                        Err(Syntax::error(
                            &format!(
                                "Cannot access fields of sealed opaque contract type `{}` outside its defining module",
                                self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                            ),
                            span,
                        ))
                    }
                    RecordCheckTarget::Other => {
                        if rc.fields.is_empty() {
                            Err(Syntax::error(
                                &format!(
                                    "Type `{}` is not a record",
                                    self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                                ),
                                span,
                            ))
                        } else {
                            let keys: Vec<&str> = rc.fields.keys().map(String::as_str).collect();
                            Err(Syntax::error(
                                &format!(
                                    "Type `{}` is not a record (expected field(s): {})",
                                    self.resolve_ty(&Ty::Named(n.clone(), args.clone())),
                                    keys.join(", ")
                                ),
                                span,
                            ))
                        }
                    }
                }
            }
            Ty::Record(ref row) => {
                if !rc.fields.is_empty() {
                    let req_row =
                        FieldRow::from_fields(rc.fields.clone(), Some(self.fresh_field_row_var()));
                    self.unify_field_row(row, &req_row, false, span)?;
                }
                if let Some(ref hom_ty) = rc.homogeneous {
                    let (fields, tail) = self.flatten_field_row(row);
                    for fty in fields.values() {
                        self.unify(fty, hom_ty, span)?;
                    }
                    if let Some(rv) = tail {
                        self.attach_homogeneous(rv, hom_ty.clone(), span)?;
                    }
                }
                Ok(())
            }
            Ty::Union(ref members) if !members.is_empty() => {
                for m in members {
                    self.check_record_constraint_against(m, rc, span)?;
                }
                Ok(())
            }
            Ty::Skolem(_, ref name) => Err(Syntax::error(
                &format!(
                    "Rigid type variable `{}` does not satisfy record field constraint",
                    name
                ),
                span,
            )),
            other => {
                if rc.fields.is_empty() {
                    Err(Syntax::error(
                        &format!("Type `{}` is not a record", self.resolve_ty(&other)),
                        span,
                    ))
                } else {
                    let keys: Vec<&str> = rc.fields.keys().map(String::as_str).collect();
                    Err(Syntax::error(
                        &format!(
                            "Type `{}` is not a record (expected field(s): {})",
                            self.resolve_ty(&other),
                            keys.join(", ")
                        ),
                        span,
                    ))
                }
            }
        }
    }

    fn check_record_skolems_and_lower(
        &mut self,
        id: TyVarId,
        max_level: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited = HashSet::new();
        self.check_record_skolems_and_lower_inner(id, max_level, &mut visited, span)
    }

    pub(super) fn check_skolem_effect_tags(
        &self,
        tags: &BTreeSet<EffectTag>,
        target_level: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.effects.skolem_effect_levels.is_empty() {
            return Ok(());
        }
        for tag in tags {
            if let Some(&sk_level) = self.effects.skolem_effect_levels.get(&tag.id) {
                if target_level < sk_level {
                    return Err(Syntax::error(
                        &format!(
                            "Rigid polymorphic effect variable `{}` cannot escape its lexical scope",
                            tag.name
                        ),
                        span,
                    ));
                }
            }
        }
        Ok(())
    }

    fn check_skolems_in_tys(
        &mut self,
        tys: &[Ty],
        max_level: usize,
        skip_var: TyVarId,
        span: &Span,
    ) -> Result<(), Syntax> {
        if (self.effects.skolem_levels.is_empty()
            && self.effects.skolem_row_levels.is_empty()
            && self.effects.skolem_effect_levels.is_empty())
            || tys.is_empty()
        {
            return Ok(());
        }
        let mut visited = HashSet::new();
        visited.insert(skip_var);
        let mut steps = self.limits.unify_steps;
        let res = {
            let mut stack: Vec<&Ty> = tys.iter().collect();
            Self::check_skolems_worklist(
                &self.arena,
                &self.effects.skolem_levels,
                &self.effects.skolem_effect_levels,
                &mut stack,
                max_level,
                &mut visited,
                &mut steps,
                span,
            )
        };
        self.limits.unify_steps = steps;
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn check_skolems_worklist<'a>(
        arena: &'a super::InferArena,
        skolem_levels: &HashMap<u64, usize>,
        skolem_effect_levels: &HashMap<u64, usize>,
        stack: &mut Vec<&'a Ty>,
        max_level: usize,
        visited: &mut HashSet<TyVarId>,
        steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        while let Some(cur) = stack.pop() {
            *steps = steps.saturating_add(1);
            if *steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                    span,
                ));
            }
            match cur {
                Ty::Skolem(sk_id, sk_name) => {
                    if let Some(&sk_level) = skolem_levels.get(sk_id) {
                        if max_level < sk_level {
                            return Err(Syntax::error(
                                &format!(
                                    "Rigid polymorphic type variable `{}` cannot escape its lexical handler scope",
                                    sk_name
                                ),
                                span,
                            ));
                        }
                    }
                }
                Ty::Var(vid) => {
                    if !visited.insert(*vid) {
                        continue;
                    }
                    match arena.ty_vars.get(vid.0) {
                        Some(TyVarState::Link(target)) => {
                            stack.push(target);
                        }
                        Some(TyVarState::Unbound {
                            record: Some(rc), ..
                        }) => {
                            stack.extend(rc.fields.values());
                            if let Some(ref h) = rc.homogeneous {
                                stack.push(h);
                            }
                        }
                        _ => {}
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(e),
                Ty::Map(k, v) => {
                    stack.push(k);
                    stack.push(v);
                }
                Ty::Tuple(xs)
                | Ty::Named(_, xs)
                | Ty::Union(xs)
                | Ty::Intersection(xs) => stack.extend(xs.iter()),
                Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Function { arg, ret, effect } => {
                    stack.push(arg);
                    stack.push(ret);
                    if !skolem_effect_levels.is_empty() {
                        let mut cur_eff = effect;
                        loop {
                            match cur_eff {
                                EffectRow::Empty => break,
                                EffectRow::Extend { tag, tail } => {
                                    if let Some(&sk_level) = skolem_effect_levels.get(&tag.id) {
                                        if max_level < sk_level {
                                            return Err(Syntax::error(
                                                &format!(
                                                    "Rigid polymorphic effect variable `{}` cannot escape its lexical scope",
                                                    tag.name
                                                ),
                                                span,
                                            ));
                                        }
                                    }
                                    *steps = steps.saturating_add(1);
                                    if *steps > MAX_UNIFY_STEPS {
                                        return Err(Syntax::error(
                                            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                            span,
                                        ));
                                    }
                                    cur_eff = tail;
                                }
                                EffectRow::Var(rv) => {
                                    if !visited_row.insert(*rv) {
                                        break;
                                    }
                                    *steps = steps.saturating_add(1);
                                    if *steps > MAX_UNIFY_STEPS {
                                        return Err(Syntax::error(
                                            "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                            span,
                                        ));
                                    }
                                    match arena.row_vars.get(rv.0) {
                                        Some(RowVarState::LinkEffect(next)) => {
                                            cur_eff = next;
                                        }
                                        _ => break,
                                    }
                                }
                            }
                        }
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut cur_row = row;
                    loop {
                        match cur_row {
                            FieldRow::Empty => break,
                            FieldRow::Extend { ty: fty, tail, .. } => {
                                stack.push(fty);
                                cur_row = tail;
                            }
                            FieldRow::Var(rv) => {
                                if !visited_row.insert(*rv) {
                                    break;
                                }
                                *steps = steps.saturating_add(1);
                                if *steps > MAX_UNIFY_STEPS {
                                    return Err(Syntax::error(
                                        "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                        span,
                                    ));
                                }
                                match arena.row_vars.get(rv.0) {
                                    Some(RowVarState::LinkField(next)) => {
                                        cur_row = next;
                                    }
                                    Some(RowVarState::SkolemField { name, level }) => {
                                        if max_level < *level {
                                            return Err(Syntax::error(
                                                &format!(
                                                    "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                                    name
                                                ),
                                                span,
                                            ));
                                        }
                                        break;
                                    }
                                    Some(RowVarState::UnboundField {
                                        homogeneous: Some(hom),
                                        ..
                                    }) => {
                                        stack.push(hom);
                                        break;
                                    }
                                    _ => break,
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn check_record_skolems_and_lower_inner(
        &mut self,
        id: TyVarId,
        max_level: usize,
        visited: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.lower_ty_var_level(id, max_level, span)?;
        if (self.effects.skolem_levels.is_empty()
            && self.effects.skolem_row_levels.is_empty()
            && self.effects.skolem_effect_levels.is_empty())
            || self.record_constraint_of(id).is_none()
        {
            return Ok(());
        }
        if !visited.insert(id) {
            return Ok(());
        }
        let mut steps = self.limits.unify_steps;
        let res = {
            let mut stack: Vec<&Ty> = Vec::new();
            if let Some(TyVarState::Unbound {
                record: Some(rc), ..
            }) = self.arena.ty_vars.get(id.0)
            {
                stack.extend(rc.fields.values());
                if let Some(ref h) = rc.homogeneous {
                    stack.push(h);
                }
            }
            Self::check_skolems_worklist(
                &self.arena,
                &self.effects.skolem_levels,
                &self.effects.skolem_effect_levels,
                &mut stack,
                max_level,
                visited,
                &mut steps,
                span,
            )
        };
        self.limits.unify_steps = steps;
        res
    }

    pub(super) fn bind_ty_var(&mut self, var: TyVarId, target: Ty, span: &Span) -> Result<(), Syntax> {
        let (var_level, var_kind, var_has_rec, var_rec_len) = match &self.arena.ty_vars[var.0] {
            TyVarState::Unbound {
                level,
                kind,
                record,
            } => (
                *level,
                *kind,
                record.is_some(),
                record.as_ref().map_or(0, |rc| {
                    rc.fields
                        .len()
                        .saturating_add(usize::from(rc.homogeneous.is_some()))
                }),
            ),
            TyVarState::Link(_) => unreachable!("prune_ty returned a linked var"),
        };

        if let Ty::Var(other) = target {
            if other == var {
                return Ok(());
            }
            let (other_level, other_kind, other_has_rec, other_rec_len) =
                match &self.arena.ty_vars[other.0] {
                    TyVarState::Unbound {
                        level,
                        kind,
                        record,
                    } => (
                        *level,
                        *kind,
                        record.is_some(),
                        record.as_ref().map_or(0, |rc| {
                            rc.fields
                                .len()
                                .saturating_add(usize::from(rc.homogeneous.is_some()))
                        }),
                    ),
                    TyVarState::Link(_) => unreachable!(),
                };
            let Some(joined_kind) = var_kind.try_join(other_kind) else {
                return Err(Syntax::error(
                    "Type mismatch: cannot combine numeric constraint (`Int`, `Float`, or `Rat`) with sequence concatenation (`[a]` or `Bytes`)",
                    span,
                ));
            };
            let has_rec = var_has_rec || other_has_rec;
            if has_rec
                && matches!(
                    joined_kind,
                    VarKind::Seq | VarKind::Numeric | VarKind::Fractional
                )
            {
                return Err(Syntax::error(
                    "Type mismatch: cannot combine record field constraint with numeric or sequence constraint",
                    span,
                ));
            }
            // Small-to-large union-by-size: keep the variable with the strictly
            // larger `RecordConstraint` as representative so merging N
            // single-field projections runs in O(N log N) instead of O(N^2),
            // while preserving default `var -> other` link direction when both
            // sides have equal/empty constraints.
            let (keep_id, keep_level, keep_rec_len, link_id, link_level, link_rec_len) =
                if var_rec_len > other_rec_len {
                    (
                        var,
                        var_level,
                        var_rec_len,
                        other,
                        other_level,
                        other_rec_len,
                    )
                } else {
                    (
                        other,
                        other_level,
                        other_rec_len,
                        var,
                        var_level,
                        var_rec_len,
                    )
                };
            let min_level = var_level.min(other_level);
            let keep_level_lowered = min_level < keep_level;
            let link_level_lowered = min_level < link_level;
            let merge_step_cost = if self.arena.trail_depth > 0 {
                keep_rec_len.saturating_add(link_rec_len)
            } else {
                link_rec_len
            };
            if merge_step_cost > 0 {
                self.limits.unify_steps = self.limits.unify_steps.saturating_add(merge_step_cost);
                if self.limits.unify_steps > MAX_UNIFY_STEPS {
                    return Err(Syntax::error(
                        "Type inference exceeded unification complexity limit (record constraint too large)",
                        span,
                    ));
                }
            }

            let mut pending_unifies: Vec<(Ty, Ty)> = Vec::new();
            let mut clamp_new_tys: Vec<Ty> = Vec::new();

            let merge_rcs = |keep_rc: &mut RecordConstraint,
                             link_rc: RecordConstraint,
                             pending_unifies: &mut Vec<(Ty, Ty)>,
                             clamp_new_tys: &mut Vec<Ty>,
                             need_clamp_link: bool,
                             unify_steps: &mut usize|
             -> Result<(), Syntax> {
                let keep_had_hom = keep_rc.homogeneous.is_some();
                let mut inserted_for_hom: Vec<Ty> = Vec::new();
                for (k, t2) in link_rc.fields {
                    if need_clamp_link {
                        clamp_new_tys.push(t2.clone());
                    }
                    if let Some(t1) = keep_rc.fields.get(&k) {
                        pending_unifies.push((t1.clone(), t2));
                    } else {
                        if keep_had_hom {
                            inserted_for_hom.push(t2.clone());
                        }
                        keep_rc.fields.insert(k, t2);
                    }
                }
                if let Some(h2) = link_rc.homogeneous {
                    if need_clamp_link {
                        clamp_new_tys.push(h2.clone());
                    }
                    match &keep_rc.homogeneous {
                        Some(h1) => {
                            pending_unifies.push((h1.clone(), h2));
                            for fty in inserted_for_hom {
                                pending_unifies.push((fty, h1.clone()));
                            }
                        }
                        None => {
                            *unify_steps = unify_steps.saturating_add(keep_rc.fields.len());
                            if *unify_steps > MAX_UNIFY_STEPS {
                                return Err(Syntax::error(
                                    "Type inference exceeded unification complexity limit (record constraint too large)",
                                    span,
                                ));
                            }
                            for fty in keep_rc.fields.values() {
                                pending_unifies.push((fty.clone(), h2.clone()));
                            }
                            keep_rc.homogeneous = Some(h2);
                        }
                    }
                } else if let Some(ref h1) = keep_rc.homogeneous {
                    for fty in inserted_for_hom {
                        pending_unifies.push((fty, h1.clone()));
                    }
                }
                Ok(())
            };

            if self.arena.trail_depth == 0 {
                self.note_effect_mutated_ty_var(link_id);
                let link_record = match core::mem::replace(
                    &mut self.arena.ty_vars[link_id.0],
                    TyVarState::Link(Ty::Var(keep_id)),
                ) {
                    TyVarState::Unbound { record, .. } => record,
                    TyVarState::Link(_) => unreachable!(),
                };
                self.propagate_escape_sink_ty_var(link_id, span)?;
                let link_had_record = link_record.is_some();
                if link_had_record {
                    self.note_effect_mutated_ty_var(keep_id);
                }
                let merge_res = match &mut self.arena.ty_vars[keep_id.0] {
                    TyVarState::Unbound {
                        level,
                        kind,
                        record,
                    } => {
                        *level = min_level;
                        *kind = joined_kind;
                        match (record.as_deref_mut(), link_record) {
                            (_, None) => Ok(()),
                            (None, Some(rc2)) => {
                                if link_level_lowered {
                                    clamp_new_tys.extend(rc2.fields.values().cloned());
                                    if let Some(ref h) = rc2.homogeneous {
                                        clamp_new_tys.push(h.clone());
                                    }
                                }
                                *record = Some(rc2);
                                Ok(())
                            }
                            (Some(rc1), Some(rc2)) => merge_rcs(
                                rc1,
                                *rc2,
                                &mut pending_unifies,
                                &mut clamp_new_tys,
                                link_level_lowered && !keep_level_lowered,
                                &mut self.limits.unify_steps,
                            ),
                        }
                    }
                    TyVarState::Link(_) => unreachable!(),
                };
                merge_res?;
                if link_had_record {
                    self.propagate_escape_sink_ty_var(keep_id, span)?;
                }
            } else {
                let keep_record = match self.arena.ty_vars[keep_id.0].clone() {
                    TyVarState::Unbound { record, .. } => record,
                    TyVarState::Link(_) => unreachable!(),
                };
                let link_record = match self.arena.ty_vars[link_id.0].clone() {
                    TyVarState::Unbound { record, .. } => record,
                    TyVarState::Link(_) => unreachable!(),
                };
                let merged_record = match (keep_record, link_record) {
                    (None, None) => None,
                    (Some(rc), None) => Some(rc),
                    (None, Some(rc2)) => {
                        if link_level_lowered {
                            clamp_new_tys.extend(rc2.fields.values().cloned());
                            if let Some(ref h) = rc2.homogeneous {
                                clamp_new_tys.push(h.clone());
                            }
                        }
                        Some(rc2)
                    }
                    (Some(mut rc1), Some(rc2)) => {
                        merge_rcs(
                            &mut rc1,
                            *rc2,
                            &mut pending_unifies,
                            &mut clamp_new_tys,
                            link_level_lowered && !keep_level_lowered,
                            &mut self.limits.unify_steps,
                        )?;
                        Some(rc1)
                    }
                };
                self.set_ty_var_checked(
                    keep_id,
                    TyVarState::Unbound {
                        level: min_level,
                        kind: joined_kind,
                        record: merged_record,
                    },
                    span,
                )?;
                self.set_ty_var_checked(link_id, TyVarState::Link(Ty::Var(keep_id)), span)?;
            }

            if has_rec {
                if keep_level_lowered {
                    self.clamp_record_constraint_at(keep_id, min_level, span)?;
                    self.check_record_skolems_and_lower(keep_id, min_level, span)?;
                } else if link_level_lowered && !clamp_new_tys.is_empty() {
                    let mut visited_ty = HashSet::new();
                    visited_ty.insert(keep_id);
                    let mut visited_row = HashSet::new();
                    let mut budget = super::MAX_RESOLVE_NODES;
                    for fty in &clamp_new_tys {
                        self.clamp_levels_inner(
                            fty,
                            min_level,
                            &mut visited_ty,
                            &mut visited_row,
                            &mut budget,
                            span,
                        )?;
                    }
                    self.check_skolems_in_tys(&clamp_new_tys, min_level, keep_id, span)?;
                }
            }
            for (t1, t2) in pending_unifies {
                self.unify(&t1, &t2, span)?;
            }
            return Ok(());
        }

        // Inside the defining module of an `opaque type` alias/contract, allow
        // constrained numeric/sequence operations (`p + 1`, `xs ++ ys`) by
        // unsealing while keeping unconstrained `VarKind::Any` and
        // `VarKind::DeepMergeClosed` opaque.
        if matches!(
            var_kind,
            VarKind::Seq | VarKind::Numeric | VarKind::Fractional
        ) {
            if let Ty::Named(ref name, ref args) = target {
                if let Some(unsealed) = self.unseal_opaque_alias_ty(name, args) {
                    return self.bind_ty_var(var, unsealed, span);
                }
            }
        }

        // Validate constraint kind (`Seq` / `Numeric` / `Fractional` / `DeepMergeClosed`)
        // against concrete type.
        let target = if matches!(
            var_kind,
            VarKind::Seq | VarKind::Numeric | VarKind::Fractional
        ) {
            self.widen_singleton_or_refinement(&target)
        } else {
            target
        };
        match var_kind {
            VarKind::Any => {}
            VarKind::DeepMergeClosed => {
                self.enforce_deep_merge_closed(&target, 0, span)?;
            }
            VarKind::Fractional => match &target {
                Ty::Float | Ty::Rat => {}
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: decimal literal expects `Rat` or `Float`, found `{}`",
                            self.resolve_ty(other)
                        ),
                        span,
                    ))
                }
            },
            VarKind::Numeric => match &target {
                Ty::Int | Ty::Float | Ty::Rat => {}
                Ty::String => {
                    return Err(Syntax::error(
                        "Type `String` does not support numeric operations (use `~` for string concatenation)",
                        span,
                    ))
                }
                Ty::Regex => {
                    return Err(Syntax::error(
                        "Type `Regex` does not support numeric operations (if you intended division `/`, add spaces around `/` like `a / b` so `/.../` is not lexed as a regex literal)",
                        span,
                    ))
                }
                Ty::Bytes | Ty::List(_) => {
                    return Err(Syntax::error(
                        &format!(
                            "Type `{}` does not support numeric operations (use `++` for sequence concatenation)",
                            self.resolve_ty(&target)
                        ),
                        span,
                    ))
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Type `{}` does not support numeric operations (expected `Int`, `Float`, or `Rat`)",
                            self.resolve_ty(other)
                        ),
                        span,
                    ))
                }
            },
            VarKind::Seq => match &target {
                Ty::Bytes | Ty::List(_) => {}
                Ty::String => {
                    return Err(Syntax::error(
                        "Type `String` does not support `++` (use `~` for string concatenation)",
                        span,
                    ))
                }
                other => {
                    return Err(Syntax::error(
                        &format!(
                            "Type `{}` does not support `++` (expected `[a]` or `Bytes`)",
                            self.resolve_ty(other)
                        ),
                        span,
                    ))
                }
            },
        }

        self.occurs_and_adjust_ty(var, var_level, &target, span)?;
        if var_has_rec {
            let rc = if self.arena.trail_depth == 0 {
                self.note_effect_mutated_ty_var(var);
                let rc = match core::mem::replace(
                    &mut self.arena.ty_vars[var.0],
                    TyVarState::Link(target.clone()),
                ) {
                    TyVarState::Unbound {
                        record: Some(rc), ..
                    } => rc,
                    _ => unreachable!(),
                };
                self.propagate_escape_sink_ty_var(var, span)?;
                rc
            } else {
                if var_rec_len > 0 {
                    self.limits.unify_steps = self.limits.unify_steps.saturating_add(var_rec_len);
                    if self.limits.unify_steps > MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit (record constraint too large)",
                            span,
                        ));
                    }
                }
                let rc = match self.arena.ty_vars[var.0].clone() {
                    TyVarState::Unbound {
                        record: Some(rc), ..
                    } => rc,
                    _ => unreachable!(),
                };
                self.set_ty_var_checked(var, TyVarState::Link(target.clone()), span)?;
                rc
            };
            // Link `var -> target` BEFORE checking `rc` so F-bounded recursive
            // records (`record Node = { next :: Option Node }`) resolve `var`
            // inside `rc.fields` immediately without looping.
            return self.check_record_constraint_against(&target, &rc, span);
        }
        self.set_ty_var_checked(var, TyVarState::Link(target), span)?;
        Ok(())
    }

    /// Verifies (and propagates `VarKind::DeepMergeClosed` through nested map
    /// type variables) that `ty` is closed under recursive `deep-merge` (never a
    /// union of two or more `Map` types or a sealed alias/skolem that might hide
    /// a `Map` inside a union).
    pub(super) fn enforce_deep_merge_closed(
        &mut self,
        ty: &Ty,
        depth: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > 32 {
            return Err(Syntax::error(
                "Nested map type depth in `deep-merge` exceeded static depth limit (32)",
                span,
            ));
        }
        let resolved = self.resolve_ty(ty);
        match resolved {
            Ty::Map(_, v) => self.enforce_deep_merge_closed(&v, depth + 1, span),
            Ty::Var(id) => {
                if let TyVarState::Unbound {
                    level,
                    kind,
                    record,
                } = self.arena.ty_vars[id.0].clone()
                {
                    let joined = kind.try_join(VarKind::DeepMergeClosed).unwrap_or(kind);
                    self.set_ty_var_checked(
                        id,
                        TyVarState::Unbound {
                            level,
                            kind: joined,
                            record,
                        },
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::Union(members) => {
                let mut map_count = 0usize;
                for m in &members {
                    let rm = self.resolve_ty(m);
                    match rm {
                        Ty::Map(_, _) => {
                            map_count += 1;
                            if map_count > 1 {
                                return Err(Syntax::error(
                                    &format!(
                                        "Type `{}` is not closed under polymorphic `deep-merge` (union contains multiple distinct `Map` types); unify into a single `Map` value type or call `deep-merge` directly on both maps",
                                        self.resolve_ty(ty)
                                    ),
                                    span,
                                ));
                            }
                            self.enforce_deep_merge_closed(&rm, depth + 1, span)?;
                        }
                        Ty::Var(_) | Ty::Skolem(_, _) | Ty::Neg(_) => {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` cannot be proven closed under polymorphic `deep-merge`",
                                    self.resolve_ty(ty)
                                ),
                                span,
                            ));
                        }
                        _ => {
                            let (has_map, has_var) = self.ty_contains_map_or_var(&rm, depth + 1);
                            if has_map || has_var {
                                map_count += 1;
                                if map_count > 1 {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Type `{}` is not closed under polymorphic `deep-merge`",
                                            self.resolve_ty(ty)
                                        ),
                                        span,
                                    ));
                                }
                                self.enforce_deep_merge_closed(&rm, depth + 1, span)?;
                            }
                        }
                    }
                }
                Ok(())
            }
            Ty::Intersection(members) => {
                for m in &members {
                    self.enforce_deep_merge_closed(m, depth + 1, span)?;
                }
                Ok(())
            }
            Ty::Neg(_) | Ty::Skolem(_, _) => Err(Syntax::error(
                &format!(
                    "Type `{}` cannot be proven closed under polymorphic `deep-merge`",
                    self.resolve_ty(ty)
                ),
                span,
            )),
            Ty::Named(ref n, ref args) => {
                enum DeepMergeNamed {
                    Alias {
                        target: crate::compiler::interface::PortableTypeExpr,
                        is_opaque: bool,
                        sealed: bool,
                    },
                    Contract {
                        base: crate::compiler::interface::PortableTypeExpr,
                    },
                    Other,
                }
                let kind = match self.lookup_canonical_type_def(n) {
                    Some(super::TypeDef::Alias {
                        target,
                        is_opaque,
                        sealed,
                        ..
                    }) => DeepMergeNamed::Alias {
                        target: target.clone(),
                        is_opaque: *is_opaque,
                        sealed: *sealed,
                    },
                    Some(super::TypeDef::Contract { base, .. }) => DeepMergeNamed::Contract {
                        base: base.clone(),
                    },
                    _ => DeepMergeNamed::Other,
                };
                match kind {
                    DeepMergeNamed::Alias {
                        target,
                        is_opaque,
                        sealed,
                    } => {
                        let resolved_target =
                            self.resolve_portable_type_expr(&target, args, None, span)?;
                        if is_opaque && sealed {
                            let (has_map, has_var) =
                                self.ty_contains_map_or_var(&resolved_target, depth + 1);
                            if has_map || has_var {
                                return Err(Syntax::error(
                                    &format!(
                                        "Sealed opaque type `{}` wraps a `Map` and cannot be deep-merged outside its defining module",
                                        self.resolve_ty(ty)
                                    ),
                                    span,
                                ));
                            }
                            return Ok(());
                        }
                        self.enforce_deep_merge_closed(&resolved_target, depth + 1, span)
                    }
                    DeepMergeNamed::Contract { base } => {
                        let resolved_base =
                            self.resolve_portable_type_expr(&base, args, None, span)?;
                        let (has_map, has_var) =
                            self.ty_contains_map_or_var(&resolved_base, depth + 1);
                        if has_map || has_var {
                            return Err(Syntax::error(
                                &format!(
                                    "Contract type `{}` wraps a `Map` and cannot be deep-merged without re-validating its contract predicate",
                                    self.resolve_ty(ty)
                                ),
                                span,
                            ));
                        }
                        Ok(())
                    }
                    DeepMergeNamed::Other => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    pub(super) fn occurs_and_adjust_ty(
        &mut self,
        target_var: TyVarId,
        target_level: usize,
        ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited: HashMap<TyVarId, usize> = HashMap::new();
        let mut skolem_visited: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        self.occurs_and_adjust_ty_inner(
            target_var,
            target_level,
            ty,
            &mut visited,
            &mut skolem_visited,
            &mut visited_row,
            span,
            0,
        )
    }

    #[inline]
    pub(in crate::compiler::unify) fn charge_ty_str_unify_steps(
        &mut self,
        s: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        let extra = Self::ty_str_cost(s).saturating_sub(1);
        if extra > 0 {
            self.limits.unify_steps = self.limits.unify_steps.saturating_add(extra);
            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                    span,
                ));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn occurs_and_adjust_ty_inner(
        &mut self,
        target_var: TyVarId,
        target_level: usize,
        ty: &Ty,
        visited: &mut HashMap<TyVarId, usize>,
        skolem_visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        span: &Span,
        depth: usize,
    ) -> Result<(), Syntax> {
        if depth > MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum nesting depth during unification",
                span,
            ));
        }
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        match ty {
            Ty::Unit
            | Ty::Int
            | Ty::Float
            | Ty::Rat
            | Ty::Bool
            | Ty::String
            | Ty::Keyword
            | Ty::Bytes
            | Ty::FloatArray
            | Ty::Regex => Ok(()),
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                let mut first = true;
                loop {
                    if cur_id == target_var {
                        return Err(Syntax::error(
                            "Infinite type detected during unification (occurs check failed)",
                            span,
                        ));
                    }
                    if visited
                        .get(&cur_id)
                        .is_some_and(|&prev_level| prev_level <= target_level)
                    {
                        return Ok(());
                    }
                    visited.insert(cur_id, target_level);
                    if !first {
                        self.limits.unify_steps += 1;
                        if self.limits.unify_steps > MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                span,
                            ));
                        }
                    }
                    first = false;
                    match self.arena.ty_vars.get(cur_id.0).cloned() {
                        Some(TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = next_id;
                        }
                        Some(TyVarState::Link(target)) => {
                            return self.occurs_and_adjust_ty_inner(
                                target_var,
                                target_level,
                                &target,
                                visited,
                                skolem_visited,
                                visited_row,
                                span,
                                depth + 1,
                            );
                        }
                        Some(TyVarState::Unbound { .. }) => {
                            return self.check_record_skolems_and_lower_inner(
                                cur_id,
                                target_level,
                                skolem_visited,
                                span,
                            );
                        }
                        None => return Ok(()),
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    self.occurs_and_adjust_ty_inner(
                        target_var,
                        target_level,
                        e,
                        visited,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => self.occurs_and_adjust_ty_inner(
                target_var,
                target_level,
                elem,
                visited,
                skolem_visited,
                visited_row,
                span,
                depth + 1,
            ),
            Ty::Map(k, v) => {
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    k,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    v,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    arg,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    ret,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                let mut tail_to_lower: Option<RowVarId> = None;
                let mut cur_eff = effect;
                loop {
                    match cur_eff {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tag, tail } => {
                            let tag_cost = Self::ty_str_cost(&tag.name);
                            self.limits.unify_steps =
                                self.limits.unify_steps.saturating_add(tag_cost);
                            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                return Err(Syntax::error(
                                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                    span,
                                ));
                            }
                            if let Some(&sk_level) = self.effects.skolem_effect_levels.get(&tag.id)
                            {
                                if target_level < sk_level {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Rigid polymorphic effect variable `{}` cannot escape its lexical scope",
                                            tag.name
                                        ),
                                        span,
                                    ));
                                }
                            }
                            cur_eff = tail;
                        }
                        EffectRow::Var(rv) => {
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkEffect(next)) => cur_eff = next,
                                Some(RowVarState::UnboundEffect { .. }) => {
                                    tail_to_lower = Some(*rv);
                                    break;
                                }
                                _ => break,
                            }
                        }
                    }
                }
                if let Some(rv) = tail_to_lower {
                    self.lower_row_var_level(rv, target_level);
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                let mut next_rv: Option<RowVarId> = None;
                loop {
                    match cur_row {
                        FieldRow::Empty => break,
                        FieldRow::Extend {
                            label,
                            ty: fty,
                            tail,
                        } => {
                            self.charge_ty_str_unify_steps(label, span)?;
                            self.occurs_and_adjust_ty_inner(
                                target_var,
                                target_level,
                                fty,
                                visited,
                                skolem_visited,
                                visited_row,
                                span,
                                depth + 1,
                            )?;
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            next_rv = Some(*rv);
                            break;
                        }
                    }
                }
                while let Some(rv) = next_rv.take() {
                    if !visited_row.insert(rv) {
                        break;
                    }
                    enum RowStep {
                        Done,
                        LowerAndHom(Option<Ty>),
                        Linked {
                            fields: Vec<Ty>,
                            tail: Option<RowVarId>,
                        },
                    }
                    let step = match self.arena.row_vars.get(rv.0) {
                        Some(RowVarState::LinkField(linked)) => {
                            let mut fields = Vec::new();
                            let mut c = linked;
                            let mut tail = None;
                            loop {
                                match c {
                                    FieldRow::Empty => break,
                                    FieldRow::Var(nrv) => {
                                        tail = Some(*nrv);
                                        break;
                                    }
                                    FieldRow::Extend {
                                        label,
                                        ty: fty,
                                        tail: t,
                                    } => {
                                        self.limits.unify_steps = self
                                            .limits
                                            .unify_steps
                                            .saturating_add(Self::ty_str_cost(label));
                                        if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                            return Err(Syntax::error(
                                                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                                span,
                                            ));
                                        }
                                        fields.push((**fty).clone());
                                        c = t;
                                    }
                                }
                            }
                            RowStep::Linked { fields, tail }
                        }
                        Some(RowVarState::UnboundField { homogeneous, .. }) => {
                            RowStep::LowerAndHom(homogeneous.clone())
                        }
                        Some(RowVarState::SkolemField { name, level }) => {
                            if target_level < *level {
                                return Err(Syntax::error(
                                    &format!(
                                        "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                        name
                                    ),
                                    span,
                                ));
                            }
                            let extra = Self::ty_str_cost(name).saturating_sub(1);
                            if extra > 0 {
                                self.limits.unify_steps =
                                    self.limits.unify_steps.saturating_add(extra);
                                if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                    return Err(Syntax::error(
                                        "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                        span,
                                    ));
                                }
                            }
                            RowStep::Done
                        }
                        _ => RowStep::Done,
                    };
                    match step {
                        RowStep::Done => {}
                        RowStep::LowerAndHom(hom) => {
                            self.lower_row_var_level(rv, target_level);
                            if let Some(elem_ty) = hom {
                                self.occurs_and_adjust_ty_inner(
                                    target_var,
                                    target_level,
                                    &elem_ty,
                                    visited,
                                    skolem_visited,
                                    visited_row,
                                    span,
                                    depth + 1,
                                )?;
                            }
                        }
                        RowStep::Linked { fields, tail } => {
                            for fty in fields {
                                self.occurs_and_adjust_ty_inner(
                                    target_var,
                                    target_level,
                                    &fty,
                                    visited,
                                    skolem_visited,
                                    visited_row,
                                    span,
                                    depth + 1,
                                )?;
                            }
                            next_rv = tail;
                        }
                    }
                }
                Ok(())
            }
            Ty::Named(name, args) => {
                self.charge_ty_str_unify_steps(name, span)?;
                for a in args {
                    self.occurs_and_adjust_ty_inner(
                        target_var,
                        target_level,
                        a,
                        visited,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            Ty::EffectHandle { tag, arg, ret } => {
                self.charge_ty_str_unify_steps(&tag.name, span)?;
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    arg,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_and_adjust_ty_inner(
                    target_var,
                    target_level,
                    ret,
                    visited,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )
            }
            Ty::Skolem(sk_id, sk_name) => {
                self.charge_ty_str_unify_steps(sk_name, span)?;
                if let Some(&sk_level) = self.effects.skolem_levels.get(sk_id) {
                    if target_level < sk_level {
                        return Err(Syntax::error(
                            &format!(
                                "Rigid polymorphic type variable `{}` cannot escape its lexical handler scope",
                                sk_name
                            ),
                            span,
                        ));
                    }
                }
                Ok(())
            }
            Ty::Singleton(
                crate::common::SingletonTy::String(s) | crate::common::SingletonTy::Keyword(s),
            ) => self.charge_ty_str_unify_steps(s, span),
            Ty::Never | Ty::Singleton(_) => Ok(()),
            Ty::Neg(inner) => self.occurs_and_adjust_ty_inner(
                target_var,
                target_level,
                inner,
                visited,
                skolem_visited,
                visited_row,
                span,
                depth + 1,
            ),
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in members {
                    self.occurs_and_adjust_ty_inner(
                        target_var,
                        target_level,
                        m,
                        visited,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn occurs_row_in_ty(
        &mut self,
        target_row: RowVarId,
        target_level: usize,
        ty: &Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited_ty = HashSet::new();
        let mut skolem_visited = HashSet::new();
        let mut visited_row = HashSet::new();
        self.occurs_row_in_ty_inner(
            target_row,
            target_level,
            ty,
            &mut visited_ty,
            &mut skolem_visited,
            &mut visited_row,
            span,
            0,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn occurs_row_in_ty_inner(
        &mut self,
        target_row: RowVarId,
        target_level: usize,
        ty: &Ty,
        visited_ty: &mut HashSet<TyVarId>,
        skolem_visited: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        span: &Span,
        depth: usize,
    ) -> Result<(), Syntax> {
        if depth > MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum nesting depth during unification",
                span,
            ));
        }
        self.limits.unify_steps += 1;
        if self.limits.unify_steps > MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                span,
            ));
        }
        match ty {
            Ty::Singleton(
                crate::common::SingletonTy::String(s) | crate::common::SingletonTy::Keyword(s),
            ) => self.charge_ty_str_unify_steps(s, span),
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
            | Ty::Never
            | Ty::Singleton(_) => Ok(()),
            Ty::Skolem(sk_id, sk_name) => {
                self.charge_ty_str_unify_steps(sk_name, span)?;
                if let Some(&sk_level) = self.effects.skolem_levels.get(sk_id) {
                    if target_level < sk_level {
                        return Err(Syntax::error(
                            &format!(
                                "Rigid polymorphic type variable `{}` cannot escape its lexical handler scope",
                                sk_name
                            ),
                            span,
                        ));
                    }
                }
                Ok(())
            }
            Ty::Neg(inner) => self.occurs_row_in_ty_inner(
                target_row,
                target_level,
                inner,
                visited_ty,
                skolem_visited,
                visited_row,
                span,
                depth + 1,
            ),
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                let mut first = true;
                loop {
                    if !visited_ty.insert(cur_id) {
                        return Ok(());
                    }
                    if !first {
                        self.limits.unify_steps += 1;
                        if self.limits.unify_steps > MAX_UNIFY_STEPS {
                            return Err(Syntax::error(
                                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                span,
                            ));
                        }
                    }
                    first = false;
                    match self.arena.ty_vars.get(cur_id.0).cloned() {
                        Some(TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = next_id;
                        }
                        Some(TyVarState::Link(target)) => {
                            return self.occurs_row_in_ty_inner(
                                target_row,
                                target_level,
                                &target,
                                visited_ty,
                                skolem_visited,
                                visited_row,
                                span,
                                depth + 1,
                            );
                        }
                        Some(TyVarState::Unbound { record, .. }) => {
                            self.check_record_skolems_and_lower_inner(
                                cur_id,
                                target_level,
                                skolem_visited,
                                span,
                            )?;
                            if let Some(rc) = record {
                                for (k, fty) in &rc.fields {
                                    self.charge_ty_str_unify_steps(k, span)?;
                                    self.occurs_row_in_ty_inner(
                                        target_row,
                                        target_level,
                                        fty,
                                        visited_ty,
                                        skolem_visited,
                                        visited_row,
                                        span,
                                        depth + 1,
                                    )?;
                                }
                                if let Some(ref hom) = rc.homogeneous {
                                    self.occurs_row_in_ty_inner(
                                        target_row,
                                        target_level,
                                        hom,
                                        visited_ty,
                                        skolem_visited,
                                        visited_row,
                                        span,
                                        depth + 1,
                                    )?;
                                }
                            }
                            return Ok(());
                        }
                        None => return Ok(()),
                    }
                }
            }
            Ty::Tuple(elems) => {
                for e in elems {
                    self.occurs_row_in_ty_inner(
                        target_row,
                        target_level,
                        e,
                        visited_ty,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => self.occurs_row_in_ty_inner(
                target_row,
                target_level,
                elem,
                visited_ty,
                skolem_visited,
                visited_row,
                span,
                depth + 1,
            ),
            Ty::Map(k, v) => {
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    k,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    v,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    arg,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    ret,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                let mut tail_to_lower: Option<RowVarId> = None;
                let mut cur_eff = effect;
                loop {
                    match cur_eff {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tag, tail } => {
                            let tag_cost = Self::ty_str_cost(&tag.name);
                            self.limits.unify_steps =
                                self.limits.unify_steps.saturating_add(tag_cost);
                            if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                return Err(Syntax::error(
                                    "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                    span,
                                ));
                            }
                            if let Some(&sk_level) = self.effects.skolem_effect_levels.get(&tag.id)
                            {
                                if target_level < sk_level {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Rigid polymorphic effect variable `{}` cannot escape its lexical scope",
                                            tag.name
                                        ),
                                        span,
                                    ));
                                }
                            }
                            cur_eff = tail;
                        }
                        EffectRow::Var(rv) => {
                            if *rv == target_row {
                                return Err(Syntax::error(
                                    "Infinite effect row cycle detected during unification",
                                    span,
                                ));
                            }
                            if !visited_row.insert(*rv) {
                                break;
                            }
                            match self.arena.row_vars.get(rv.0) {
                                Some(RowVarState::LinkEffect(next)) => cur_eff = next,
                                Some(RowVarState::UnboundEffect { .. }) => {
                                    tail_to_lower = Some(*rv);
                                    break;
                                }
                                _ => break,
                            }
                        }
                    }
                }
                if let Some(rv) = tail_to_lower {
                    self.lower_row_var_level(rv, target_level);
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur_row = row;
                let mut next_rv: Option<RowVarId> = None;
                loop {
                    match cur_row {
                        FieldRow::Empty => break,
                        FieldRow::Extend {
                            label,
                            ty: fty,
                            tail,
                        } => {
                            self.charge_ty_str_unify_steps(label, span)?;
                            self.occurs_row_in_ty_inner(
                                target_row,
                                target_level,
                                fty,
                                visited_ty,
                                skolem_visited,
                                visited_row,
                                span,
                                depth + 1,
                            )?;
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            next_rv = Some(*rv);
                            break;
                        }
                    }
                }
                while let Some(rv) = next_rv.take() {
                    if rv == target_row {
                        return Err(Syntax::error(
                            "Infinite row type cycle detected during unification",
                            span,
                        ));
                    }
                    if !visited_row.insert(rv) {
                        break;
                    }
                    enum RowStep {
                        Done,
                        LowerAndHom(Option<Ty>),
                        Linked {
                            fields: Vec<Ty>,
                            tail: Option<RowVarId>,
                        },
                    }
                    let step = match self.arena.row_vars.get(rv.0) {
                        Some(RowVarState::LinkField(linked)) => {
                            let mut fields = Vec::new();
                            let mut c = linked;
                            let mut tail = None;
                            loop {
                                match c {
                                    FieldRow::Empty => break,
                                    FieldRow::Var(nrv) => {
                                        tail = Some(*nrv);
                                        break;
                                    }
                                    FieldRow::Extend {
                                        label,
                                        ty: fty,
                                        tail: t,
                                    } => {
                                        self.limits.unify_steps = self
                                            .limits
                                            .unify_steps
                                            .saturating_add(Self::ty_str_cost(label));
                                        if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                            return Err(Syntax::error(
                                                "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                                span,
                                            ));
                                        }
                                        fields.push((**fty).clone());
                                        c = t;
                                    }
                                }
                            }
                            RowStep::Linked { fields, tail }
                        }
                        Some(RowVarState::UnboundField { homogeneous, .. }) => {
                            RowStep::LowerAndHom(homogeneous.clone())
                        }
                        Some(RowVarState::SkolemField { name, level }) => {
                            if target_level < *level {
                                return Err(Syntax::error(
                                    &format!(
                                        "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                        name
                                    ),
                                    span,
                                ));
                            }
                            let extra = Self::ty_str_cost(name).saturating_sub(1);
                            if extra > 0 {
                                self.limits.unify_steps =
                                    self.limits.unify_steps.saturating_add(extra);
                                if self.limits.unify_steps > MAX_UNIFY_STEPS {
                                    return Err(Syntax::error(
                                        "Type inference exceeded unification complexity limit (type is too large or deeply nested)",
                                        span,
                                    ));
                                }
                            }
                            RowStep::Done
                        }
                        _ => RowStep::Done,
                    };
                    match step {
                        RowStep::Done => {}
                        RowStep::LowerAndHom(hom) => {
                            self.lower_row_var_level(rv, target_level);
                            if let Some(elem_ty) = hom {
                                self.occurs_row_in_ty_inner(
                                    target_row,
                                    target_level,
                                    &elem_ty,
                                    visited_ty,
                                    skolem_visited,
                                    visited_row,
                                    span,
                                    depth + 1,
                                )?;
                            }
                        }
                        RowStep::Linked { fields, tail } => {
                            for fty in fields {
                                self.occurs_row_in_ty_inner(
                                    target_row,
                                    target_level,
                                    &fty,
                                    visited_ty,
                                    skolem_visited,
                                    visited_row,
                                    span,
                                    depth + 1,
                                )?;
                            }
                            next_rv = tail;
                        }
                    }
                }
                Ok(())
            }
            Ty::Named(name, args) => {
                self.charge_ty_str_unify_steps(name, span)?;
                for a in args {
                    self.occurs_row_in_ty_inner(
                        target_row,
                        target_level,
                        a,
                        visited_ty,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            Ty::EffectHandle { tag, arg, ret } => {
                self.charge_ty_str_unify_steps(&tag.name, span)?;
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    arg,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )?;
                self.occurs_row_in_ty_inner(
                    target_row,
                    target_level,
                    ret,
                    visited_ty,
                    skolem_visited,
                    visited_row,
                    span,
                    depth + 1,
                )
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in members {
                    self.occurs_row_in_ty_inner(
                        target_row,
                        target_level,
                        m,
                        visited_ty,
                        skolem_visited,
                        visited_row,
                        span,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn row_level(&self, rv: RowVarId) -> usize {
        match self.arena.row_vars[rv.0] {
            RowVarState::UnboundField { level, .. }
            | RowVarState::UnboundEffect { level }
            | RowVarState::SkolemField { level, .. } => level,
            _ => unreachable!("row_level called on linked row var"),
        }
    }

    fn is_skolem_field(&self, rv: RowVarId) -> Option<&str> {
        match &self.arena.row_vars[rv.0] {
            RowVarState::SkolemField { name, .. } => Some(name.as_str()),
            _ => None,
        }
    }

    pub(super) fn field_row_homogeneous(&self, rv: RowVarId) -> Option<Ty> {
        match &self.arena.row_vars[rv.0] {
            RowVarState::UnboundField { homogeneous, .. } => homogeneous.clone(),
            _ => None,
        }
    }

    pub(super) fn field_row_lacks(&self, rv: RowVarId) -> BTreeSet<String> {
        match &self.arena.row_vars[rv.0] {
            RowVarState::UnboundField { lacks, .. } => lacks.clone(),
            _ => BTreeSet::new(),
        }
    }

    pub(super) fn attach_lacks(
        &mut self,
        rv: RowVarId,
        keys: &BTreeSet<String>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if keys.is_empty() {
            return Ok(());
        }
        let state = self.arena.row_vars[rv.0].clone();
        match state {
            RowVarState::UnboundField {
                level,
                homogeneous,
                mut lacks,
            } => {
                lacks.extend(keys.iter().cloned());
                self.set_row_var_checked(
                    rv,
                    RowVarState::UnboundField {
                        level,
                        homogeneous,
                        lacks,
                    },
                    span,
                )?;
                Ok(())
            }
            RowVarState::SkolemField { name, .. } => {
                let names: Vec<&str> = keys.iter().map(String::as_str).collect();
                Err(Syntax::error(
                    &format!(
                        "Cannot assume abstract `{}` lacks field(s): {}",
                        name,
                        names.join(", ")
                    ),
                    span,
                ))
            }
            RowVarState::LinkField(next) => {
                let (fields, tail) = self.flatten_field_row(&next);
                for k in keys {
                    if fields.contains_key(k) {
                        return Err(Syntax::error(
                            &format!(
                                "Record field `{}` was removed by a record rest pattern and is absent here",
                                k
                            ),
                            span,
                        ));
                    }
                }
                if let Some(tail_rv) = tail {
                    self.attach_lacks(tail_rv, keys, span)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn enforce_lacks_on_fields(
        &mut self,
        rv: RowVarId,
        fields: &BTreeMap<String, Ty>,
        next_tail: Option<RowVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let lacks = self.field_row_lacks(rv);
        if lacks.is_empty() {
            return Ok(());
        }
        for k in &lacks {
            if fields.contains_key(k) {
                return Err(Syntax::error(
                    &format!(
                        "Record field `{}` was removed by a record rest pattern and is absent here",
                        k
                    ),
                    span,
                ));
            }
        }
        if let Some(tail_rv) = next_tail {
            self.attach_lacks(tail_rv, &lacks, span)?;
        }
        Ok(())
    }

    pub(super) fn attach_homogeneous(
        &mut self,
        rv: RowVarId,
        elem_ty: Ty,
        span: &Span,
    ) -> Result<(), Syntax> {
        let state = self.arena.row_vars[rv.0].clone();
        match state {
            RowVarState::UnboundField {
                level,
                homogeneous,
                lacks,
            } => {
                self.occurs_row_in_ty(rv, level, &elem_ty, span)?;
                if let Some(existing) = homogeneous {
                    if self.ty_contains_union(&elem_ty) {
                        self.check_subtype(&existing, &elem_ty, span)?;
                    } else if self.ty_contains_union(&existing) {
                        self.check_subtype(&elem_ty, &existing, span)?;
                        self.set_row_var_checked(
                            rv,
                            RowVarState::UnboundField {
                                level,
                                homogeneous: Some(elem_ty),
                                lacks,
                            },
                            span,
                        )?;
                    } else {
                        self.unify(&existing, &elem_ty, span)?;
                    }
                } else {
                    self.set_row_var_checked(
                        rv,
                        RowVarState::UnboundField {
                            level,
                            homogeneous: Some(elem_ty),
                            lacks,
                        },
                        span,
                    )?;
                }
                Ok(())
            }
            RowVarState::SkolemField { name, .. } => Err(Syntax::error(
                &format!(
                    "Cannot assume abstract `{}` has homogeneous field types",
                    name
                ),
                span,
            )),
            RowVarState::LinkField(next) => {
                let (fields, tail) = self.flatten_field_row(&next);
                for ty in fields.values() {
                    if self.ty_contains_union(&elem_ty) {
                        self.check_subtype(ty, &elem_ty, span)?;
                    } else {
                        self.unify(ty, &elem_ty, span)?;
                    }
                }
                if let Some(tail_rv) = tail {
                    self.attach_homogeneous(tail_rv, elem_ty, span)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn enforce_homogeneous_on_fields(
        &mut self,
        rv: RowVarId,
        fields: &BTreeMap<String, Ty>,
        next_tail: Option<RowVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Some(elem_ty) = self.field_row_homogeneous(rv) {
            for ty in fields.values() {
                if self.ty_contains_union(&elem_ty) {
                    self.check_subtype(ty, &elem_ty, span)?;
                } else {
                    self.unify(ty, &elem_ty, span)?;
                }
            }
            if let Some(tail_rv) = next_tail {
                self.attach_homogeneous(tail_rv, elem_ty, span)?;
            }
        }
        Ok(())
    }

    /// Rémy + Leijen Scoped-Labels row unification for both structural records
    /// (`is_variant = false`) and open nominal variants (`is_variant = true`).
    #[inline(never)]
    pub(super) fn unify_field_row(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        is_variant: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let (Some(rv1), Some(rv2)) = (
            self.follow_row_var_link_chain(r1),
            self.follow_row_var_link_chain(r2),
        ) {
            if rv1 == rv2 {
                return Ok(());
            }
        }
        let (fields1, tail1) = self.flatten_field_row(r1);
        let (fields2, tail2) = self.flatten_field_row(r2);

        for k in fields1.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }
        for k in fields2.keys() {
            self.charge_ty_str_unify_steps(k, span)?;
        }

        // 1. Unify all shared labels.
        for (k, ty1) in &fields1 {
            if let Some(ty2) = fields2.get(k) {
                self.unify(ty1, ty2, span)?;
            }
        }

        self.unify_field_row_remainders(r1, r2, fields1, tail1, fields2, tail2, is_variant, span)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn unify_field_row_remainders(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        fields1: BTreeMap<String, Ty>,
        tail1: Option<RowVarId>,
        fields2: BTreeMap<String, Ty>,
        tail2: Option<RowVarId>,
        is_variant: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        // 2. Compute asymmetric remainders cleanly in a single pass.
        let mut only1 = BTreeMap::new();
        for (k, v) in &fields1 {
            if !fields2.contains_key(k) {
                only1.insert(k.clone(), v.clone());
            }
        }
        let mut only2 = BTreeMap::new();
        for (k, v) in &fields2 {
            if !fields1.contains_key(k) {
                only2.insert(k.clone(), v.clone());
            }
        }

        // Refresh tails in case unifying shared field types linked them.
        let (extra1, tail1) = match tail1 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        for (k, v) in extra1 {
            if !fields1.contains_key(&k) && !fields2.contains_key(&k) {
                only1.entry(k).or_insert(v);
            }
        }
        let (extra2, tail2) = match tail2 {
            Some(v) => self.flatten_field_row(&FieldRow::Var(v)),
            None => (BTreeMap::new(), None),
        };
        for (k, v) in extra2 {
            if !fields2.contains_key(&k) && !fields1.contains_key(&k) {
                only2.entry(k).or_insert(v);
            }
        }

        let missing_err =
            |u: &Self, missing: &BTreeMap<String, Ty>, actual: &FieldRow| -> Syntax {
                let names: Vec<&str> = missing.keys().map(String::as_str).collect();
                if is_variant {
                    Syntax::error(
                        &format!(
                            "Unhandled variant label(s): {} (add a matching arm or wildcard `_`)",
                            names.join(", ")
                        ),
                        span,
                    )
                } else {
                    let (actual_fields, actual_tail) = u.flatten_field_row(actual);
                    let visible_fields: BTreeMap<String, Ty> = actual_fields
                        .into_iter()
                        .filter(|(k, _)| !k.starts_with("__"))
                        .collect();
                    let rendered = u.resolve_ty(&Ty::Record(FieldRow::from_fields(
                        visible_fields.clone(),
                        actual_tail,
                    )));
                    let mut err = Syntax::error(
                        &format!(
                            "Record `{}` is missing required field(s): {}",
                            rendered,
                            names.join(", ")
                        ),
                        span,
                    );
                    if names.len() == 1 {
                        if let Some(best) = crate::compiler::syntax::closest_ident_suggestion(
                            names[0],
                            visible_fields.keys().map(String::as_str),
                        ) {
                            err = err.with_hint(format!("did you mean `{}`?", best));
                        }
                    }
                    err
                }
            };

        match (only1.is_empty(), only2.is_empty()) {
            (true, true) => match (tail1, tail2) {
                (None, None) => Ok(()),
                (Some(v1), Some(v2)) if v1 == v2 => Ok(()),
                (Some(v1), Some(v2)) => {
                    match (self.is_skolem_field(v1), self.is_skolem_field(v2)) {
                        (Some(n1), Some(n2)) => {
                            Err(Syntax::error(
                                &format!(
                                    "Cannot unify distinct abstract record rows `{}` and `{}`",
                                    n1, n2
                                ),
                                span,
                            ))
                        }
                        (Some(n1), None) => {
                            let sk_lvl = self.row_level(v1);
                            let lvl2 = self.row_level(v2);
                            if lvl2 < sk_lvl {
                                let name = n1.to_string();
                                return Err(Syntax::error(
                                    &format!(
                                        "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                        name
                                    ),
                                    span,
                                ));
                            }
                            if let Some(hom2) = self.field_row_homogeneous(v2) {
                                self.attach_homogeneous(v1, hom2, span)?;
                            }
                            let lacks2 = self.field_row_lacks(v2);
                            self.attach_lacks(v1, &lacks2, span)?;
                            self.set_row_var_checked(
                                v2,
                                RowVarState::LinkField(FieldRow::Var(v1)),
                                span,
                            )?;
                            Ok(())
                        }
                        (None, Some(n2)) => {
                            let sk_lvl = self.row_level(v2);
                            let lvl1 = self.row_level(v1);
                            if lvl1 < sk_lvl {
                                let name = n2.to_string();
                                return Err(Syntax::error(
                                    &format!(
                                        "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                        name
                                    ),
                                    span,
                                ));
                            }
                            if let Some(hom1) = self.field_row_homogeneous(v1) {
                                self.attach_homogeneous(v2, hom1, span)?;
                            }
                            let lacks1 = self.field_row_lacks(v1);
                            self.attach_lacks(v2, &lacks1, span)?;
                            self.set_row_var_checked(
                                v1,
                                RowVarState::LinkField(FieldRow::Var(v2)),
                                span,
                            )?;
                            Ok(())
                        }
                        (None, None) => {
                            let min_lvl = self.row_level(v1).min(self.row_level(v2));
                            let hom1 = self.field_row_homogeneous(v1);
                            let hom2 = self.field_row_homogeneous(v2);
                            let mut merged_lacks = self.field_row_lacks(v1);
                            merged_lacks.extend(self.field_row_lacks(v2));
                            let merged_hom = match (hom1, hom2) {
                                (Some(a), Some(b)) => {
                                    self.unify(&a, &b, span)?;
                                    Some(a)
                                }
                                (Some(a), None) | (None, Some(a)) => Some(a),
                                (None, None) => None,
                            };
                            if let Some(ref hom) = merged_hom {
                                self.occurs_row_in_ty(v2, min_lvl, hom, span)?;
                            }
                            self.set_row_var_checked(
                                v2,
                                RowVarState::UnboundField {
                                    level: min_lvl,
                                    homogeneous: merged_hom,
                                    lacks: merged_lacks,
                                },
                                span,
                            )?;
                            self.set_row_var_checked(
                                v1,
                                RowVarState::LinkField(FieldRow::Var(v2)),
                                span,
                            )?;
                            Ok(())
                        }
                    }
                }
                (Some(v), None) | (None, Some(v)) => {
                    if let Some(name) = self.is_skolem_field(v) {
                        return Err(Syntax::error(
                            &format!("Cannot constrain abstract `{}` to a closed record", name),
                            span,
                        ));
                    }
                    self.set_row_var_checked(v, RowVarState::LinkField(FieldRow::Empty), span)?;
                    Ok(())
                }
            },
            (false, true) => {
                let Some(v2) = tail2 else {
                    return Err(missing_err(self, &only1, r2));
                };
                if let Some(name) = self.is_skolem_field(v2) {
                    let names: Vec<&str> = only1.keys().map(String::as_str).collect();
                    return Err(Syntax::error(
                        &format!(
                            "Cannot assume field(s) `{}` exist on abstract `{}`",
                            names.join(", "),
                            name
                        ),
                        span,
                    ));
                }
                let lvl2 = self.row_level(v2);
                for ty in only1.values() {
                    self.occurs_row_in_ty(v2, lvl2, ty, span)?;
                }
                if tail1 == Some(v2) {
                    // Leijen Scoped Labels: `{ k: T | r } ~ { | r }` splits `r` into `{ k: T | r' }`.
                    let fresh_id = RowVarId(self.arena.row_vars.len());
                    self.arena.row_vars.push(RowVarState::UnboundField {
                        level: lvl2,
                        homogeneous: None,
                        lacks: BTreeSet::new(),
                    });
                    self.enforce_lacks_on_fields(v2, &only1, Some(fresh_id), span)?;
                    self.enforce_homogeneous_on_fields(v2, &only1, Some(fresh_id), span)?;
                    self.set_row_var_checked(
                        v2,
                        RowVarState::LinkField(FieldRow::from_fields(only1, Some(fresh_id))),
                        span,
                    )?;
                    return Ok(());
                }
                if let Some(v1) = tail1 {
                    if let Some(name) = self.is_skolem_field(v1) {
                        if lvl2 < self.row_level(v1) {
                            let name = name.to_string();
                            return Err(Syntax::error(
                                &format!(
                                    "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                    name
                                ),
                                span,
                            ));
                        }
                    }
                    self.lower_row_var_level(v1, lvl2);
                    if let Some(hom) = self.field_row_homogeneous(v1) {
                        self.occurs_row_in_ty(v2, lvl2, &hom, span)?;
                    }
                }
                self.enforce_lacks_on_fields(v2, &only1, tail1, span)?;
                self.enforce_homogeneous_on_fields(v2, &only1, tail1, span)?;
                self.set_row_var_checked(
                    v2,
                    RowVarState::LinkField(FieldRow::from_fields(only1, tail1)),
                    span,
                )?;
                Ok(())
            }
            (true, false) => {
                let Some(v1) = tail1 else {
                    return Err(missing_err(self, &only2, r1));
                };
                if let Some(name) = self.is_skolem_field(v1) {
                    let names: Vec<&str> = only2.keys().map(String::as_str).collect();
                    return Err(Syntax::error(
                        &format!(
                            "Cannot assume field(s) `{}` exist on abstract `{}`",
                            names.join(", "),
                            name
                        ),
                        span,
                    ));
                }
                let lvl1 = self.row_level(v1);
                for ty in only2.values() {
                    self.occurs_row_in_ty(v1, lvl1, ty, span)?;
                }
                if tail2 == Some(v1) {
                    // Leijen Scoped Labels: `{ | r } ~ { k: T | r }` splits `r` into `{ k: T | r' }`.
                    let fresh_id = RowVarId(self.arena.row_vars.len());
                    self.arena.row_vars.push(RowVarState::UnboundField {
                        level: lvl1,
                        homogeneous: None,
                        lacks: BTreeSet::new(),
                    });
                    self.enforce_lacks_on_fields(v1, &only2, Some(fresh_id), span)?;
                    self.enforce_homogeneous_on_fields(v1, &only2, Some(fresh_id), span)?;
                    self.set_row_var_checked(
                        v1,
                        RowVarState::LinkField(FieldRow::from_fields(only2, Some(fresh_id))),
                        span,
                    )?;
                    return Ok(());
                }
                if let Some(v2) = tail2 {
                    if let Some(name) = self.is_skolem_field(v2) {
                        if lvl1 < self.row_level(v2) {
                            let name = name.to_string();
                            return Err(Syntax::error(
                                &format!(
                                    "Rigid polymorphic record row `{}` cannot escape its lexical scope",
                                    name
                                ),
                                span,
                            ));
                        }
                    }
                    self.lower_row_var_level(v2, lvl1);
                    if let Some(hom) = self.field_row_homogeneous(v2) {
                        self.occurs_row_in_ty(v1, lvl1, &hom, span)?;
                    }
                }
                self.enforce_lacks_on_fields(v1, &only2, tail2, span)?;
                self.enforce_homogeneous_on_fields(v1, &only2, tail2, span)?;
                self.set_row_var_checked(
                    v1,
                    RowVarState::LinkField(FieldRow::from_fields(only2, tail2)),
                    span,
                )?;
                Ok(())
            }
            (false, false) => {
                let Some(v1) = tail1 else {
                    return Err(missing_err(self, &only2, r1));
                };
                let Some(v2) = tail2 else {
                    return Err(missing_err(self, &only1, r2));
                };
                if let Some(name) = self.is_skolem_field(v1) {
                    let names: Vec<&str> = only2.keys().map(String::as_str).collect();
                    return Err(Syntax::error(
                        &format!(
                            "Cannot assume field(s) `{}` exist on abstract `{}`",
                            names.join(", "),
                            name
                        ),
                        span,
                    ));
                }
                if let Some(name) = self.is_skolem_field(v2) {
                    let names: Vec<&str> = only1.keys().map(String::as_str).collect();
                    return Err(Syntax::error(
                        &format!(
                            "Cannot assume field(s) `{}` exist on abstract `{}`",
                            names.join(", "),
                            name
                        ),
                        span,
                    ));
                }
                let lvl1 = self.row_level(v1);
                let lvl2 = self.row_level(v2);
                for ty in only2.values() {
                    self.occurs_row_in_ty(v1, lvl1, ty, span)?;
                }
                for ty in only1.values() {
                    self.occurs_row_in_ty(v2, lvl2, ty, span)?;
                }
                if v1 == v2 {
                    // Leijen Scoped Labels: `{ a: T1 | r } ~ { b: T2 | r }` splits `r` into `{ a: T1, b: T2 | r' }`.
                    let mut combined = only1;
                    for (k, v) in only2 {
                        combined.insert(k, v);
                    }
                    let fresh_id = RowVarId(self.arena.row_vars.len());
                    self.arena.row_vars.push(RowVarState::UnboundField {
                        level: lvl1,
                        homogeneous: None,
                        lacks: BTreeSet::new(),
                    });
                    self.enforce_lacks_on_fields(v1, &combined, Some(fresh_id), span)?;
                    self.enforce_homogeneous_on_fields(v1, &combined, Some(fresh_id), span)?;
                    self.set_row_var_checked(
                        v1,
                        RowVarState::LinkField(FieldRow::from_fields(combined, Some(fresh_id))),
                        span,
                    )?;
                    return Ok(());
                }
                let fresh_id = RowVarId(self.arena.row_vars.len());
                self.arena.row_vars.push(RowVarState::UnboundField {
                    level: lvl1.min(lvl2),
                    homogeneous: None,
                    lacks: BTreeSet::new(),
                });
                self.enforce_lacks_on_fields(v1, &only2, Some(fresh_id), span)?;
                self.enforce_lacks_on_fields(v2, &only1, Some(fresh_id), span)?;
                self.enforce_homogeneous_on_fields(v1, &only2, Some(fresh_id), span)?;
                self.enforce_homogeneous_on_fields(v2, &only1, Some(fresh_id), span)?;
                self.set_row_var_checked(
                    v1,
                    RowVarState::LinkField(FieldRow::from_fields(only2, Some(fresh_id))),
                    span,
                )?;
                self.set_row_var_checked(
                    v2,
                    RowVarState::LinkField(FieldRow::from_fields(only1, Some(fresh_id))),
                    span,
                )?;
                Ok(())
            }
        }
    }

    /// Extensible set-based effect row unification (Koka / Leijen style).
    pub(super) fn unify_effect_row(
        &mut self,
        r1: &EffectRow,
        r2: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags1, tail1) = self.flatten_effect_row(r1);
        let (tags2, tail2) = self.flatten_effect_row(r2);

        for t in &tags1 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }
        for t in &tags2 {
            self.charge_ty_str_unify_steps(&t.name, span)?;
        }

        let only1: BTreeSet<EffectTag> = tags1
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags2))
            .cloned()
            .collect();
        let only2: BTreeSet<EffectTag> = tags2
            .iter()
            .filter(|t| !t.is_subsumed_by(&tags1))
            .cloned()
            .collect();

        let eff_err = |missing: &BTreeSet<EffectTag>| -> Syntax {
            let names: Vec<&str> = missing.iter().map(|t| t.name.as_str()).collect();
            Syntax::error(
                &format!("Effect mismatch: unhandled effect(s) `<{}>`", names.join(", ")),
                span,
            )
        };

        match (only1.is_empty(), only2.is_empty()) {
            (true, true) => match (tail1, tail2) {
                (None, None) => Ok(()),
                (Some(v1), Some(v2)) if v1 == v2 => Ok(()),
                (Some(v1), Some(v2)) => {
                    let min_lvl = self.row_level(v1).min(self.row_level(v2));
                    self.set_row_var_checked(
                        v2,
                        RowVarState::UnboundEffect { level: min_lvl },
                        span,
                    )?;
                    self.set_row_var_checked(v1, RowVarState::LinkEffect(EffectRow::Var(v2)), span)?;
                    Ok(())
                }
                (Some(v), None) | (None, Some(v)) => {
                    self.set_row_var_checked(v, RowVarState::LinkEffect(EffectRow::Empty), span)?;
                    Ok(())
                }
            },
            (false, true) => {
                let Some(v2) = tail2 else {
                    return Err(eff_err(&only1));
                };
                if tail1 == Some(v2) {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                let lvl2 = self.row_level(v2);
                self.check_skolem_effect_tags(&only1, lvl2, span)?;
                if let Some(v1) = tail1 {
                    let min_lvl = self.row_level(v1).min(lvl2);
                    self.set_row_var_checked(
                        v1,
                        RowVarState::UnboundEffect { level: min_lvl },
                        span,
                    )?;
                }
                self.set_row_var_checked(
                    v2,
                    RowVarState::LinkEffect(EffectRow::from_tags(only1, tail1)),
                    span,
                )?;
                Ok(())
            }
            (true, false) => {
                let Some(v1) = tail1 else {
                    return Err(eff_err(&only2));
                };
                if tail2 == Some(v1) {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                let lvl1 = self.row_level(v1);
                self.check_skolem_effect_tags(&only2, lvl1, span)?;
                if let Some(v2) = tail2 {
                    let min_lvl = self.row_level(v2).min(lvl1);
                    self.set_row_var_checked(
                        v2,
                        RowVarState::UnboundEffect { level: min_lvl },
                        span,
                    )?;
                }
                self.set_row_var_checked(
                    v1,
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, tail2)),
                    span,
                )?;
                Ok(())
            }
            (false, false) => {
                let Some(v1) = tail1 else {
                    return Err(eff_err(&only2));
                };
                let Some(v2) = tail2 else {
                    return Err(eff_err(&only1));
                };
                if v1 == v2 {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                let lvl1 = self.row_level(v1);
                let lvl2 = self.row_level(v2);
                self.check_skolem_effect_tags(&only2, lvl1, span)?;
                self.check_skolem_effect_tags(&only1, lvl2, span)?;
                let fresh_id = RowVarId(self.arena.row_vars.len());
                let min_lvl = lvl1.min(lvl2);
                self.arena.row_vars
                    .push(RowVarState::UnboundEffect { level: min_lvl });
                self.set_row_var_checked(
                    v1,
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, Some(fresh_id))),
                    span,
                )?;
                self.set_row_var_checked(
                    v2,
                    RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                    span,
                )?;
                Ok(())
            }
        }
    }

    /// Constrains `eff_row` to include `tag` (if not already present).
    pub(super) fn add_effect_tag(
        &mut self,
        eff_row: &EffectRow,
        tag: EffectTag,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (tags, _) = self.flatten_effect_row(eff_row);
        if tag.is_subsumed_by(&tags) {
            return Ok(());
        }
        let tail = self.fresh_effect_row();
        let required = EffectRow::Extend {
            tag,
            tail: Box::new(tail),
        };
        self.unify_effect_row(eff_row, &required, span)
    }

}
