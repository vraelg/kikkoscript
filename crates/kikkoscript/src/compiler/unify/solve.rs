use crate::{
    common::{
        Span,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, SingletonTy, Ty, TyVarId,
        VarKind,
    },
    compat::*,
    compiler::syntax::Syntax,
};

use super::{RowVarState, TyVarState, TypeDef, Unifier, MAX_UNIFY_STEPS};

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
                    return Err(Syntax::error(
                        &format!(
                            "Type mismatch: expected {}-element tuple `{}`, found {}-element tuple `{}`",
                            xs.len(),
                            self.resolve_ty(&Ty::Tuple(xs)),
                            ys.len(),
                            self.resolve_ty(&Ty::Tuple(ys))
                        ),
                        span,
                    ));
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
            ) => {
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

            (Ty::Named(n, args), other) => {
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

            (other, Ty::Named(n, args)) => {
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
            ) => {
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
            ) if self.is_bare_label_ctor(&row) => {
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

            (Ty::Skolem(id1, _), Ty::Skolem(id2, _)) if id1 == id2 => Ok(()),

            (Ty::Never, Ty::Never) => Ok(()),
            (Ty::Singleton(s1), Ty::Singleton(s2)) if s1 == s2 => Ok(()),
            (Ty::Neg(a), Ty::Neg(b)) => self.unify(&a, &b, span),
            (Ty::Intersection(i1), Ty::Intersection(i2)) => {
                self.check_subtype(&Ty::Intersection(i1.clone()), &Ty::Intersection(i2.clone()), span)?;
                self.check_subtype(&Ty::Intersection(i2), &Ty::Intersection(i1), span)
            }

            (Ty::Union(u1), Ty::Union(u2)) => {
                for m in &u1 {
                    self.check_subtype(m, &Ty::Union(u2.clone()), span)?;
                }
                for m in &u2 {
                    self.check_subtype(m, &Ty::Union(u1.clone()), span)?;
                }
                Ok(())
            }

            (left, right) => Err(Syntax::error(
                &format!(
                    "Type mismatch: cannot unify `{}` with `{}`",
                    self.resolve_ty(&left),
                    self.resolve_ty(&right)
                ),
                span,
            )),
        }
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
        let Some(TypeDef::Adt(adt_def)) = self.lookup_canonical_type_def(adt_name).cloned() else {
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

        let (row_fields, row_tail) = self.flatten_field_row(variant_row);
        for ctor_name in adt_def.constructors.keys() {
            if !row_fields.contains_key(ctor_name) {
                return Err(Syntax::error(
                    &format!(
                        "Type mismatch: declared ADT `{}` defines constructor `{}`, which is absent in host variant `{}`",
                        self.resolve_ty(&Ty::Named(adt_name.to_string(), args.to_vec())),
                        ctor_name,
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

        for (ctor_name, payload_opt) in &adt_def.constructors {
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
                if let Some(TypeDef::Record(rdef)) = self.lookup_canonical_type_def(&rname).cloned()
                {
                    if !(rdef.is_opaque && rdef.sealed)
                        && rdef.contract.is_none()
                        && rdef.param_count == rargs.len()
                    {
                        let mut rec_fields = BTreeMap::new();
                        for (fname, fte) in &rdef.fields {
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
                if let Some(TypeDef::Record(rdef)) = self.lookup_canonical_type_def(&rname).cloned()
                {
                    if !rdef.is_opaque
                        && !rdef.sealed
                        && rdef.contract.is_none()
                        && rdef.param_count == rargs.len()
                    {
                        let mut host_fields = BTreeMap::new();
                        for (fname, fte) in &rdef.fields {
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
        let req = self.fresh_record_var(rc);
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
                match self.lookup_canonical_type_def(n).cloned() {
                    Some(TypeDef::Record(rdef)) => {
                        if rdef.is_opaque && rdef.sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot access fields of sealed opaque record `{}` outside its defining module",
                                    self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                                ),
                                span,
                            ));
                        }
                        if rdef.param_count != args.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` expects {} type argument(s), found {}",
                                    rdef.name,
                                    rdef.param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut rec_fields = BTreeMap::new();
                        for (fname, fte) in &rdef.fields {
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
                    Some(TypeDef::Alias { .. }) => {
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
                    Some(TypeDef::Contract {
                        base,
                        is_opaque,
                        sealed,
                        param_count,
                        ..
                    }) => {
                        if !(is_opaque && sealed) && param_count == args.len() {
                            let resolved_base =
                                self.resolve_portable_type_expr(&base, args, None, span)?;
                            return self.check_record_constraint_against(&resolved_base, rc, span);
                        }
                        Err(Syntax::error(
                            &format!(
                                "Cannot access fields of sealed opaque contract type `{}` outside its defining module",
                                self.resolve_ty(&Ty::Named(n.clone(), args.clone()))
                            ),
                            span,
                        ))
                    }
                    _ => {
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
        self.lower_ty_var_level(id, max_level);
        if self.effects.skolem_levels.is_empty() || self.record_constraint_of(id).is_none() {
            return Ok(());
        }
        let mut stack: Vec<Ty> = Vec::new();
        let mut visited = HashSet::new();
        visited.insert(id);
        if let Some(rc) = self.record_constraint_of(id).cloned() {
            stack.extend(rc.fields.into_values());
            if let Some(h) = rc.homogeneous {
                stack.push(h);
            }
        }
        while let Some(cur) = stack.pop() {
            match self.prune_ty(&cur) {
                Ty::Skolem(sk_id, sk_name) => {
                    if let Some(&sk_level) = self.effects.skolem_levels.get(&sk_id) {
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
                    if visited.insert(vid) {
                        if let Some(rc) = self.record_constraint_of(vid).cloned() {
                            stack.extend(rc.fields.into_values());
                            if let Some(h) = rc.homogeneous {
                                stack.push(h);
                            }
                        }
                    }
                }
                Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => stack.push(*e),
                Ty::Map(k, v) => {
                    stack.push(*k);
                    stack.push(*v);
                }
                Ty::Tuple(xs)
                | Ty::Named(_, xs)
                | Ty::Union(xs)
                | Ty::Intersection(xs) => stack.extend(xs),
                Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(*arg);
                    stack.push(*ret);
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let (fields, tail) = self.flatten_field_row(&row);
                    stack.extend(fields.into_values());
                    if let Some(rv) = tail {
                        if let Some(hom) = self.field_row_homogeneous(rv) {
                            stack.push(hom);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn bind_ty_var(&mut self, var: TyVarId, target: Ty, span: &Span) -> Result<(), Syntax> {
        let (var_level, var_kind, var_record) = match self.arena.ty_vars[var.0].clone() {
            TyVarState::Unbound {
                level,
                kind,
                record,
            } => (level, kind, record),
            TyVarState::Link(_) => unreachable!("prune_ty returned a linked var"),
        };

        if let Ty::Var(other) = target {
            if other == var {
                return Ok(());
            }
            let (other_level, other_kind, other_record) = match self.arena.ty_vars[other.0].clone()
            {
                TyVarState::Unbound {
                    level,
                    kind,
                    record,
                } => (level, kind, record),
                TyVarState::Link(_) => unreachable!(),
            };
            let Some(joined_kind) = var_kind.try_join(other_kind) else {
                return Err(Syntax::error(
                    "Type mismatch: cannot combine numeric constraint (`Int`, `Float`, or `Rat`) with sequence concatenation (`[a]` or `Bytes`)",
                    span,
                ));
            };
            let has_rec = var_record.is_some() || other_record.is_some();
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
            let min_level = var_level.min(other_level);
            let mut pending_unifies: Vec<(Ty, Ty)> = Vec::new();
            let merged_record = match (var_record, other_record) {
                (None, None) => None,
                (Some(rc), None) | (None, Some(rc)) => Some(rc),
                (Some(mut rc1), Some(rc2)) => {
                    for (k, t2) in rc2.fields {
                        if let Some(t1) = rc1.fields.get(&k) {
                            pending_unifies.push((t1.clone(), t2));
                        } else {
                            rc1.fields.insert(k, t2);
                        }
                    }
                    match (&rc1.homogeneous, rc2.homogeneous) {
                        (Some(h1), Some(h2)) => {
                            pending_unifies.push((h1.clone(), h2));
                        }
                        (None, Some(h2)) => {
                            rc1.homogeneous = Some(h2);
                        }
                        _ => {}
                    }
                    if let Some(ref hom) = rc1.homogeneous {
                        for fty in rc1.fields.values() {
                            pending_unifies.push((fty.clone(), hom.clone()));
                        }
                    }
                    Some(rc1)
                }
            };
            let has_merged = merged_record.is_some();
            self.set_ty_var(
                other,
                TyVarState::Unbound {
                    level: min_level,
                    kind: joined_kind,
                    record: merged_record,
                },
            );
            self.set_ty_var(var, TyVarState::Link(Ty::Var(other)));
            if has_merged {
                self.clamp_record_constraint_at(other, min_level);
                self.check_record_skolems_and_lower(other, min_level, span)?;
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
        if let Some(rc) = var_record {
            // Link `var -> target` BEFORE checking `rc` so F-bounded recursive
            // records (`record Node = { next :: Option Node }`) resolve `var`
            // inside `rc.fields` immediately without looping.
            self.set_ty_var(var, TyVarState::Link(target.clone()));
            return self.check_record_constraint_against(&target, &rc, span);
        }
        self.set_ty_var(var, TyVarState::Link(target));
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
                    self.set_ty_var(
                        id,
                        TyVarState::Unbound {
                            level,
                            kind: joined,
                            record,
                        },
                    );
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
            Ty::Named(ref n, ref args) => match self.lookup_canonical_type_def(n).cloned() {
                Some(super::TypeDef::Alias {
                    target,
                    is_opaque,
                    sealed,
                    ..
                }) => {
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
                Some(super::TypeDef::Contract { base, .. }) => {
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
                _ => Ok(()),
            },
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
        match self.prune_ty(ty) {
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
            Ty::Var(id) => {
                if id == target_var {
                    return Err(Syntax::error(
                        "Infinite type detected during unification (occurs check failed)",
                        span,
                    ));
                }
                self.check_record_skolems_and_lower(id, target_level, span)
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.occurs_and_adjust_ty(target_var, target_level, e, span)?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.occurs_and_adjust_ty(target_var, target_level, &elem, span)
            }
            Ty::Map(k, v) => {
                self.occurs_and_adjust_ty(target_var, target_level, &k, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &v, span)
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_and_adjust_ty(target_var, target_level, &arg, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &ret, span)?;
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    self.lower_row_var_level(rv, target_level);
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.occurs_and_adjust_ty(target_var, target_level, v, span)?;
                }
                if let Some(rv) = tail {
                    self.lower_row_var_level(rv, target_level);
                    let hom_ty = self.field_row_homogeneous(rv);
                    if let Some(elem_ty) = hom_ty {
                        self.occurs_and_adjust_ty(target_var, target_level, &elem_ty, span)?;
                    }
                }
                Ok(())
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.occurs_and_adjust_ty(target_var, target_level, a, span)?;
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.occurs_and_adjust_ty(target_var, target_level, &arg, span)?;
                self.occurs_and_adjust_ty(target_var, target_level, &ret, span)
            }
            Ty::Skolem(sk_id, sk_name) => {
                if let Some(&sk_level) = self.effects.skolem_levels.get(&sk_id) {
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
            Ty::Never | Ty::Singleton(_) => Ok(()),
            Ty::Neg(inner) => {
                self.occurs_and_adjust_ty(target_var, target_level, &inner, span)
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in &members {
                    self.occurs_and_adjust_ty(target_var, target_level, m, span)?;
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
        self.occurs_row_in_ty_inner(target_row, target_level, ty, &mut visited_ty, span)
    }

    fn occurs_row_in_ty_inner(
        &mut self,
        target_row: RowVarId,
        target_level: usize,
        ty: &Ty,
        visited_ty: &mut HashSet<TyVarId>,
        span: &Span,
    ) -> Result<(), Syntax> {
        match self.prune_ty(ty) {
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
                if let Some(&sk_level) = self.effects.skolem_levels.get(&sk_id) {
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
            Ty::Neg(inner) => {
                self.occurs_row_in_ty_inner(target_row, target_level, &inner, visited_ty, span)
            }
            Ty::Var(id) => {
                self.check_record_skolems_and_lower(id, target_level, span)?;
                if visited_ty.insert(id) {
                    if let Some(rc) = self.record_constraint_of(id).cloned() {
                        for fty in rc.fields.values() {
                            self.occurs_row_in_ty_inner(
                                target_row,
                                target_level,
                                fty,
                                visited_ty,
                                span,
                            )?;
                        }
                        if let Some(ref hom) = rc.homogeneous {
                            self.occurs_row_in_ty_inner(
                                target_row,
                                target_level,
                                hom,
                                visited_ty,
                                span,
                            )?;
                        }
                    }
                }
                Ok(())
            }
            Ty::Tuple(elems) => {
                for e in &elems {
                    self.occurs_row_in_ty_inner(target_row, target_level, e, visited_ty, span)?;
                }
                Ok(())
            }
            Ty::List(elem) | Ty::Set(elem) => {
                self.occurs_row_in_ty_inner(target_row, target_level, &elem, visited_ty, span)
            }
            Ty::Map(k, v) => {
                self.occurs_row_in_ty_inner(target_row, target_level, &k, visited_ty, span)?;
                self.occurs_row_in_ty_inner(target_row, target_level, &v, visited_ty, span)
            }
            Ty::Function { arg, ret, effect } => {
                self.occurs_row_in_ty_inner(target_row, target_level, &arg, visited_ty, span)?;
                self.occurs_row_in_ty_inner(target_row, target_level, &ret, visited_ty, span)?;
                let (_, tail) = self.flatten_effect_row(&effect);
                if let Some(rv) = tail {
                    if rv == target_row {
                        return Err(Syntax::error(
                            "Infinite effect row cycle detected during unification",
                            span,
                        ));
                    }
                    self.lower_row_var_level(rv, target_level);
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, tail) = self.flatten_field_row(&row);
                if let Some(rv) = tail {
                    if rv == target_row {
                        return Err(Syntax::error(
                            "Infinite row type cycle detected during unification",
                            span,
                        ));
                    }
                    self.lower_row_var_level(rv, target_level);
                    let hom_ty = self.field_row_homogeneous(rv);
                    if let Some(elem_ty) = hom_ty {
                        self.occurs_row_in_ty_inner(
                            target_row,
                            target_level,
                            &elem_ty,
                            visited_ty,
                            span,
                        )?;
                    }
                }
                for v in fields.values() {
                    self.occurs_row_in_ty_inner(target_row, target_level, v, visited_ty, span)?;
                }
                Ok(())
            }
            Ty::Named(_, args) => {
                for a in &args {
                    self.occurs_row_in_ty_inner(target_row, target_level, a, visited_ty, span)?;
                }
                Ok(())
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.occurs_row_in_ty_inner(target_row, target_level, &arg, visited_ty, span)?;
                self.occurs_row_in_ty_inner(target_row, target_level, &ret, visited_ty, span)
            }
            Ty::Union(members) | Ty::Intersection(members) => {
                for m in &members {
                    self.occurs_row_in_ty_inner(target_row, target_level, m, visited_ty, span)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(super) fn row_level(&self, rv: RowVarId) -> usize {
        match self.arena.row_vars[rv.0] {
            RowVarState::UnboundField { level, .. } | RowVarState::UnboundEffect { level } => level,
            RowVarState::SkolemField { .. } => 0,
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
                self.set_row_var(
                    rv,
                    RowVarState::UnboundField {
                        level,
                        homogeneous,
                        lacks,
                    },
                );
                Ok(())
            }
            RowVarState::SkolemField { name } => {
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
                        self.set_row_var(
                            rv,
                            RowVarState::UnboundField {
                                level,
                                homogeneous: Some(elem_ty),
                                lacks,
                            },
                        );
                    } else {
                        self.unify(&existing, &elem_ty, span)?;
                    }
                } else {
                    self.set_row_var(
                        rv,
                        RowVarState::UnboundField {
                            level,
                            homogeneous: Some(elem_ty),
                            lacks,
                        },
                    );
                }
                Ok(())
            }
            RowVarState::SkolemField { name } => Err(Syntax::error(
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
    pub(super) fn unify_field_row(
        &mut self,
        r1: &FieldRow,
        r2: &FieldRow,
        is_variant: bool,
        span: &Span,
    ) -> Result<(), Syntax> {
        let (fields1, tail1) = self.flatten_field_row(r1);
        let (fields2, tail2) = self.flatten_field_row(r2);

        // 1. Unify all shared labels.
        for (k, ty1) in &fields1 {
            if let Some(ty2) = fields2.get(k) {
                self.unify(ty1, ty2, span)?;
            }
        }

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
                        (Some(_), None) => {
                            if let Some(hom2) = self.field_row_homogeneous(v2) {
                                self.attach_homogeneous(v1, hom2, span)?;
                            }
                            let lacks2 = self.field_row_lacks(v2);
                            self.attach_lacks(v1, &lacks2, span)?;
                            self.set_row_var(v2, RowVarState::LinkField(FieldRow::Var(v1)));
                            Ok(())
                        }
                        (None, Some(_)) => {
                            if let Some(hom1) = self.field_row_homogeneous(v1) {
                                self.attach_homogeneous(v2, hom1, span)?;
                            }
                            let lacks1 = self.field_row_lacks(v1);
                            self.attach_lacks(v2, &lacks1, span)?;
                            self.set_row_var(v1, RowVarState::LinkField(FieldRow::Var(v2)));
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
                            self.set_row_var(
                                v2,
                                RowVarState::UnboundField {
                                    level: min_lvl,
                                    homogeneous: merged_hom,
                                    lacks: merged_lacks,
                                },
                            );
                            self.set_row_var(v1, RowVarState::LinkField(FieldRow::Var(v2)));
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
                    self.set_row_var(v, RowVarState::LinkField(FieldRow::Empty));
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
                    self.set_row_var(
                        v2,
                        RowVarState::LinkField(FieldRow::from_fields(only1, Some(fresh_id))),
                    );
                    return Ok(());
                }
                if let Some(v1) = tail1 {
                    self.lower_row_var_level(v1, lvl2);
                    if let Some(hom) = self.field_row_homogeneous(v1) {
                        self.occurs_row_in_ty(v2, lvl2, &hom, span)?;
                    }
                }
                self.enforce_lacks_on_fields(v2, &only1, tail1, span)?;
                self.enforce_homogeneous_on_fields(v2, &only1, tail1, span)?;
                self.set_row_var(v2, RowVarState::LinkField(FieldRow::from_fields(only1, tail1)));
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
                    self.set_row_var(
                        v1,
                        RowVarState::LinkField(FieldRow::from_fields(only2, Some(fresh_id))),
                    );
                    return Ok(());
                }
                if let Some(v2) = tail2 {
                    self.lower_row_var_level(v2, lvl1);
                    if let Some(hom) = self.field_row_homogeneous(v2) {
                        self.occurs_row_in_ty(v1, lvl1, &hom, span)?;
                    }
                }
                self.enforce_lacks_on_fields(v1, &only2, tail2, span)?;
                self.enforce_homogeneous_on_fields(v1, &only2, tail2, span)?;
                self.set_row_var(v1, RowVarState::LinkField(FieldRow::from_fields(only2, tail2)));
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
                    self.set_row_var(
                        v1,
                        RowVarState::LinkField(FieldRow::from_fields(combined, Some(fresh_id))),
                    );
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
                self.set_row_var(
                    v1,
                    RowVarState::LinkField(FieldRow::from_fields(only2, Some(fresh_id))),
                );
                self.set_row_var(
                    v2,
                    RowVarState::LinkField(FieldRow::from_fields(only1, Some(fresh_id))),
                );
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
                    self.set_row_var(v2, RowVarState::UnboundEffect { level: min_lvl });
                    self.set_row_var(v1, RowVarState::LinkEffect(EffectRow::Var(v2)));
                    Ok(())
                }
                (Some(v), None) | (None, Some(v)) => {
                    self.set_row_var(v, RowVarState::LinkEffect(EffectRow::Empty));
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
                if let Some(v1) = tail1 {
                    let min_lvl = self.row_level(v1).min(self.row_level(v2));
                    self.set_row_var(v1, RowVarState::UnboundEffect { level: min_lvl });
                }
                self.set_row_var(v2, RowVarState::LinkEffect(EffectRow::from_tags(only1, tail1)));
                Ok(())
            }
            (true, false) => {
                let Some(v1) = tail1 else {
                    return Err(eff_err(&only2));
                };
                if tail2 == Some(v1) {
                    return Err(Syntax::error("Infinite effect row cycle detected", span));
                }
                if let Some(v2) = tail2 {
                    let min_lvl = self.row_level(v2).min(self.row_level(v1));
                    self.set_row_var(v2, RowVarState::UnboundEffect { level: min_lvl });
                }
                self.set_row_var(v1, RowVarState::LinkEffect(EffectRow::from_tags(only2, tail2)));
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
                let fresh_id = RowVarId(self.arena.row_vars.len());
                let min_lvl = self.row_level(v1).min(self.row_level(v2));
                self.arena.row_vars
                    .push(RowVarState::UnboundEffect { level: min_lvl });
                self.set_row_var(
                    v1,
                    RowVarState::LinkEffect(EffectRow::from_tags(only2, Some(fresh_id))),
                );
                self.set_row_var(
                    v2,
                    RowVarState::LinkEffect(EffectRow::from_tags(only1, Some(fresh_id))),
                );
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
