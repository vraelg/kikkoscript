use crate::{
    common::{
        span::{Span, Spanned},
        ty::{EffectRow, EffectTag, FieldRow, Scheme, Ty, VarKind},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, TypeDecl, TypeDeclBody, TypeEffectTail, TypeExpr, SST},
    },
};

use super::{AdtDef, ContractKind, DictAccess, TypeDef, Unifier};

impl Unifier {
    /// Lowers a surface [`TypeExpr`] annotation into a unification [`Ty`],
    /// sharing lowercase type variables (`a`, `b`) within the current lexical
    /// annotation scope.
    pub(super) fn resolve_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<Ty, Syntax> {
        if self.resolve_type_budget == 0 {
            return Err(Syntax::error(
                "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                &te.span,
            ));
        }
        self.resolve_type_budget -= 1;
        match &te.item {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::Int => Ok(Ty::Int),
            TypeExpr::Float => Ok(Ty::Float),
            TypeExpr::Bool => Ok(Ty::Bool),
            TypeExpr::String => Ok(Ty::String),
            TypeExpr::Never => Ok(Ty::Never),
            TypeExpr::LitBool(b) => Ok(Ty::singleton_bool(*b)),
            TypeExpr::LitInt(n) => Ok(Ty::singleton_int(*n)),
            TypeExpr::LitString(s) => Ok(Ty::singleton_str(s.clone())),
            TypeExpr::LitKeyword(k) => Ok(Ty::singleton_keyword(k.clone())),
            TypeExpr::Neg(inner) => Ok(Ty::neg(self.resolve_type_expr(inner)?)),
            TypeExpr::Wildcard => Ok(self.fresh_ty_var(VarKind::Any)),
            TypeExpr::Var(sym) => {
                if let Some(scope) = self.ann_var_scopes.last() {
                    if let Some(ty) = scope.get(sym) {
                        return Ok(ty.clone());
                    }
                }
                let fresh = self.fresh_ty_var(VarKind::Any);
                if let Some(scope) = self.ann_var_scopes.last_mut() {
                    scope.insert(*sym, fresh.clone());
                }
                Ok(fresh)
            }
            TypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(self.resolve_type_expr(elem)?);
                }
                Ok(Ty::Tuple(out))
            }
            TypeExpr::List(inner) => Ok(Ty::List(Box::new(self.resolve_type_expr(inner)?))),
            TypeExpr::Record { fields, open } => {
                let mut map = BTreeMap::new();
                for (name, fty) in fields {
                    map.insert(name.clone(), self.resolve_type_expr(fty)?);
                }
                let tail = if *open {
                    Some(self.fresh_field_row_var())
                } else {
                    None
                };
                Ok(Ty::Record(FieldRow::from_fields(map, tail)))
            }
            TypeExpr::Function { arg, ret, effects } => {
                let arg_ty = self.resolve_type_expr(arg)?;
                let ret_ty = self.resolve_type_expr(ret)?;
                let eff_row = match effects {
                    // Design 3: annotated function arrows `A -> B` with no `can`
                    // clause are strictly pure (`EffectRow::Empty`). Unannotated
                    // functions remain freely inferred and effect-polymorphic.
                    None => EffectRow::Empty,
                    Some(eff_spec) => {
                        let tags = self.resolve_effect_tag_names(&eff_spec.tags, &te.span)?;
                        let tail = match eff_spec.tail {
                            TypeEffectTail::Closed => None,
                            TypeEffectTail::OpenVar(sym) => {
                                if let Some(existing) = self
                                    .ann_eff_scopes
                                    .last()
                                    .and_then(|scope| scope.get(&sym).copied())
                                {
                                    Some(existing)
                                } else {
                                    let fresh = self.fresh_effect_row_var();
                                    if let Some(scope) = self.ann_eff_scopes.last_mut() {
                                        scope.insert(sym, fresh);
                                    }
                                    Some(fresh)
                                }
                            }
                        };
                        EffectRow::from_tags(tags, tail)
                    }
                };
                Ok(Ty::Function {
                    arg: Box::new(arg_ty),
                    ret: Box::new(ret_ty),
                    effect: eff_row,
                })
            }
            TypeExpr::Named(name, args) if name == "Rat" && args.is_empty() => Ok(Ty::Rat),
            TypeExpr::Named(name, args) if name == "Keyword" && args.is_empty() => Ok(Ty::Keyword),
            TypeExpr::Named(name, args) if name == "Bytes" && args.is_empty() => Ok(Ty::Bytes),
            TypeExpr::Named(name, args) if name == "F64Array" && args.is_empty() => {
                Ok(Ty::FloatArray)
            }
            TypeExpr::Named(name, args) if name == "Regex" && args.is_empty() => Ok(Ty::Regex),
            TypeExpr::Named(name, args) if name == "UserData" && args.is_empty() => {
                Ok(Ty::Named(String::from("UserData"), Vec::new()))
            }
            TypeExpr::Named(name, args) if name == "Map" => {
                if args.len() != 2 {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `Map` expects 2 type arguments (`Map k v`), found {}",
                            args.len()
                        ),
                        &te.span,
                    ));
                }
                let k = self.resolve_type_expr(&args[0])?;
                let v = self.resolve_type_expr(&args[1])?;
                Ok(Ty::Map(Box::new(k), Box::new(v)))
            }
            TypeExpr::Named(name, args) if name == "Set" => {
                if args.len() != 1 {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `Set` expects 1 type argument (`Set a`), found {}",
                            args.len()
                        ),
                        &te.span,
                    ));
                }
                let e = self.resolve_type_expr(&args[0])?;
                Ok(Ty::Set(Box::new(e)))
            }
            TypeExpr::Named(name, args) => {
                let def = self.type_defs.get(name).cloned().ok_or_else(|| {
                    Syntax::error(
                        &format!(
                            "Unknown type `{}` (built-in types are Int, Float, Bool, String, Keyword, (), [T], (A, B), {{ k :: T }}, A -> B, or declare `type {} = ...` / `record {} = {{ ... }}`)",
                            name, name, name
                        ),
                        &te.span,
                    )
                })?;
                match def {
                    TypeDef::Adt(adt) => {
                        if args.len() != adt.params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` expects {} type argument(s), found {}",
                                    name,
                                    adt.params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        Ok(Ty::Named(name.clone(), resolved))
                    }
                    TypeDef::Record(rec) => {
                        if args.len() != rec.params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` expects {} type argument(s), found {}",
                                    name,
                                    rec.params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        if rec.is_opaque {
                            return Ok(Ty::Named(name.clone(), resolved));
                        }
                        if self.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic record type `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    name, name
                                ),
                                &te.span,
                            ));
                        }
                        let mut scope = HashMap::new();
                        for (param, ty) in rec.params.iter().zip(resolved.into_iter()) {
                            scope.insert(*param, ty);
                        }
                        self.alias_depth += 1;
                        self.push_ann_scope(scope);
                        let res = (|| -> Result<Ty, Syntax> {
                            let mut map = BTreeMap::new();
                            for (fname, fte) in &rec.fields {
                                map.insert(fname.clone(), self.resolve_type_expr(fte)?);
                            }
                            Ok(Ty::Record(FieldRow::from_fields(map, None)))
                        })();
                        self.pop_ann_scope();
                        self.alias_depth -= 1;
                        res
                    }
                    TypeDef::Alias {
                        params,
                        target,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Type alias `{}` expects {} type argument(s), found {}",
                                    name,
                                    params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        if is_opaque {
                            return Ok(Ty::Named(name.clone(), resolved));
                        }
                        if self.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    name, name
                                ),
                                &te.span,
                            ));
                        }
                        let mut scope = HashMap::new();
                        for (param, ty) in params.iter().zip(resolved.into_iter()) {
                            scope.insert(*param, ty);
                        }
                        self.alias_depth += 1;
                        self.push_ann_scope(scope);
                        let res = self.resolve_type_expr(&target);
                        self.pop_ann_scope();
                        self.alias_depth -= 1;
                        res
                    }
                    TypeDef::Contract {
                        params,
                        base,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != params.len() {
                            return Err(Syntax::error(
                                &format!(
                                    "Contract type `{}` expects {} type argument(s), found {}",
                                    name,
                                    params.len(),
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        if is_opaque {
                            return Ok(Ty::Named(name.clone(), resolved));
                        }
                        if self.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!("Cyclic contract type `{}` detected", name),
                                &te.span,
                            ));
                        }
                        let mut scope = HashMap::new();
                        for (param, ty) in params.iter().zip(resolved.into_iter()) {
                            scope.insert(*param, ty);
                        }
                        self.alias_depth += 1;
                        self.push_ann_scope(scope);
                        let res = self.resolve_type_expr(&base);
                        self.pop_ann_scope();
                        self.alias_depth -= 1;
                        res
                    }
                }
            }
            TypeExpr::Union(members) => {
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_type_expr(m)?);
                }
                Ok(Ty::union(resolved))
            }
            TypeExpr::Intersection(members) => {
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_type_expr(m)?);
                }
                Ok(Ty::intersection(resolved))
            }
            TypeExpr::Constrained { constraints, ty } => {
                for c in constraints {
                    let Some(tdef) = self.trait_defs.get(&c.trait_name).cloned() else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            &c.span,
                        ));
                    };
                    if c.type_vars.len() != tdef.params.len() {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                tdef.params.len(),
                                c.type_vars.len()
                            ),
                            &c.span,
                        ));
                    }
                    for &tv in &c.type_vars {
                        let _ = self.resolve_type_expr(&Spanned::new(
                            TypeExpr::Var(tv),
                            c.span.clone(),
                        ))?;
                    }
                }
                self.resolve_type_expr(ty)
            }
        }
    }

    /// If `name` is an unsealed `opaque type` alias or contract (i.e. we are
    /// currently inside its defining module), resolves and returns its
    /// underlying representation type. Returns `None` once sealed outside `mod`.
    pub(super) fn unseal_opaque_alias_ty(&mut self, name: &str, args: &[Ty]) -> Option<Ty> {
        let def = self.type_defs.get(name)?.clone();
        match def {
            TypeDef::Record(rec) if rec.is_opaque && !rec.sealed => {
                if rec.params.len() != args.len() || self.alias_depth >= 32 {
                    return None;
                }
                let mut scope = HashMap::new();
                for (p, a) in rec.params.iter().zip(args.iter()) {
                    scope.insert(*p, a.clone());
                }
                self.alias_depth += 1;
                self.push_ann_scope(scope);
                let res = (|| -> Result<Ty, Syntax> {
                    let mut map = BTreeMap::new();
                    for (fname, fte) in &rec.fields {
                        map.insert(fname.clone(), self.resolve_type_expr(fte)?);
                    }
                    Ok(Ty::Record(FieldRow::from_fields(map, None)))
                })()
                .ok();
                self.pop_ann_scope();
                self.alias_depth -= 1;
                return res;
            }
            _ => {}
        }
        let (params, target) = match def {
            TypeDef::Alias {
                params,
                target,
                is_opaque: true,
                sealed: false,
            } => (params, target),
            TypeDef::Contract {
                params,
                base,
                is_opaque: true,
                sealed: false,
                ..
            } => (params, base),
            _ => return None,
        };
        if params.len() != args.len() || self.alias_depth >= 32 {
            return None;
        }
        let mut scope = HashMap::new();
        for (p, a) in params.iter().zip(args.iter()) {
            scope.insert(*p, a.clone());
        }
        self.alias_depth += 1;
        self.push_ann_scope(scope);
        let res = self.resolve_type_expr(&target).ok();
        self.pop_ann_scope();
        self.alias_depth -= 1;
        res
    }

    /// Returns `true` if `name` is an unsealed opaque alias/contract whose
    /// underlying type expression contains a union or closed effect row.
    pub(super) fn is_unsealed_bidirectional_opaque(&self, name: &str) -> bool {
        fn te_needs_bidir(te: &TypeExpr) -> bool {
            match te {
                TypeExpr::Union(_)
                | TypeExpr::Intersection(_)
                | TypeExpr::Neg(_)
                | TypeExpr::Never
                | TypeExpr::LitBool(_)
                | TypeExpr::LitInt(_)
                | TypeExpr::LitString(_)
                | TypeExpr::LitKeyword(_) => true,
                TypeExpr::Function { arg, ret, effects } => {
                    matches!(
                        effects,
                        Some(spec) if matches!(spec.tail, TypeEffectTail::Closed)
                    ) || te_needs_bidir(&arg.item)
                        || te_needs_bidir(&ret.item)
                }
                TypeExpr::Tuple(xs) => xs.iter().any(|x| te_needs_bidir(&x.item)),
                TypeExpr::List(inner) => te_needs_bidir(&inner.item),
                TypeExpr::Record { fields, .. } => {
                    fields.iter().any(|(_, f)| te_needs_bidir(&f.item))
                }
                TypeExpr::Named(_, args) => args.iter().any(|a| te_needs_bidir(&a.item)),
                TypeExpr::Constrained { ty, .. } => te_needs_bidir(&ty.item),
                _ => false,
            }
        }
        match self.type_defs.get(name) {
            Some(TypeDef::Alias {
                target,
                is_opaque: true,
                sealed: false,
                ..
            }) => te_needs_bidir(&target.item),
            Some(TypeDef::Contract {
                base,
                is_opaque: true,
                sealed: false,
                ..
            }) => te_needs_bidir(&base.item),
            Some(TypeDef::Record(rec)) if rec.is_opaque && !rec.sealed => {
                rec.fields.iter().any(|(_, f)| te_needs_bidir(&f.item))
            }
            _ => false,
        }
    }

    /// Collects the ordered boundary contract chain (outermost-base first) for
    /// a surface [`TypeExpr`], chasing transparent aliases and chained contracts.
    ///
    /// When `check_opaque` is `true` (value introduction: ascription, binding,
    /// return, or ADT constructor), unsealed `opaque` contracts inside their
    /// defining module are enforced. When `check_opaque` is `false` (parameter
    /// consumption), `opaque` contracts are skipped so consumers of already-
    /// validated opaque types remain pure `/ {}`.
    pub(super) fn contract_chain_for_type_expr(
        &self,
        te: &TypeExpr,
        check_opaque: bool,
    ) -> Vec<(String, DictAccess)> {
        fn go(
            u: &Unifier,
            te: &TypeExpr,
            check_opaque: bool,
            depth: usize,
            out: &mut Vec<(String, DictAccess)>,
        ) {
            if depth >= 8 {
                return;
            }
            match te {
                TypeExpr::Constrained { ty, .. } => go(u, &ty.item, check_opaque, depth + 1, out),
                TypeExpr::Named(name, _) => match u.type_defs.get(name) {
                    Some(TypeDef::Alias {
                        is_opaque: false,
                        target,
                        ..
                    }) => go(u, &target.item, check_opaque, depth + 1, out),
                    Some(TypeDef::Contract {
                        base,
                        is_opaque,
                        sealed,
                        check_access,
                        ..
                    }) => {
                        if *is_opaque && (!check_opaque || *sealed) {
                            return;
                        }
                        go(u, &base.item, check_opaque, depth + 1, out);
                        if !out.iter().any(|(n, _)| n == name) {
                            out.push((name.clone(), check_access.clone()));
                        }
                    }
                    Some(TypeDef::Record(rec)) => {
                        if let Some((ref check_access, _)) = rec.contract {
                            if rec.is_opaque && (!check_opaque || rec.sealed) {
                                return;
                            }
                            if !out.iter().any(|(n, _)| n == name) {
                                out.push((name.clone(), check_access.clone()));
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        let mut out = Vec::new();
        go(self, te, check_opaque, 0, &mut out);
        out
    }

    /// Returns the raw payload [`TypeExpr`] of a declared ADT constructor, if
    /// `tag` belongs to an in-scope ADT and takes a payload.
    pub(super) fn adt_ctor_payload_type_expr(&self, tag: &str) -> Option<Spanned<TypeExpr>> {
        let adt_name = self.ctor_to_adt.get(tag)?;
        match self.type_defs.get(adt_name) {
            Some(TypeDef::Adt(adt)) => adt.constructors.get(tag).cloned().flatten(),
            _ => None,
        }
    }

    pub(super) fn register_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if matches!(
            td.name.as_str(),
            "Int" | "Float" | "Rat" | "Bool" | "String" | "Keyword" | "Bytes" | "F64Array" | "Regex" | "UserData" | "Map" | "Set"
        ) {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in primitive type `{}`", td.name),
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
                        constructors,
                        ctor_order,
                        is_opaque: td.is_opaque,
                        sealed: false,
                    }),
                );
            }
            TypeDeclBody::Alias(target) => {
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Alias {
                        params: td.params.clone(),
                        target: target.clone(),
                        is_opaque: td.is_opaque,
                        sealed: false,
                    },
                );
            }
            TypeDeclBody::Contract {
                base,
                check_sym,
                check_field_name,
                ..
            } => {
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Contract {
                        params: td.params.clone(),
                        base: base.clone(),
                        is_opaque: td.is_opaque,
                        sealed: false,
                        check_access: DictAccess::Local(*check_sym),
                        check_field_name: check_field_name.clone(),
                        kind: ContractKind::Fn,
                    },
                );
            }
            TypeDeclBody::Record { fields, contract } => {
                self.type_defs.insert(
                    td.name.clone(),
                    TypeDef::Record(super::RecordDef {
                        name: td.name.clone(),
                        params: td.params.clone(),
                        fields: fields.clone(),
                        is_opaque: td.is_opaque,
                        sealed: false,
                        contract: contract.as_ref().map(|c| {
                            (DictAccess::Local(c.check_sym), c.check_field_name.clone())
                        }),
                    }),
                );
            }
        }
        Ok(())
    }

    pub(super) fn validate_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        _span: &Span,
    ) -> Result<(), Syntax> {
        let mut scope = HashMap::new();
        for &p in &td.params {
            scope.insert(p, self.fresh_ty_var(VarKind::Any));
        }
        self.push_ann_scope(scope);
        let res = match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut out = Ok(());
                for v in variants {
                    if let Some(payload_te) = &v.payload {
                        if let Err(err) = self.resolve_type_expr(payload_te) {
                            out = Err(err);
                            break;
                        }
                    }
                }
                out
            }
            TypeDeclBody::Alias(target) => self.resolve_type_expr(target).map(|_| ()),
            TypeDeclBody::Contract { base, .. } => self.resolve_type_expr(base).map(|_| ()),
            TypeDeclBody::Record { fields, .. } => {
                let mut out = Ok(());
                for (_, fte) in fields {
                    if let Err(err) = self.resolve_type_expr(fte) {
                        out = Err(err);
                        break;
                    }
                }
                out
            }
        };
        self.pop_ann_scope();
        res
    }

    pub(super) fn resolve_effect_tag_names(
        &self,
        names: &[String],
        span: &Span,
    ) -> Result<BTreeSet<EffectTag>, Syntax> {
        let mut tags = BTreeSet::new();
        for name in names {
            if let Some(label) = name.strip_prefix("raise ") {
                tags.insert(EffectTag::condition_named(label));
            } else if let Some(label) = name.strip_prefix("warn ") {
                tags.insert(EffectTag::warning_named(label));
            } else {
                match name.as_str() {
                    "Condition" => {
                        tags.insert(EffectTag::condition());
                    }
                    "Warning" => {
                        tags.insert(EffectTag::warning());
                    }
                    other => {
                        if let Some(tag) = self.effect_tags_by_name.get(other) {
                            tags.insert(tag.clone());
                        } else if let Some(expanded) = self.effect_aliases.get(other) {
                            for t in expanded {
                                tags.insert(t.clone());
                            }
                        } else {
                            return Err(Syntax::error(
                                &format!(
                                    "Unknown effect or effect alias `{}` in type annotation (declare `effect {}` first)",
                                    other, other
                                ),
                                span,
                            ));
                        }
                    }
                }
            }
        }
        Ok(tags)
    }

    pub(super) fn register_effect_alias(
        &mut self,
        name: &str,
        row: &crate::construct::tree::TypeEffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        if row.tags.iter().any(|t| t == name) {
            return Err(Syntax::error(
                &format!("Cyclic effect alias `{}` cannot reference itself", name),
                span,
            ));
        }
        let expanded: Vec<EffectTag> = self
            .resolve_effect_tag_names(&row.tags, span)?
            .into_iter()
            .collect();
        self.effect_aliases.insert(name.to_string(), expanded);
        Ok(())
    }

    /// Rejects any generative `effect` owned by a non-root local block scope
    /// that escapes in `eff`, in a returned value/closure type `result_ty`, or
    /// through a captured outer `mut` binding without its `Ty::EffectHandle`
    /// escaping alongside it (preventing uncatchable closure-private aborts).
    /// Any local effect whose handle IS returned transfers ownership up to the
    /// enclosing block scope so dropping the handle later is still caught.
    pub(super) fn check_no_escaping_local_effects(
        &mut self,
        local_tags: Vec<EffectTag>,
        result_ty: &Ty,
        eff: &EffectRow,
        pre_mut_syms: &[UniqueSymbol],
        span: &Span,
    ) -> Result<(), Syntax> {
        if local_tags.is_empty() {
            return Ok(());
        }
        let mut returned_handles: HashSet<u64> = HashSet::new();
        let mut escaping_tags: Vec<EffectTag> = Vec::new();
        let (eff_tags, _) = self.flatten_effect_row(eff);
        escaping_tags.extend(eff_tags);
        self.collect_effect_handles_and_fn_tags(
            result_ty,
            &mut returned_handles,
            &mut escaping_tags,
            0,
        );
        let mut dummy_handles: HashSet<u64> = HashSet::new();
        for sym in pre_mut_syms {
            if let Some(sch) = self.env.get(sym) {
                self.collect_effect_handles_and_fn_tags(
                    &sch.ty,
                    &mut dummy_handles,
                    &mut escaping_tags,
                    0,
                );
            }
        }
        for tag in local_tags {
            if returned_handles.contains(&tag.id) {
                if let Some(parent) = self.effect_scope_stack.last_mut() {
                    parent.push(tag);
                }
            } else if escaping_tags.iter().any(|t| t.id == tag.id) {
                return Err(Syntax::error(
                    &format!(
                        "Local effect `{}` escapes its declaring scope without its handle and can never be handled by callers; handle it inside this scope, return its handle, or declare it at top level",
                        tag.name
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    fn collect_effect_handles_and_fn_tags(
        &self,
        ty: &Ty,
        handles: &mut HashSet<u64>,
        fn_tags: &mut Vec<EffectTag>,
        depth: usize,
    ) {
        if depth > 64 {
            return;
        }
        match self.prune_ty(ty) {
            Ty::EffectHandle { tag, arg, ret } => {
                handles.insert(tag.id);
                self.collect_effect_handles_and_fn_tags(&arg, handles, fn_tags, depth + 1);
                self.collect_effect_handles_and_fn_tags(&ret, handles, fn_tags, depth + 1);
            }
            Ty::Function { arg, ret, effect } => {
                let (tags, _) = self.flatten_effect_row(&effect);
                fn_tags.extend(tags);
                self.collect_effect_handles_and_fn_tags(&arg, handles, fn_tags, depth + 1);
                self.collect_effect_handles_and_fn_tags(&ret, handles, fn_tags, depth + 1);
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                for x in &xs {
                    self.collect_effect_handles_and_fn_tags(x, handles, fn_tags, depth + 1);
                }
            }
            Ty::List(x) | Ty::Set(x) | Ty::Neg(x) => {
                self.collect_effect_handles_and_fn_tags(&x, handles, fn_tags, depth + 1);
            }
            Ty::Map(k, v) => {
                self.collect_effect_handles_and_fn_tags(&k, handles, fn_tags, depth + 1);
                self.collect_effect_handles_and_fn_tags(&v, handles, fn_tags, depth + 1);
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let (fields, _) = self.flatten_field_row(&row);
                for v in fields.values() {
                    self.collect_effect_handles_and_fn_tags(v, handles, fn_tags, depth + 1);
                }
            }
            _ => {}
        }
    }

    /// Type-checks the `where` predicate (or `rx{...}` regex) of a boundary
    /// contract declaration and records its [`ContractKind`] in [`TraitPlan`].
    pub(super) fn infer_contract_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        eff: &EffectRow,
        _span: &Span,
    ) -> Result<(), Syntax> {
        if let TypeDeclBody::Record {
            fields,
            contract: Some(c),
        } = &td.body
        {
            let mut scope = HashMap::new();
            for (idx, &p) in td.params.iter().enumerate() {
                scope.insert(p, self.fresh_skolem(&format!("c{}", idx)));
            }
            self.push_ann_scope(scope);
            let rec_ty_res = (|| -> Result<Ty, Syntax> {
                let mut map = BTreeMap::new();
                for (fname, fte) in fields {
                    map.insert(fname.clone(), self.resolve_type_expr(fte)?);
                }
                Ok(Ty::Record(FieldRow::from_fields(map, None)))
            })();
            self.pop_ann_scope();
            let rec_ty = rec_ty_res?;
            let pred_ty = self.infer(&c.predicate, eff)?;
            let allowed_eff = EffectRow::Extend {
                tag: EffectTag::condition(),
                tail: Box::new(EffectRow::Empty),
            };
            let expected_pred = Ty::Function {
                arg: Box::new(rec_ty),
                ret: Box::new(Ty::Bool),
                effect: allowed_eff,
            };
            self.check_subtype(&pred_ty, &expected_pred, &c.predicate.span)?;
            self.trait_plan.contract_defs.insert(c.check_sym, ContractKind::Fn);
            self.env.insert(c.check_sym, Scheme::mono(Ty::Unit));
            return Ok(());
        }
        let TypeDeclBody::Contract {
            base,
            predicate,
            check_sym,
            ..
        } = &td.body
        else {
            return Ok(());
        };

        let mut scope = HashMap::new();
        for (idx, &p) in td.params.iter().enumerate() {
            scope.insert(p, self.fresh_skolem(&format!("c{}", idx)));
        }
        self.push_ann_scope(scope);
        let base_ty_res = self.resolve_type_expr(base);
        self.pop_ann_scope();
        let base_ty = base_ty_res?;

        let pred_ty = self.infer(predicate, eff)?;
        let kind = if matches!(self.prune_ty(&pred_ty), Ty::Regex) {
            if self.unify(&base_ty, &Ty::String, &base.span).is_err() {
                return Err(Syntax::error(
                    &format!(
                        "Regex boundary contract for `{}` requires base type `String`, found `{}`",
                        td.name,
                        self.resolve_ty(&base_ty)
                    ),
                    &base.span,
                ));
            }
            ContractKind::Regex
        } else {
            let allowed_eff = EffectRow::Extend {
                tag: EffectTag::condition(),
                tail: Box::new(EffectRow::Empty),
            };
            let expected_pred = Ty::Function {
                arg: Box::new(base_ty),
                ret: Box::new(Ty::Bool),
                effect: allowed_eff,
            };
            self.check_subtype(&pred_ty, &expected_pred, &predicate.span)?;
            ContractKind::Fn
        };

        self.trait_plan.contract_defs.insert(*check_sym, kind);
        if let Some(TypeDef::Contract { kind: ref mut k, .. }) = self.type_defs.get_mut(&td.name) {
            *k = kind;
        }
        // Bind `check_sym` so module export records include `__contract_*` cleanly.
        self.env.insert(*check_sym, Scheme::mono(Ty::Unit));
        Ok(())
    }

    /// Instantiates a declared nominal `record Name = { ... }` with fresh type
    /// parameters, returning `(expected_fields, record_struct_ty, nominal_result_ty, contract_checks)`.
    pub(super) fn instantiate_record_def(
        &mut self,
        name: &str,
        span: &Span,
    ) -> Result<(BTreeMap<String, Ty>, Ty, Ty, Vec<(String, DictAccess)>), Syntax> {
        let rec = match self.type_defs.get(name) {
            Some(TypeDef::Record(def)) => def.clone(),
            _ => {
                if self.ctor_to_adt.contains_key(name) {
                    return Err(Syntax::error(
                        &format!(
                            "`{}` is a variant constructor, not a declared `record`; wrap record payloads in parentheses or match `{} info`",
                            name, name
                        ),
                        span,
                    ));
                }
                return Err(Syntax::error(
                    &format!(
                        "Unknown record type `{}`; declare `record {} = {{ ... }}` before constructing or matching it",
                        name, name
                    ),
                    span,
                ));
            }
        };
        if rec.is_opaque && rec.sealed {
            return Err(Syntax::error(
                &format!(
                    "Cannot construct, update, or destructure sealed opaque record `{}` outside its defining module",
                    name
                ),
                span,
            ));
        }
        let mut fresh_args = Vec::with_capacity(rec.params.len());
        let mut scope = HashMap::new();
        for &param in &rec.params {
            let v = self.fresh_ty_var(VarKind::Any);
            fresh_args.push(v.clone());
            scope.insert(param, v);
        }
        self.push_ann_scope(scope);
        let mut field_map = BTreeMap::new();
        let res = (|| -> Result<(), Syntax> {
            for (fname, fte) in &rec.fields {
                field_map.insert(fname.clone(), self.resolve_type_expr(fte)?);
            }
            Ok(())
        })();
        self.pop_ann_scope();
        res?;
        let struct_ty = Ty::Record(FieldRow::from_fields(field_map.clone(), None));
        let result_ty = if rec.is_opaque {
            Ty::Named(rec.name.clone(), fresh_args)
        } else {
            struct_ty.clone()
        };
        let checks = match rec.contract {
            Some((access, _)) => vec![(rec.name, access)],
            None => Vec::new(),
        };
        Ok((field_map, struct_ty, result_ty, checks))
    }

    /// Instantiates a declared ADT constructor with fresh type parameters,
    /// returning `Some((payload_ty, adt_ty, is_nullary))` or `None` if `tag` is
    /// an unbound open nominal label. Rejects sealed `opaque type` constructors
    /// outside their defining module.
    pub(super) fn instantiate_adt_ctor(
        &mut self,
        tag: &str,
        span: &Span,
    ) -> Result<Option<(Ty, Ty, bool)>, Syntax> {
        let adt_name = match self.ctor_to_adt.get(tag) {
            Some(name) => name.clone(),
            None => return Ok(None),
        };
        let adt = match self.type_defs.get(&adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return Ok(None),
        };
        if adt.is_opaque && adt.sealed {
            return Err(Syntax::error(
                &format!(
                    "Cannot construct or pattern-match opaque type `{}` outside its defining module",
                    adt.name
                ),
                span,
            ));
        }
        let mut param_tys = Vec::with_capacity(adt.params.len());
        let mut scope = HashMap::new();
        for &p in &adt.params {
            let fresh = self.fresh_ty_var(VarKind::Any);
            scope.insert(p, fresh.clone());
            param_tys.push(fresh);
        }
        let payload_opt = adt.constructors.get(tag).cloned().flatten();
        let is_nullary = payload_opt.is_none();
        self.push_ann_scope(scope);
        let payload_ty = match payload_opt {
            Some(te) => self.resolve_type_expr(&te),
            None => Ok(Ty::Unit),
        };
        self.pop_ann_scope();
        let payload_ty = payload_ty?;
        Ok(Some((
            payload_ty,
            Ty::Named(adt.name, param_tys),
            is_nullary,
        )))
    }

    /// Instantiates all constructors of `adt_name` with concrete `type_args`
    /// for Maranget exhaustiveness checking (`exhaust::check_match`).
    /// Sealed `opaque` ADTs return `None` so external `match` expressions treat
    /// them as opaque and require a wildcard arm without leaking internal tags.
    pub(super) fn resolve_adt_ctors_for_exhaust(
        &mut self,
        adt_name: &str,
        type_args: &[Ty],
    ) -> Option<Vec<(String, Ty, bool)>> {
        let adt = match self.type_defs.get(adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return None,
        };
        if adt.is_opaque && adt.sealed {
            return None;
        }
        if adt.params.len() != type_args.len() {
            return None;
        }
        let mut scope = HashMap::new();
        for (&p, ty) in adt.params.iter().zip(type_args.iter()) {
            scope.insert(p, ty.clone());
        }
        self.push_ann_scope(scope);
        let mut out = Vec::with_capacity(adt.ctor_order.len());
        for ctor_name in &adt.ctor_order {
            let payload_opt = adt.constructors.get(ctor_name).cloned().flatten();
            let is_nullary = payload_opt.is_none();
            let payload_ty = match payload_opt {
                Some(te) => match self.resolve_type_expr(&te) {
                    Ok(t) => self.resolve_ty(&t),
                    Err(_) => {
                        self.pop_ann_scope();
                        return None;
                    }
                },
                None => Ty::Unit,
            };
            out.push((ctor_name.clone(), payload_ty, is_nullary));
        }
        self.pop_ann_scope();
        Some(out)
    }

}

/// Syntactic Value Restriction check: returns `true` if evaluating `sst`
/// cannot allocate mutable cells, fresh generative effects, or raise algebraic
/// effects.
pub(super) fn is_non_expansive(
    sst: &Spanned<SST>,
    mutable_symbols: &HashSet<UniqueSymbol>,
) -> bool {
    match &sst.item {
        SST::ScopedLambda(_) => true,
        SST::ScopedModule(sm) => is_non_expansive(&sm.body, mutable_symbols),
        SST::ScopedHandle(_) | SST::ScopedRestart(_) | SST::ScopedDefer(_) => false,
        SST::Base(base) => match base {
            Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_) => true,
            Base::Effect(_, _) | Base::DeclareMut(_, _) | Base::MutAssign(_, _) => false,
            Base::Impl(decl) => decl
                .methods
                .iter()
                .all(|(_, _, e)| is_non_expansive(e, mutable_symbols)),
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    is_non_expansive(predicate, mutable_symbols)
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => is_non_expansive(&c.predicate, mutable_symbols),
                _ => true,
            },
            Base::TypeAscribe(e, _) => is_non_expansive(e, mutable_symbols),
            Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().all(|x| is_non_expansive(x, mutable_symbols))
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                fs.iter().all(|(_, v)| is_non_expansive(v, mutable_symbols))
            }
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                is_non_expansive(base, mutable_symbols)
                    && fs.iter().all(|(_, v)| is_non_expansive(v, mutable_symbols))
            }
            Base::Call(f, a) => {
                matches!(&f.item, SST::Base(Base::Label(_, _)))
                    && is_non_expansive(a, mutable_symbols)
            }
            Base::Block(stmts) => stmts.iter().all(|s| match &s.item {
                SST::Base(Base::Assign(pat, rhs)) => {
                    !pattern_has_mut(&pat.item, mutable_symbols)
                        && is_non_expansive(rhs, mutable_symbols)
                }
                _ => is_non_expansive(s, mutable_symbols),
            }),
            _ => false,
        },
    }
}

pub(super) fn pattern_has_mut(pat: &Pattern<UniqueSymbol>, muts: &HashSet<UniqueSymbol>) -> bool {
    match pat {
        Pattern::Symbol(s) => muts.contains(s),
        Pattern::Label(_, inner) => pattern_has_mut(&inner.item, muts),
        Pattern::Tuple(xs) => xs.iter().any(|x| pattern_has_mut(&x.item, muts)),
        Pattern::List { head, rest } => {
            head.iter().any(|x| pattern_has_mut(&x.item, muts))
                || rest.as_ref().is_some_and(|r| pattern_has_mut(&r.item, muts))
        }
        Pattern::Record { fields, .. } => {
            fields.iter().any(|(_, p)| pattern_has_mut(&p.item, muts))
        }
        Pattern::Typed(inner, _) => pattern_has_mut(&inner.item, muts),
        Pattern::As(alias, inner) => {
            muts.contains(&alias.item) || pattern_has_mut(&inner.item, muts)
        }
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

pub(super) fn collect_bound_schemes(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    unifier: &Unifier,
    out: &mut HashMap<String, Scheme>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if let (Some(name), Some(scheme)) = (unifier.symbol_names.get(sym), unifier.env.get(sym))
            {
                out.insert(name.clone(), unifier.resolve_scheme(scheme));
            }
        }
        Pattern::Label(_, inner) => collect_bound_schemes(inner, unifier, out),
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_bound_schemes(x, unifier, out);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_bound_schemes(x, unifier, out);
            }
            if let Some(r) = rest {
                collect_bound_schemes(r, unifier, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_bound_schemes(p, unifier, out);
            }
        }
        Pattern::Typed(inner, _) => collect_bound_schemes(inner, unifier, out),
        Pattern::As(alias, inner) => {
            if let (Some(name), Some(scheme)) = (
                unifier.symbol_names.get(&alias.item),
                unifier.env.get(&alias.item),
            ) {
                out.insert(name.clone(), unifier.resolve_scheme(scheme));
            }
            collect_bound_schemes(inner, unifier, out);
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

pub(super) fn collect_sst_refs(sst: &Spanned<SST>, refs: &mut HashSet<UniqueSymbol>) {
    match &sst.item {
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    collect_sst_refs(predicate, refs);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_sst_refs(&c.predicate, refs);
                }
                _ => {}
            },
            Base::Impl(impl_decl) => {
                for (_, _, expr) in &impl_decl.methods {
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
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                collect_sst_refs(base, refs);
                for (_, v) in fs {
                    collect_sst_refs(v, refs);
                }
            }
            Base::Field(r, _)
            | Base::Module(r, _)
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
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &a.kind {
                        collect_sst_refs(eff, refs);
                    }
                    if let Some(g) = &a.guard {
                        collect_sst_refs(g, refs);
                    }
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
                if let Some(g) = &a.guard {
                    collect_sst_refs(g, refs);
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
