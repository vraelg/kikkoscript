use crate::{
    common::{
        Span, Spanned,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Scheme, Ty, VarKind,
    },
    compat::*,
    compiler::{
        interface::{PortableEffectTail, PortableTypeExpr},
        syntax::Syntax,
    },
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, TypeDecl, TypeDeclBody, TypeEffectTail, TypeExpr, SST},
    },
};

use super::{AdtDef, ContractKind, DictAccess, TypeDef, Unifier};

type InstantiatedRecord = (BTreeMap<String, Ty>, Ty, Ty, Vec<(String, DictAccess)>);
type ResolvedNamedRecord = (BTreeMap<String, Ty>, bool);

impl Unifier {
    /// Lowers a surface [`TypeExpr`] annotation into a unification [`Ty`],
    /// sharing lowercase type variables (`a`, `b`) within the current lexical
    /// annotation scope.
    pub(super) fn resolve_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<Ty, Syntax> {
        if self.limits.resolve_type_budget == 0 {
            return Err(Syntax::error(
                "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                &te.span,
            ));
        }
        self.limits.resolve_type_budget -= 1;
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
                if let Some(ty) = self
                    .scopes
                    .ann_var_scopes
                    .last()
                    .and_then(|scope| scope.get(sym))
                {
                    Self::charge_ty_nodes_budget(
                        ty,
                        &mut self.limits.resolve_type_budget,
                        &te.span,
                    )?;
                    return Ok(ty.clone());
                }
                let fresh = self.fresh_ty_var(VarKind::Any);
                if let Some(scope) = self.scopes.ann_var_scopes.last_mut() {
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
                if *open && !self.limits.resolve_open_record_as_row {
                    return Ok(self.fresh_record_var(RecordConstraint::from_fields(map)));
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
                                    .scopes
                                    .ann_eff_scopes
                                    .last()
                                    .and_then(|scope| scope.get(&sym).copied())
                                {
                                    Some(existing)
                                } else {
                                    let fresh = self.fresh_effect_row_var();
                                    if let Some(scope) = self.scopes.ann_eff_scopes.last_mut() {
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
            TypeExpr::Named(name, args)
                if crate::common::builtin_type_arity(name).is_some() =>
            {
                let expected = crate::common::builtin_type_arity(name).unwrap_or(0);
                if args.len() != expected {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `{}` expects {} type argument(s), found {}",
                            name,
                            expected,
                            args.len()
                        ),
                        &te.span,
                    ));
                }
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_type_expr(a)?);
                }
                crate::common::builtin_type_from_name(name, resolved).ok_or_else(|| {
                    Syntax::error(&format!("Unknown built-in type `{}`", name), &te.span)
                })
            }
            TypeExpr::Named(name, args) => {
                let def = self.scopes.type_defs.get(name).cloned().ok_or_else(|| {
                    if name == "True" || name == "False" {
                        let lower = if name == "True" { "true" } else { "false" };
                        Syntax::error(
                            &format!(
                                "Unknown type `{}`: boolean literals are lowercase in KikkoScript (did you mean `{}` or type `Bool`?)",
                                name, lower
                            ),
                            &te.span,
                        )
                    } else {
                        Syntax::error(
                            &format!(
                                "Unknown type `{}` (built-in types are Int, Float, Bool, String, Keyword, (), [T], (A, B), {{ k :: T }}, A -> B, or declare `type {} = ...` / `record {} = {{ ... }}`)",
                                name, name, name
                            ),
                            &te.span,
                        )
                    }
                })?;
                match def {
                    TypeDef::Adt(adt) => {
                        if args.len() != adt.param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` expects {} type argument(s), found {}",
                                    name,
                                    adt.param_count,
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        Ok(Ty::Named(adt.qualified_name.clone(), resolved))
                    }
                    TypeDef::Record(rec) => {
                        if args.len() != rec.param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` expects {} type argument(s), found {}",
                                    name,
                                    rec.param_count,
                                    args.len()
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
                        }
                        Ok(Ty::Named(rec.qualified_name.clone(), resolved))
                    }
                    TypeDef::Alias {
                        qualified_name,
                        param_count,
                        target,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Type alias `{}` expects {} type argument(s), found {}",
                                    name,
                                    param_count,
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
                            return Ok(Ty::Named(qualified_name, resolved));
                        }
                        if self.limits.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    name, name
                                ),
                                &te.span,
                            ));
                        }
                        self.limits.alias_depth += 1;
                        let res =
                            self.resolve_portable_type_expr(&target, &resolved, None, &te.span);
                        self.limits.alias_depth -= 1;
                        res
                    }
                    TypeDef::Contract {
                        qualified_name,
                        param_count,
                        base,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Contract type `{}` expects {} type argument(s), found {}",
                                    name,
                                    param_count,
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
                            return Ok(Ty::Named(qualified_name, resolved));
                        }
                        if self.limits.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!("Cyclic contract type `{}` detected", name),
                                &te.span,
                            ));
                        }
                        self.limits.alias_depth += 1;
                        let res =
                            self.resolve_portable_type_expr(&base, &resolved, None, &te.span);
                        self.limits.alias_depth -= 1;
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
            TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    let Some(tdef) = self.traits.trait_defs.get(&c.trait_name).cloned() else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            &c.span,
                        ));
                    };
                    if c.type_vars.len() != tdef.param_count {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                tdef.param_count,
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
                for hf in has_fields {
                    let var_ty = self.resolve_type_expr(&Spanned::new(
                        TypeExpr::Var(hf.var),
                        hf.span.clone(),
                    ))?;
                    let mut fields = BTreeMap::new();
                    for (fname, fte) in &hf.fields {
                        fields.insert(fname.clone(), self.resolve_type_expr(fte)?);
                    }
                    self.attach_record_constraint(
                        &var_ty,
                        RecordConstraint::from_fields(fields),
                        &hf.span,
                    )?;
                }
                self.resolve_type_expr(ty)
            }
        }
    }

    /// Charges `budget` once per AST node inside `ty` before cloning an
    /// already-expanded type argument during parametric alias substitution,
    /// preventing exponential DAG aliases (`A1 -> A2 -> ... -> An`) from
    /// cloning millions of nodes for a handful of recursive calls.
    fn charge_ty_nodes_budget(ty: &Ty, budget: &mut usize, span: &Span) -> Result<(), Syntax> {
        let mut stack: Vec<&Ty> = vec![ty];
        while let Some(cur) = stack.pop() {
            if *budget == 0 {
                return Err(Syntax::error(
                    "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                    span,
                ));
            }
            *budget -= 1;
            match cur {
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                    stack.push(inner);
                }
                Ty::Map(k, v) => {
                    stack.push(k);
                    stack.push(v);
                }
                Ty::Function { arg, ret, effect } => {
                    stack.push(arg);
                    stack.push(ret);
                    let mut er = effect;
                    while let EffectRow::Extend { tail, .. } = er {
                        if *budget == 0 {
                            return Err(Syntax::error(
                                "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                                span,
                            ));
                        }
                        *budget -= 1;
                        er = tail;
                    }
                }
                Ty::EffectHandle { arg, ret, .. } => {
                    stack.push(arg);
                    stack.push(ret);
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                    if xs.len() > *budget {
                        *budget = 0;
                        return Err(Syntax::error(
                            "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                            span,
                        ));
                    }
                    for x in xs {
                        stack.push(x);
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    while let FieldRow::Extend { ty: fty, tail, .. } = r {
                        if *budget == 0 {
                            return Err(Syntax::error(
                                "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                                span,
                            ));
                        }
                        *budget -= 1;
                        stack.push(fty);
                        r = tail;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn charge_ty_nodes(&mut self, ty: &Ty, span: &Span) -> Result<(), Syntax> {
        Self::charge_ty_nodes_budget(ty, &mut self.limits.resolve_type_budget, span)
    }

    /// Lowers a [`SharedSymbol`]-free [`PortableTypeExpr`] (stored inside
    /// [`TypeDef`] / [`TraitDef`] / [`ModuleInterface`](crate::compiler::interface::ModuleInterface))
    /// into a unification [`Ty`], substituting `param_tys[i]` for `Var(i)` and
    /// `eff_rv` for `OpenVar(0)`.
    pub(super) fn resolve_portable_type_expr(
        &mut self,
        te: &PortableTypeExpr,
        param_tys: &[Ty],
        eff_rv: Option<RowVarId>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        let mut extra_vars: HashMap<u32, Ty> = HashMap::new();
        let mut extra_effs: HashMap<u32, RowVarId> = HashMap::new();
        if let Some(rv) = eff_rv {
            extra_effs.insert(0, rv);
        }
        self.resolve_portable_type_expr_inner(
            te,
            param_tys,
            &mut extra_vars,
            &mut extra_effs,
            span,
        )
    }

    fn resolve_portable_type_expr_inner(
        &mut self,
        te: &PortableTypeExpr,
        param_tys: &[Ty],
        extra_vars: &mut HashMap<u32, Ty>,
        extra_effs: &mut HashMap<u32, RowVarId>,
        span: &Span,
    ) -> Result<Ty, Syntax> {
        if self.limits.resolve_type_budget == 0 {
            return Err(Syntax::error(
                "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                span,
            ));
        }
        self.limits.resolve_type_budget -= 1;
        match te {
            PortableTypeExpr::Unit => Ok(Ty::Unit),
            PortableTypeExpr::Int => Ok(Ty::Int),
            PortableTypeExpr::Float => Ok(Ty::Float),
            PortableTypeExpr::Bool => Ok(Ty::Bool),
            PortableTypeExpr::String => Ok(Ty::String),
            PortableTypeExpr::Never => Ok(Ty::Never),
            PortableTypeExpr::LitBool(b) => Ok(Ty::singleton_bool(*b)),
            PortableTypeExpr::LitInt(n) => Ok(Ty::singleton_int(*n)),
            PortableTypeExpr::LitString(s) => Ok(Ty::singleton_str(s.clone())),
            PortableTypeExpr::LitKeyword(k) => Ok(Ty::singleton_keyword(k.clone())),
            PortableTypeExpr::Neg(inner) => Ok(Ty::neg(self.resolve_portable_type_expr_inner(
                inner, param_tys, extra_vars, extra_effs, span,
            )?)),
            PortableTypeExpr::Wildcard => Ok(self.fresh_ty_var(VarKind::Any)),
            PortableTypeExpr::Var(idx) => {
                if let Some(ty) = param_tys.get(*idx as usize) {
                    self.charge_ty_nodes(ty, span)?;
                    return Ok(ty.clone());
                }
                let ty = extra_vars
                    .entry(*idx)
                    .or_insert_with(|| self.fresh_ty_var(VarKind::Any));
                Self::charge_ty_nodes_budget(ty, &mut self.limits.resolve_type_budget, span)?;
                Ok(ty.clone())
            }
            PortableTypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(self.resolve_portable_type_expr_inner(
                        elem, param_tys, extra_vars, extra_effs, span,
                    )?);
                }
                Ok(Ty::Tuple(out))
            }
            PortableTypeExpr::List(inner) => Ok(Ty::List(Box::new(
                self.resolve_portable_type_expr_inner(
                    inner, param_tys, extra_vars, extra_effs, span,
                )?,
            ))),
            PortableTypeExpr::Record { fields, open } => {
                let mut map = BTreeMap::new();
                for (name, fty) in fields {
                    map.insert(
                        name.clone(),
                        self.resolve_portable_type_expr_inner(
                            fty, param_tys, extra_vars, extra_effs, span,
                        )?,
                    );
                }
                if *open && !self.limits.resolve_open_record_as_row {
                    return Ok(self.fresh_record_var(RecordConstraint::from_fields(map)));
                }
                let tail = if *open {
                    Some(self.fresh_field_row_var())
                } else {
                    None
                };
                Ok(Ty::Record(FieldRow::from_fields(map, tail)))
            }
            PortableTypeExpr::Function { arg, ret, effects } => {
                let arg_ty = self.resolve_portable_type_expr_inner(
                    arg, param_tys, extra_vars, extra_effs, span,
                )?;
                let ret_ty = self.resolve_portable_type_expr_inner(
                    ret, param_tys, extra_vars, extra_effs, span,
                )?;
                let eff_row = match effects {
                    None => EffectRow::Empty,
                    Some(eff_spec) => {
                        let tags = self.resolve_effect_tag_names(&eff_spec.tags, span)?;
                        let tail = match eff_spec.tail {
                            PortableEffectTail::Closed => None,
                            PortableEffectTail::OpenVar(eidx) => {
                                let rv = *extra_effs
                                    .entry(eidx)
                                    .or_insert_with(|| self.fresh_effect_row_var());
                                Some(rv)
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
            PortableTypeExpr::Named(name, args)
                if crate::common::builtin_type_arity(name).is_some() =>
            {
                let expected = crate::common::builtin_type_arity(name).unwrap_or(0);
                if args.len() != expected {
                    return Err(Syntax::error(
                        &format!(
                            "Built-in type `{}` expects {} type argument(s), found {}",
                            name,
                            expected,
                            args.len()
                        ),
                        span,
                    ));
                }
                let mut resolved = Vec::with_capacity(args.len());
                for a in args {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        a, param_tys, extra_vars, extra_effs, span,
                    )?);
                }
                crate::common::builtin_type_from_name(name, resolved).ok_or_else(|| {
                    Syntax::error(&format!("Unknown built-in type `{}`", name), span)
                })
            }
            PortableTypeExpr::Named(name, args) => {
                let def = self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))
                    .cloned()
                    .ok_or_else(|| {
                        let display = crate::common::nominal_display_name(name);
                        if display == "True" || display == "False" {
                            let lower = if display == "True" { "true" } else { "false" };
                            Syntax::error(
                                &format!(
                                    "Unknown type `{}`: boolean literals are lowercase in KikkoScript (did you mean `{}` or type `Bool`?)",
                                    display, lower
                                ),
                                span,
                            )
                        } else {
                            Syntax::error(
                                &format!(
                                    "Unknown type `{}` (built-in types are Int, Float, Bool, String, Keyword, (), [T], (A, B), {{ k :: T }}, A -> B, or declare `type {} = ...` / `record {} = {{ ... }}`)",
                                    display, display, display
                                ),
                                span,
                            )
                        }
                    })?;
                match def {
                    TypeDef::Adt(adt) => {
                        if args.len() != adt.param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Type `{}` expects {} type argument(s), found {}",
                                    adt.name,
                                    adt.param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_portable_type_expr_inner(
                                arg, param_tys, extra_vars, extra_effs, span,
                            )?);
                        }
                        Ok(Ty::Named(adt.qualified_name.clone(), resolved))
                    }
                    TypeDef::Record(rec) => {
                        if args.len() != rec.param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Record `{}` expects {} type argument(s), found {}",
                                    rec.name,
                                    rec.param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_portable_type_expr_inner(
                                arg, param_tys, extra_vars, extra_effs, span,
                            )?);
                        }
                        Ok(Ty::Named(rec.qualified_name.clone(), resolved))
                    }
                    TypeDef::Alias {
                        name: alias_name,
                        qualified_name,
                        param_count,
                        target,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Type alias `{}` expects {} type argument(s), found {}",
                                    alias_name,
                                    param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_portable_type_expr_inner(
                                arg, param_tys, extra_vars, extra_effs, span,
                            )?);
                        }
                        if is_opaque {
                            return Ok(Ty::Named(qualified_name, resolved));
                        }
                        if self.limits.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    alias_name, alias_name
                                ),
                                span,
                            ));
                        }
                        self.limits.alias_depth += 1;
                        let res = self.resolve_portable_type_expr(&target, &resolved, None, span);
                        self.limits.alias_depth -= 1;
                        res
                    }
                    TypeDef::Contract {
                        name: contract_name,
                        qualified_name,
                        param_count,
                        base,
                        is_opaque,
                        ..
                    } => {
                        if args.len() != param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Contract type `{}` expects {} type argument(s), found {}",
                                    contract_name,
                                    param_count,
                                    args.len()
                                ),
                                span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_portable_type_expr_inner(
                                arg, param_tys, extra_vars, extra_effs, span,
                            )?);
                        }
                        if is_opaque {
                            return Ok(Ty::Named(qualified_name, resolved));
                        }
                        if self.limits.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!("Cyclic contract type `{}` detected", contract_name),
                                span,
                            ));
                        }
                        self.limits.alias_depth += 1;
                        let res = self.resolve_portable_type_expr(&base, &resolved, None, span);
                        self.limits.alias_depth -= 1;
                        res
                    }
                }
            }
            PortableTypeExpr::Union(members) => {
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        m, param_tys, extra_vars, extra_effs, span,
                    )?);
                }
                Ok(Ty::union(resolved))
            }
            PortableTypeExpr::Intersection(members) => {
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        m, param_tys, extra_vars, extra_effs, span,
                    )?);
                }
                Ok(Ty::intersection(resolved))
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    let Some(tdef) = self.traits.trait_defs.get(&c.trait_name).cloned() else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            span,
                        ));
                    };
                    if c.type_vars.len() != tdef.param_count {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                tdef.param_count,
                                c.type_vars.len()
                            ),
                            span,
                        ));
                    }
                    for &tv in &c.type_vars {
                        let _ = self.resolve_portable_type_expr_inner(
                            &PortableTypeExpr::Var(tv),
                            param_tys,
                            extra_vars,
                            extra_effs,
                            span,
                        )?;
                    }
                }
                for hf in has_fields {
                    let var_ty = self.resolve_portable_type_expr_inner(
                        &PortableTypeExpr::Var(hf.var),
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                    )?;
                    let mut fields = BTreeMap::new();
                    for (fname, fte) in &hf.fields {
                        fields.insert(
                            fname.clone(),
                            self.resolve_portable_type_expr_inner(
                                fte, param_tys, extra_vars, extra_effs, span,
                            )?,
                        );
                    }
                    self.attach_record_constraint(
                        &var_ty,
                        RecordConstraint::from_fields(fields),
                        span,
                    )?;
                }
                self.resolve_portable_type_expr_inner(ty, param_tys, extra_vars, extra_effs, span)
            }
        }
    }

    /// Builds the provenance-qualified canonical identifier for a type declared
    /// in the active module (`"Name"` for built-in `prelude`/`std.*`,
    /// `"Name\x1f<module_provenance_prefix>"` for user modules and inline `mod`s,
    /// and `"Name\x1f<prefix>.s<decl_scope_id>"` for nested lexical scopes),
    /// disambiguating any same-scope redeclaration already present in
    /// `canonical_type_defs`.
    pub(super) fn qualify_type_name(&self, name: &str) -> String {
        let base = if self.scopes.decl_scope_depth > 0 {
            let prefix = if self.scopes.module_provenance_prefix.is_empty() {
                "root"
            } else {
                self.scopes.module_provenance_prefix.as_str()
            };
            format!(
                "{}{}{}.s{}",
                name,
                crate::common::NOMINAL_PROVENANCE_SEP,
                prefix,
                self.scopes.decl_scope_id
            )
        } else if self.scopes.module_provenance_prefix.is_empty() {
            String::from(name)
        } else {
            format!(
                "{}{}{}",
                name,
                crate::common::NOMINAL_PROVENANCE_SEP,
                self.scopes.module_provenance_prefix
            )
        };
        if !self.scopes.canonical_type_defs.contains_key(&base) {
            return base;
        }
        let mut idx = 1usize;
        loop {
            let candidate = format!("{}.{}", base, idx);
            if !self.scopes.canonical_type_defs.contains_key(&candidate) {
                return candidate;
            }
            idx += 1;
        }
    }

    /// Deterministically looks up a [`TypeDef`] from a `Ty::Named` identifier:
    /// - Qualified KK identifiers (`"Name\x1f<origin>"`) perform an exact O(log N)
    ///   lookup in `canonical_type_defs` with zero cross-module shadowing.
    /// - Unqualified identifiers (built-in `prelude`/`std.*` or Rust FFI
    ///   `#[inject(nominal = "Name")]`) resolve cleanly when exact-matched as a
    ///   built-in or when strictly unambiguous across `canonical_type_defs`,
    ///   failing closed (`None`) if two distinct definitions share the bare name.
    pub(super) fn lookup_canonical_type_def(&self, name: &str) -> Option<&TypeDef> {
        if let Some(exact) = self.scopes.canonical_type_defs.get(name) {
            return Some(exact);
        }
        if name.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
            return None;
        }
        let mut matched: Option<&TypeDef> = None;
        for (qname, def) in &self.scopes.canonical_type_defs {
            if crate::common::nominal_display_name(qname) == name {
                if matched.is_some() {
                    return None;
                }
                matched = Some(def);
            }
        }
        matched
    }

    /// Returns `true` when `n1` and `n2` refer to the same nominal type:
    /// - Identical strings always match.
    /// - Two distinct provenance-qualified KK types NEVER match.
    /// - One unqualified Rust FFI `#[inject(nominal = "Name")]` matches a
    ///   provenance-qualified KK type ONLY when their display names match and
    ///   no competing definition shares that bare name in `canonical_type_defs`.
    pub(super) fn named_types_match(&self, n1: &str, n2: &str) -> bool {
        if n1 == n2 {
            return true;
        }
        let sep = crate::common::NOMINAL_PROVENANCE_SEP;
        let q1 = n1.contains(sep);
        let q2 = n2.contains(sep);
        if q1 == q2 {
            return false;
        }
        let (bare, qual) = if q1 { (n2, n1) } else { (n1, n2) };
        if crate::common::nominal_display_name(qual) != bare {
            return false;
        }
        let mut count = 0usize;
        let mut saw_qual = false;
        for qname in self.scopes.canonical_type_defs.keys() {
            if crate::common::nominal_display_name(qname) == bare {
                count += 1;
                if qname == qual {
                    saw_qual = true;
                }
                if count > 1 {
                    return false;
                }
            }
        }
        saw_qual && count == 1
    }

    /// Returns `true` if `te` transitively references any non-opaque `where`-contracted
    /// type or record (whose contract would be stripped by `resolve_portable_type_expr`).
    /// Fails closed (`true`) once recursion depth reaches 32 or node budget is exhausted.
    fn portable_ty_contains_non_opaque_contract(&self, te: &PortableTypeExpr, depth: usize) -> bool {
        let mut clean = HashSet::new();
        let mut budget = 1024usize;
        self.portable_ty_contains_non_opaque_contract_inner(te, depth, &mut clean, &mut budget)
    }

    fn portable_ty_contains_non_opaque_contract_inner(
        &self,
        te: &PortableTypeExpr,
        depth: usize,
        clean: &mut HashSet<String>,
        budget: &mut usize,
    ) -> bool {
        if depth >= 32 || *budget == 0 {
            return true;
        }
        *budget -= 1;
        match te {
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => xs.iter().any(|x| {
                self.portable_ty_contains_non_opaque_contract_inner(x, depth + 1, clean, budget)
            }),
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                self.portable_ty_contains_non_opaque_contract_inner(inner, depth + 1, clean, budget)
            }
            PortableTypeExpr::Record { fields, .. } => fields.iter().any(|(_, f)| {
                self.portable_ty_contains_non_opaque_contract_inner(f, depth + 1, clean, budget)
            }),
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.portable_ty_contains_non_opaque_contract_inner(arg, depth + 1, clean, budget)
                    || self.portable_ty_contains_non_opaque_contract_inner(
                        ret,
                        depth + 1,
                        clean,
                        budget,
                    )
            }
            PortableTypeExpr::Constrained { ty, .. } => {
                self.portable_ty_contains_non_opaque_contract_inner(ty, depth + 1, clean, budget)
            }
            PortableTypeExpr::Named(name, args) => {
                if args.iter().any(|a| {
                    self.portable_ty_contains_non_opaque_contract_inner(a, depth + 1, clean, budget)
                }) {
                    return true;
                }
                match self.lookup_canonical_type_def(name) {
                    Some(TypeDef::Contract { is_opaque: false, .. }) => true,
                    Some(TypeDef::Record(rec)) => rec.contract.is_some(),
                    Some(TypeDef::Alias {
                        qualified_name,
                        is_opaque: false,
                        target,
                        ..
                    }) => {
                        if clean.contains(qualified_name) {
                            return false;
                        }
                        let has = self.portable_ty_contains_non_opaque_contract_inner(
                            target,
                            depth + 1,
                            clean,
                            budget,
                        );
                        if !has {
                            clean.insert(qualified_name.clone());
                        }
                        has
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Shared lockstep predicate determining whether `def` may be unsealed into its
    /// underlying structural type (used identically by `unseal_opaque_alias_ty` and
    /// `is_unsealed_bidirectional_opaque`).
    ///
    /// Declared `record` types are always nominal (`Ty::Named`) and never unseal
    /// into structural `Ty::Record`s; read-only polymorphism over records is
    /// mediated uniformly by `HasFields` constraints, and Rust FFI bridging is
    /// handled explicitly by `unify_host_boundary_ty`.
    fn can_unseal_type_def(&self, def: &TypeDef) -> bool {
        match def {
            TypeDef::Record(_) | TypeDef::Adt(_) => false,
            TypeDef::Alias {
                is_opaque,
                sealed,
                target,
                ..
            } => {
                if *sealed {
                    false
                } else if *is_opaque {
                    true
                } else {
                    !self.portable_ty_contains_non_opaque_contract(target, 0)
                }
            }
            TypeDef::Contract {
                is_opaque, sealed, ..
            } => *is_opaque && !*sealed,
        }
    }

    /// If `name` resolves to a contract-free transparent `type` alias OR an
    /// unsealed `opaque` alias or contract inside its defining module, resolves
    /// and returns its underlying representation type. Returns `None` for
    /// nominal `record`s, ADTs, and sealed `opaque` types outside their defining `mod`.
    pub(super) fn unseal_opaque_alias_ty(&mut self, name: &str, args: &[Ty]) -> Option<Ty> {
        let def = self.lookup_canonical_type_def(name)?.clone();
        if !self.can_unseal_type_def(&def) {
            return None;
        }
        let dummy_span = Span::point(&crate::common::Source::source(""), 0);
        match def {
            TypeDef::Alias {
                param_count,
                target,
                ..
            }
            | TypeDef::Contract {
                param_count,
                base: target,
                ..
            } => {
                if param_count != args.len() || self.limits.alias_depth >= 32 {
                    return None;
                }
                self.limits.alias_depth += 1;
                let res = self
                    .resolve_portable_type_expr(&target, args, None, &dummy_span)
                    .ok();
                self.limits.alias_depth -= 1;
                res
            }
            TypeDef::Record(_) | TypeDef::Adt(_) => None,
        }
    }

    /// Resolves the declared fields of a nominal `TypeDef::Record` instantiated
    /// with `args`, returning `Some((fields, is_sealed))` or `None` if `name` is
    /// not a `TypeDef::Record` or has an arity mismatch.
    pub(super) fn resolve_named_record_fields(
        &mut self,
        name: &str,
        args: &[Ty],
        span: &Span,
    ) -> Result<Option<ResolvedNamedRecord>, Syntax> {
        let Some(TypeDef::Record(rdef)) = self.lookup_canonical_type_def(name).cloned() else {
            return Ok(None);
        };
        if rdef.param_count != args.len() {
            return Ok(None);
        }
        let is_sealed = rdef.is_opaque && rdef.sealed;
        let mut fields = BTreeMap::new();
        for (fname, fte) in &rdef.fields {
            fields.insert(
                fname.clone(),
                self.resolve_portable_type_expr(fte, args, None, span)?,
            );
        }
        Ok(Some((fields, is_sealed)))
    }

    /// Returns `true` if `name` is an unsealable alias/contract/record (matching
    /// `unseal_opaque_alias_ty` in lockstep) whose underlying type expression
    /// contains a union, intersection, negation, singleton, or closed effect row.
    pub(super) fn is_unsealed_bidirectional_opaque(&self, name: &str) -> bool {
        let mut seen = HashSet::new();
        self.is_unsealed_bidirectional_opaque_inner(name, 0, &mut seen)
    }

    fn is_unsealed_bidirectional_opaque_inner(
        &self,
        name: &str,
        depth: usize,
        seen: &mut HashSet<String>,
    ) -> bool {
        if depth >= 32 || !seen.insert(name.to_string()) {
            return false;
        }
        let pte_needs_bidir = |te: &PortableTypeExpr, seen: &mut HashSet<String>| -> bool {
            fn walk(
                u: &Unifier,
                te: &PortableTypeExpr,
                depth: usize,
                seen: &mut HashSet<String>,
            ) -> bool {
                if depth >= 32 {
                    return false;
                }
                match te {
                    PortableTypeExpr::Union(_)
                    | PortableTypeExpr::Intersection(_)
                    | PortableTypeExpr::Neg(_)
                    | PortableTypeExpr::Never
                    | PortableTypeExpr::LitBool(_)
                    | PortableTypeExpr::LitInt(_)
                    | PortableTypeExpr::LitString(_)
                    | PortableTypeExpr::LitKeyword(_) => true,
                    PortableTypeExpr::Function { arg, ret, effects } => {
                        matches!(
                            effects,
                            Some(spec) if matches!(spec.tail, PortableEffectTail::Closed)
                        ) || walk(u, arg, depth + 1, seen)
                            || walk(u, ret, depth + 1, seen)
                    }
                    PortableTypeExpr::Tuple(xs) => xs.iter().any(|x| walk(u, x, depth + 1, seen)),
                    PortableTypeExpr::List(inner) => walk(u, inner, depth + 1, seen),
                    PortableTypeExpr::Record { fields, .. } => {
                        fields.iter().any(|(_, f)| walk(u, f, depth + 1, seen))
                    }
                    PortableTypeExpr::Named(n, args) => {
                        args.iter().any(|a| walk(u, a, depth + 1, seen))
                            || u.is_unsealed_bidirectional_opaque_inner(n, depth + 1, seen)
                    }
                    PortableTypeExpr::Constrained { ty, .. } => walk(u, ty, depth + 1, seen),
                    _ => false,
                }
            }
            walk(self, te, depth, seen)
        };
        let Some(def) = self.lookup_canonical_type_def(name) else {
            return false;
        };
        if !self.can_unseal_type_def(def) {
            return false;
        }
        match def {
            TypeDef::Alias { target, .. } => pte_needs_bidir(target, seen),
            TypeDef::Contract { base, .. } => pte_needs_bidir(base, seen),
            TypeDef::Record(_) | TypeDef::Adt(_) => false,
        }
    }

    /// Collects the ordered boundary contract chain (outermost-base first) for
    /// a surface [`TypeExpr`], chasing transparent aliases and chained contracts.
    pub(super) fn contract_chain_for_type_expr(
        &self,
        te: &TypeExpr,
        check_opaque: bool,
    ) -> Vec<(String, DictAccess)> {
        let mut out = Vec::new();
        match te {
            TypeExpr::Constrained { ty, .. } => {
                return self.contract_chain_for_type_expr(&ty.item, check_opaque);
            }
            TypeExpr::Named(name, _) => {
                self.collect_contract_chain_by_name(name, check_opaque, 0, &mut out);
            }
            _ => {}
        }
        out
    }

    /// Collects the ordered boundary contract chain for a [`PortableTypeExpr`].
    pub(super) fn contract_chain_for_portable_type_expr(
        &self,
        te: &PortableTypeExpr,
        check_opaque: bool,
    ) -> Vec<(String, DictAccess)> {
        let mut out = Vec::new();
        self.collect_contract_chain_portable(te, check_opaque, 0, &mut out);
        out
    }

    fn collect_contract_chain_portable(
        &self,
        te: &PortableTypeExpr,
        check_opaque: bool,
        depth: usize,
        out: &mut Vec<(String, DictAccess)>,
    ) {
        if depth >= 8 {
            return;
        }
        match te {
            PortableTypeExpr::Constrained { ty, .. } => {
                self.collect_contract_chain_portable(ty, check_opaque, depth + 1, out);
            }
            PortableTypeExpr::Named(name, _) => {
                self.collect_contract_chain_by_name(name, check_opaque, depth, out);
            }
            _ => {}
        }
    }

    fn collect_contract_chain_by_name(
        &self,
        name: &str,
        check_opaque: bool,
        depth: usize,
        out: &mut Vec<(String, DictAccess)>,
    ) {
        if depth >= 8 {
            return;
        }
        match self
            .scopes
            .canonical_type_defs
            .get(name)
            .or_else(|| self.scopes.type_defs.get(name))
        {
            Some(TypeDef::Alias {
                is_opaque: false,
                target,
                ..
            }) => self.collect_contract_chain_portable(target, check_opaque, depth + 1, out),
            Some(TypeDef::Contract {
                name: contract_name,
                base,
                is_opaque,
                sealed,
                check_access,
                ..
            }) => {
                if *is_opaque && (!check_opaque || *sealed) {
                    return;
                }
                self.collect_contract_chain_portable(base, check_opaque, depth + 1, out);
                if !out.iter().any(|(n, _)| n == contract_name) {
                    out.push((contract_name.clone(), check_access.clone()));
                }
            }
            Some(TypeDef::Record(rec)) => {
                if let Some((ref check_access, _)) = rec.contract {
                    if rec.is_opaque && (!check_opaque || rec.sealed) {
                        return;
                    }
                    if !out.iter().any(|(n, _)| n == &rec.name) {
                        out.push((rec.name.clone(), check_access.clone()));
                    }
                }
            }
            _ => {}
        }
    }

    /// Returns the portable payload [`PortableTypeExpr`] of a declared ADT
    /// constructor, if `tag` belongs to an in-scope ADT and takes a payload.
    pub(super) fn adt_ctor_payload_type_expr(&self, tag: &str) -> Option<PortableTypeExpr> {
        let adt_name = self.scopes.ctor_to_adt.get(tag)?;
        match self.scopes.type_defs.get(adt_name) {
            Some(TypeDef::Adt(adt)) => adt.constructors.get(tag).cloned().flatten(),
            _ => None,
        }
    }

    fn qualify_portable_type_expr(
        &self,
        pte: PortableTypeExpr,
        self_decl: (&str, &str),
    ) -> PortableTypeExpr {
        match pte {
            PortableTypeExpr::Named(name, args) => {
                let qargs = args
                    .into_iter()
                    .map(|a| self.qualify_portable_type_expr(a, self_decl))
                    .collect();
                let qname = if name == self_decl.0 {
                    String::from(self_decl.1)
                } else if let Some(def) = self.scopes.type_defs.get(&name) {
                    def.qualified_name().to_string()
                } else {
                    name
                };
                PortableTypeExpr::Named(qname, qargs)
            }
            PortableTypeExpr::List(inner) => {
                PortableTypeExpr::List(Box::new(self.qualify_portable_type_expr(*inner, self_decl)))
            }
            PortableTypeExpr::Tuple(xs) => PortableTypeExpr::Tuple(
                xs.into_iter()
                    .map(|x| self.qualify_portable_type_expr(x, self_decl))
                    .collect(),
            ),
            PortableTypeExpr::Record { fields, open } => PortableTypeExpr::Record {
                fields: fields
                    .into_iter()
                    .map(|(k, v)| (k, self.qualify_portable_type_expr(v, self_decl)))
                    .collect(),
                open,
            },
            PortableTypeExpr::Function { arg, ret, effects } => PortableTypeExpr::Function {
                arg: Box::new(self.qualify_portable_type_expr(*arg, self_decl)),
                ret: Box::new(self.qualify_portable_type_expr(*ret, self_decl)),
                effects,
            },
            PortableTypeExpr::Union(xs) => PortableTypeExpr::Union(
                xs.into_iter()
                    .map(|x| self.qualify_portable_type_expr(x, self_decl))
                    .collect(),
            ),
            PortableTypeExpr::Intersection(xs) => PortableTypeExpr::Intersection(
                xs.into_iter()
                    .map(|x| self.qualify_portable_type_expr(x, self_decl))
                    .collect(),
            ),
            PortableTypeExpr::Neg(inner) => {
                PortableTypeExpr::Neg(Box::new(self.qualify_portable_type_expr(*inner, self_decl)))
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => PortableTypeExpr::Constrained {
                constraints,
                has_fields: has_fields
                    .into_iter()
                    .map(|hf| crate::compiler::interface::PortableHasFieldsConstraint {
                        var: hf.var,
                        fields: hf
                            .fields
                            .into_iter()
                            .map(|(k, v)| (k, self.qualify_portable_type_expr(v, self_decl)))
                            .collect(),
                    })
                    .collect(),
                ty: Box::new(self.qualify_portable_type_expr(*ty, self_decl)),
            },
            other => other,
        }
    }

    pub(super) fn register_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
    ) -> Result<String, Syntax> {
        let qualified_name = self.qualify_type_name(&td.name);
        self.register_type_decl_with_qname(td, span, &qualified_name)?;
        Ok(qualified_name)
    }

    pub(super) fn register_type_decl_with_qname(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
        qualified_name: &str,
    ) -> Result<(), Syntax> {
        if crate::common::is_reserved_builtin_type_name(&td.name) {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in primitive type `{}`", td.name),
                span,
            ));
        }
        if self.scopes.decl_scope_depth == 0 {
            if let Some(frame) = self.scopes.local_declared_types_stack.last_mut() {
                frame.insert(td.name.clone());
            }
        }
        let qualified_name = String::from(qualified_name);
        let self_decl = (td.name.as_str(), qualified_name.as_str());
        let def = match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut constructors = BTreeMap::new();
                let mut ctor_order = Vec::with_capacity(variants.len());
                for v in variants {
                    let portable = v.payload.as_ref().map(|p| {
                        self.qualify_portable_type_expr(
                            PortableTypeExpr::from_spanned(p, &td.params),
                            self_decl,
                        )
                    });
                    constructors.insert(v.name.clone(), portable);
                    ctor_order.push(v.name.clone());
                    self.insert_scoped_ctor_to_adt(v.name.clone(), td.name.clone());
                }
                TypeDef::Adt(AdtDef {
                    name: td.name.clone(),
                    qualified_name: qualified_name.clone(),
                    param_count: td.params.len(),
                    constructors,
                    ctor_order,
                    is_opaque: td.is_opaque,
                    sealed: false,
                })
            }
            TypeDeclBody::Alias(target) => TypeDef::Alias {
                name: td.name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: td.params.len(),
                target: self.qualify_portable_type_expr(
                    PortableTypeExpr::from_spanned(target, &td.params),
                    self_decl,
                ),
                is_opaque: td.is_opaque,
                sealed: false,
            },
            TypeDeclBody::Contract {
                base,
                check_sym,
                check_field_name,
                ..
            } => TypeDef::Contract {
                name: td.name.clone(),
                qualified_name: qualified_name.clone(),
                param_count: td.params.len(),
                base: self.qualify_portable_type_expr(
                    PortableTypeExpr::from_spanned(base, &td.params),
                    self_decl,
                ),
                is_opaque: td.is_opaque,
                sealed: false,
                check_access: DictAccess::Local(*check_sym),
                check_field_name: check_field_name.clone(),
                kind: ContractKind::Fn,
            },
            TypeDeclBody::Record { fields, contract } => {
                let portable_fields = fields
                    .iter()
                    .map(|(k, fte)| {
                        (
                            k.clone(),
                            self.qualify_portable_type_expr(
                                PortableTypeExpr::from_spanned(fte, &td.params),
                                self_decl,
                            ),
                        )
                    })
                    .collect();
                TypeDef::Record(super::RecordDef {
                    name: td.name.clone(),
                    qualified_name: qualified_name.clone(),
                    param_count: td.params.len(),
                    fields: portable_fields,
                    is_opaque: td.is_opaque,
                    sealed: false,
                    contract: contract.as_ref().map(|c| {
                        (DictAccess::Local(c.check_sym), c.check_field_name.clone())
                    }),
                })
            }
        };
        self.insert_scoped_canonical_type_def(qualified_name, def.clone());
        self.insert_scoped_type_def(td.name.clone(), def);
        Ok(())
    }

    fn portable_alias_has_cycle(
        &self,
        te: &PortableTypeExpr,
        visiting: &mut HashSet<String>,
        acyclic: &mut HashSet<String>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return true;
        }
        *budget -= 1;
        match te {
            PortableTypeExpr::Named(name, args) => {
                let def = if name.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                    self.lookup_canonical_type_def(name)
                } else {
                    self.scopes
                        .type_defs
                        .get(name)
                        .or_else(|| self.lookup_canonical_type_def(name))
                };
                if let Some(
                    TypeDef::Alias {
                        qualified_name,
                        target,
                        ..
                    }
                    | TypeDef::Contract {
                        qualified_name,
                        base: target,
                        ..
                    },
                ) = def
                {
                    if visiting.contains(qualified_name) {
                        return true;
                    }
                    if !acyclic.contains(qualified_name) {
                        visiting.insert(qualified_name.clone());
                        let has_cycle =
                            self.portable_alias_has_cycle(target, visiting, acyclic, budget);
                        visiting.remove(qualified_name);
                        if has_cycle {
                            return true;
                        }
                        acyclic.insert(qualified_name.clone());
                    }
                }
                args.iter()
                    .any(|arg| self.portable_alias_has_cycle(arg, visiting, acyclic, budget))
            }
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                self.portable_alias_has_cycle(inner, visiting, acyclic, budget)
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => xs
                .iter()
                .any(|x| self.portable_alias_has_cycle(x, visiting, acyclic, budget)),
            PortableTypeExpr::Record { fields, .. } => fields
                .iter()
                .any(|(_, v)| self.portable_alias_has_cycle(v, visiting, acyclic, budget)),
            PortableTypeExpr::Function { arg, ret, .. } => {
                self.portable_alias_has_cycle(arg, visiting, acyclic, budget)
                    || self.portable_alias_has_cycle(ret, visiting, acyclic, budget)
            }
            PortableTypeExpr::Constrained { ty, has_fields, .. } => {
                has_fields.iter().any(|hf| {
                    hf.fields
                        .iter()
                        .any(|(_, v)| self.portable_alias_has_cycle(v, visiting, acyclic, budget))
                }) || self.portable_alias_has_cycle(ty, visiting, acyclic, budget)
            }
            _ => false,
        }
    }

    pub(super) fn validate_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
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
        res?;
        if matches!(
            &td.body,
            TypeDeclBody::Alias(_) | TypeDeclBody::Contract { .. }
        ) {
            if let Some(
                TypeDef::Alias {
                    qualified_name,
                    target,
                    ..
                }
                | TypeDef::Contract {
                    qualified_name,
                    base: target,
                    ..
                },
            ) = self.scopes.type_defs.get(&td.name)
            {
                let mut visiting = HashSet::new();
                visiting.insert(qualified_name.clone());
                let mut acyclic = HashSet::new();
                let mut budget = 1024usize;
                if self.portable_alias_has_cycle(target, &mut visiting, &mut acyclic, &mut budget) {
                    if matches!(&td.body, TypeDeclBody::Contract { .. }) {
                        return Err(Syntax::error(
                            &format!("Cyclic contract type `{}` detected", td.name),
                            span,
                        ));
                    }
                    return Err(Syntax::error(
                        &format!(
                            "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                            td.name, td.name
                        ),
                        span,
                    ));
                }
            }
        }
        Ok(())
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
                        if let Some(tag) = self.effects.effect_tags_by_name.get(other) {
                            tags.insert(tag.clone());
                        } else if let Some(expanded) = self.effects.effect_aliases.get(other) {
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
        self.insert_scoped_effect_alias(name.to_string(), expanded);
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
        let mut dummy_handles: HashSet<u64> = HashSet::new();

        // Propagate effects from concrete deferred smartmatches without ever
        // mutating outer `smartmatch_stack` frames while inside speculative
        // backtracking (`trail_depth > 0`), so rollback cannot lose deferred `~~`.
        if self.arena.trail_depth == 0 {
            self.drain_all_concrete_smartmatches()?;
            let (eff_tags, _) = self.flatten_effect_row(eff);
            escaping_tags.extend(eff_tags);
            for frame in &self.traits.smartmatch_stack {
                for sm in frame {
                    let (sm_tags, _) = self.flatten_effect_row(&sm.eff);
                    escaping_tags.extend(sm_tags);
                    self.collect_effect_handles_and_fn_tags(
                        &sm.lhs_ty,
                        &mut dummy_handles,
                        &mut escaping_tags,
                        0,
                    );
                    self.collect_effect_handles_and_fn_tags(
                        &sm.rhs_ty,
                        &mut dummy_handles,
                        &mut escaping_tags,
                        0,
                    );
                }
            }
        } else {
            let all_pending: Vec<super::traits::DeferredSmartMatch> = self
                .traits
                .smartmatch_stack
                .iter()
                .flat_map(|frame| frame.iter().cloned())
                .collect();
            let probe_mark = self.begin_trail();
            let mut probe_wanted = Vec::new();
            let probe_res =
                self.drain_resolved_smartmatches(all_pending, &mut probe_wanted, true);
            match probe_res {
                Ok(still_pending) => {
                    let (eff_tags, _) = self.flatten_effect_row(eff);
                    escaping_tags.extend(eff_tags);
                    for sm in &still_pending {
                        let (sm_tags, _) = self.flatten_effect_row(&sm.eff);
                        escaping_tags.extend(sm_tags);
                        self.collect_effect_handles_and_fn_tags(
                            &sm.lhs_ty,
                            &mut dummy_handles,
                            &mut escaping_tags,
                            0,
                        );
                        self.collect_effect_handles_and_fn_tags(
                            &sm.rhs_ty,
                            &mut dummy_handles,
                            &mut escaping_tags,
                            0,
                        );
                    }
                    self.rollback_trail(probe_mark);
                }
                Err(err) => {
                    self.rollback_trail(probe_mark);
                    return Err(err);
                }
            }
        }

        self.collect_effect_handles_and_fn_tags(
            result_ty,
            &mut returned_handles,
            &mut escaping_tags,
            0,
        );
        for sym in pre_mut_syms {
            if let Some(sch) = self.scopes.env.get(sym) {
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
                if let Some(parent) = self.effects.effect_scope_stack.last_mut() {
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
            contract: Some(c), ..
        } = &td.body
        {
            let mut skolem_args = Vec::with_capacity(td.params.len());
            for idx in 0..td.params.len() {
                skolem_args.push(self.fresh_skolem(&format!("c{}", idx)));
            }
            let qname = self
                .scopes
                .type_defs
                .get(&td.name)
                .map(|def| def.qualified_name().to_string())
                .unwrap_or_else(|| td.name.clone());
            let rec_ty = Ty::Named(qname, skolem_args);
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
            self.traits.trait_plan.contract_defs.insert(c.check_sym, ContractKind::Fn);
            self.scopes.env.insert(c.check_sym, Scheme::mono(Ty::Unit));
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

        self.traits.trait_plan.contract_defs.insert(*check_sym, kind);
        let mut contract_qname: Option<String> = None;
        if let Some(TypeDef::Contract {
            qualified_name,
            kind: ref mut k,
            ..
        }) = self.scopes.type_defs.get_mut(&td.name)
        {
            *k = kind;
            contract_qname = Some(qualified_name.clone());
        }
        if let Some(qname) = contract_qname {
            if let Some(TypeDef::Contract { kind: ref mut k, .. }) =
                self.scopes.canonical_type_defs.get_mut(&qname)
            {
                *k = kind;
            }
        }
        // Bind `check_sym` so module export records include `__contract_*` cleanly.
        self.scopes.env.insert(*check_sym, Scheme::mono(Ty::Unit));
        Ok(())
    }

    /// Instantiates a declared nominal `record Name = { ... }` with fresh type
    /// parameters, returning `(expected_fields, record_struct_ty, nominal_result_ty, contract_checks)`.
    pub(super) fn instantiate_record_def(
        &mut self,
        name: &str,
        span: &Span,
    ) -> Result<InstantiatedRecord, Syntax> {
        let rec = match self.scopes.type_defs.get(name) {
            Some(TypeDef::Record(def)) => def.clone(),
            _ => {
                if self.scopes.ctor_to_adt.contains_key(name) {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot use record update syntax `{{ ..base, ... }}` on ADT variant `{}`; match the variant and construct a new `{} {{ ... }}`",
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
        let mut fresh_args = Vec::with_capacity(rec.param_count);
        for _ in 0..rec.param_count {
            fresh_args.push(self.fresh_ty_var(VarKind::Any));
        }
        let mut field_map = BTreeMap::new();
        for (fname, fte) in &rec.fields {
            field_map.insert(
                fname.clone(),
                self.resolve_portable_type_expr(fte, &fresh_args, None, span)?,
            );
        }
        let struct_ty = Ty::Record(FieldRow::from_fields(field_map.clone(), None));
        let result_ty = Ty::Named(rec.qualified_name.clone(), fresh_args);
        let checks = match rec.contract {
            Some((access, _)) => vec![(rec.name, access)],
            None => Vec::new(),
        };
        Ok((field_map, struct_ty, result_ty, checks))
    }

    /// Instantiates either a declared `record Name = { ... }` OR a struct-variant
    /// ADT constructor (`type T = | Name { ... }`) for construction and pattern
    /// destructuring, returning `(expected_fields, payload_struct_ty, result_ty, checks, is_struct_variant)`.
    #[allow(clippy::type_complexity)]
    pub(super) fn instantiate_record_or_struct_variant(
        &mut self,
        name: &str,
        span: &Span,
    ) -> Result<(BTreeMap<String, Ty>, Ty, Ty, Vec<(String, DictAccess)>, bool), Syntax> {
        if matches!(self.scopes.type_defs.get(name), Some(TypeDef::Record(_))) {
            let (fields, struct_ty, result_ty, checks) = self.instantiate_record_def(name, span)?;
            return Ok((fields, struct_ty, result_ty, checks, false));
        }
        if let Some((payload_ty, adt_ty, is_nullary)) = self.instantiate_adt_ctor(name, span)? {
            if !is_nullary {
                if let Ty::Record(row) = self.prune_ty(&payload_ty) {
                    let (field_map, tail) = self.flatten_field_row(&row);
                    if tail.is_none() {
                        let checks = self
                            .adt_ctor_payload_type_expr(name)
                            .map(|te| self.contract_chain_for_portable_type_expr(&te, true))
                            .unwrap_or_default();
                        return Ok((field_map, payload_ty, adt_ty, checks, true));
                    }
                }
            }
            return Err(Syntax::error(
                &format!(
                    "Variant constructor `{}` does not have named record fields; use `{} x` instead of `{} {{ ... }}`",
                    name, name, name
                ),
                span,
            ));
        }
        if let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(name) {
            if adt.is_opaque && adt.sealed {
                return Err(Syntax::error(
                    &format!(
                        "Cannot construct or pattern-match opaque type `{}` outside its defining module",
                        adt.name
                    ),
                    span,
                ));
            }
        }
        Err(Syntax::error(
            &format!(
                "Unknown record type or struct variant `{}`; declare `record {} = {{ ... }}` or `type T = | {} {{ ... }}` first",
                name, name, name
            ),
            span,
        ))
    }

    /// Returns the set of ADT variant constructor names in the active lexical
    /// scope (used by Maranget exhaustiveness to lower struct-variant record
    /// patterns like `Circle { radius }` to `Label("Circle", Record(...))`).
    pub(super) fn struct_variant_ctor_names(&self) -> HashSet<String> {
        self.scopes
            .ctor_to_adt
            .keys()
            .filter(|name| self.is_struct_variant_ctor(name))
            .cloned()
            .collect()
    }

    /// Maps in-scope nominal `record` surface names to their canonical
    /// qualified names so Maranget exhaustiveness preserves nominal record
    /// identity (including aliased imports) without erasing `A { .. }` to `{ .. }`.
    pub(super) fn nominal_record_qnames(&self) -> HashMap<String, String> {
        self.scopes
            .type_defs
            .iter()
            .filter_map(|(local_name, def)| match def {
                TypeDef::Record(rdef) => Some((local_name.clone(), rdef.qualified_name.clone())),
                _ => None,
            })
            .collect()
    }

    /// Returns `true` when `name` refers to an ADT variant constructor (not a
    /// `record` declaration) in the active lexical scope.
    pub(super) fn is_struct_variant_ctor(&self, name: &str) -> bool {
        !matches!(self.scopes.type_defs.get(name), Some(TypeDef::Record(_)))
            && self.scopes.ctor_to_adt.contains_key(name)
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
        let adt_name = match self.scopes.ctor_to_adt.get(tag) {
            Some(name) => name.clone(),
            None => return Ok(None),
        };
        let adt = match self.scopes.type_defs.get(&adt_name) {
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
        let mut param_tys = Vec::with_capacity(adt.param_count);
        for _ in 0..adt.param_count {
            param_tys.push(self.fresh_ty_var(VarKind::Any));
        }
        let payload_opt = adt.constructors.get(tag).cloned().flatten();
        let is_nullary = payload_opt.is_none();
        let payload_ty = match payload_opt {
            Some(te) => self.resolve_portable_type_expr(&te, &param_tys, None, span)?,
            None => Ty::Unit,
        };
        Ok(Some((
            payload_ty,
            Ty::Named(adt.qualified_name, param_tys),
            is_nullary,
        )))
    }

    /// Instantiates all constructors of an ADT OR declared fields of a nominal
    /// `record` for Maranget exhaustiveness checking (`exhaust::check_match`).
    /// Sealed `opaque` ADTs and records return `None` so external `match`
    /// expressions treat them as opaque without leaking internal structure.
    pub(super) fn resolve_adt_ctors_for_exhaust(
        &mut self,
        type_name: &str,
        type_args: &[Ty],
    ) -> Option<crate::compiler::exhaust::ExhaustTypeInfo> {
        let dummy_span = Span::point(&crate::common::Source::source(""), 0);
        match self.lookup_canonical_type_def(type_name).cloned()? {
            TypeDef::Adt(adt) => {
                if (adt.is_opaque && adt.sealed) || adt.param_count != type_args.len() {
                    return None;
                }
                let mut out = Vec::with_capacity(adt.ctor_order.len());
                for ctor_name in &adt.ctor_order {
                    let payload_opt = adt.constructors.get(ctor_name).cloned().flatten();
                    let is_nullary = payload_opt.is_none();
                    let payload_ty = match payload_opt {
                        Some(te) => match self
                            .resolve_portable_type_expr(&te, type_args, None, &dummy_span)
                        {
                            Ok(t) => self.resolve_ty(&t),
                            Err(_) => return None,
                        },
                        None => Ty::Unit,
                    };
                    out.push((ctor_name.clone(), payload_ty, is_nullary));
                }
                Some(crate::compiler::exhaust::ExhaustTypeInfo::Adt(out))
            }
            TypeDef::Record(rec) => {
                if (rec.is_opaque && rec.sealed) || rec.param_count != type_args.len() {
                    return None;
                }
                let mut fields = BTreeMap::new();
                for (fname, fte) in &rec.fields {
                    let fty = match self
                        .resolve_portable_type_expr(fte, type_args, None, &dummy_span)
                    {
                        Ok(t) => self.resolve_ty(&t),
                        Err(_) => return None,
                    };
                    fields.insert(fname.clone(), fty);
                }
                Some(crate::compiler::exhaust::ExhaustTypeInfo::Record(fields))
            }
            _ => None,
        }
    }

    /// Resolves `ty` for Maranget exhaustiveness checking, projecting any
    /// unbound `HasFields`-constrained type variable to an open structural
    /// `Ty::Record` so polymorphic record matches stay exhaustively checked.
    pub(super) fn resolve_ty_for_exhaust(&self, ty: &Ty) -> Ty {
        let resolved = self.resolve_ty(ty);
        if let Ty::Var(id) = resolved {
            if let Some(rc) = self.record_constraint_of(id) {
                let fields: BTreeMap<String, Ty> = rc
                    .fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.resolve_ty(v)))
                    .collect();
                return Ty::Record(FieldRow::from_fields(fields, Some(RowVarId(0))));
            }
        }
        resolved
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
            | Base::Trait(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => true,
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

/// Returns `true` if `target` appears inside an explicit `Pattern::Typed(...)`
/// annotation within `pat`.
pub(super) fn pattern_sym_has_ann(pat: &Pattern<UniqueSymbol>, target: UniqueSymbol) -> bool {
    fn walk(pat: &Pattern<UniqueSymbol>, target: UniqueSymbol, under_ann: bool) -> bool {
        match pat {
            Pattern::Symbol(s) => under_ann && *s == target,
            Pattern::Label(_, inner) => walk(&inner.item, target, under_ann),
            Pattern::Tuple(xs) => xs.iter().any(|x| walk(&x.item, target, under_ann)),
            Pattern::List { head, rest } => {
                head.iter().any(|x| walk(&x.item, target, under_ann))
                    || rest
                        .as_ref()
                        .is_some_and(|r| walk(&r.item, target, under_ann))
            }
            Pattern::Record { fields, .. } => {
                fields.iter().any(|(_, p)| walk(&p.item, target, under_ann))
            }
            Pattern::Typed(inner, _) => walk(&inner.item, target, true),
            Pattern::As(alias, inner) => {
                (under_ann && alias.item == target) || walk(&inner.item, target, under_ann)
            }
            Pattern::Wildcard | Pattern::Lit(_) => false,
        }
    }
    walk(pat, target, false)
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
