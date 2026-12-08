use crate::{
    common::{
        span::{Span, Spanned},
        ty::{EffectRow, EffectTag, FieldRow, Scheme, Ty, VarKind},
    },
    compat::*,
    compiler::syntax::Syntax,
    construct::{
        symbol::UniqueSymbol,
        tree::{
            Base, HandleArmMatch, Pattern, ProtocolDecl, TypeDecl, TypeDeclBody, TypeEffectTail,
            TypeExpr, SST,
        },
    },
};

use super::{AdtDef, ProtocolDef, TypeDef, Unifier};

impl Unifier {
    /// Lowers a surface [`TypeExpr`] annotation into a unification [`Ty`],
    /// sharing lowercase type variables (`a`, `b`) within the current lexical
    /// annotation scope.
    pub(super) fn resolve_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<Ty, Syntax> {
        match &te.item {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::Int => Ok(Ty::Int),
            TypeExpr::Float => Ok(Ty::Float),
            TypeExpr::Bool => Ok(Ty::Bool),
            TypeExpr::String => Ok(Ty::String),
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
                    None => self.fresh_effect_row(),
                    Some(eff_spec) => {
                        let mut tags = BTreeSet::new();
                        for name in &eff_spec.tags {
                            let tag = match name.as_str() {
                                "Condition" => EffectTag::condition(),
                                "Warning" => EffectTag::warning(),
                                other => self.effect_tags_by_name.get(other).cloned().ok_or_else(
                                    || {
                                        Syntax::error(
                                            &format!(
                                                "Unknown effect `{}` in type annotation (declare `effect {}` first)",
                                                other, other
                                            ),
                                            &te.span,
                                        )
                                    },
                                )?,
                            };
                            tags.insert(tag);
                        }
                        let tail = match eff_spec.tail {
                            TypeEffectTail::Closed => None,
                            TypeEffectTail::OpenAnon => Some(self.fresh_effect_row_var()),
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
            TypeExpr::Named(name, args) if name == "Bytes" && args.is_empty() => Ok(Ty::Bytes),
            TypeExpr::Named(name, args) if name == "F64Array" && args.is_empty() => {
                Ok(Ty::FloatArray)
            }
            TypeExpr::Named(name, args) if name == "Regex" && args.is_empty() => Ok(Ty::Regex),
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
                            "Unknown type `{}` (built-in types are Int, Float, Bool, String, (), [T], (A, B), {{ k: T }}, A -> B, or declare `type {} = ...`)",
                            name, name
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
                    TypeDef::Alias { params, target } => {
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
                        if self.alias_depth >= 32 {
                            return Err(Syntax::error(
                                &format!(
                                    "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                    name, name
                                ),
                                &te.span,
                            ));
                        }
                        let mut resolved = Vec::with_capacity(args.len());
                        for arg in args {
                            resolved.push(self.resolve_type_expr(arg)?);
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
                }
            }
            TypeExpr::Union(members) => {
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_type_expr(m)?);
                }
                Ok(Ty::union(resolved))
            }
        }
    }

    pub(super) fn register_type_decl(&mut self, td: &TypeDecl, span: &Span) -> Result<(), Syntax> {
        if matches!(
            td.name.as_str(),
            "Int" | "Float" | "Rat" | "Bool" | "String" | "Bytes" | "F64Array" | "Regex" | "Map" | "Set"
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

    pub(super) fn validate_type_decl(&mut self, td: &TypeDecl, _span: &Span) -> Result<(), Syntax> {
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
        };
        self.pop_ann_scope();
        res
    }

    pub(super) fn infer_protocol(&mut self, decl: &ProtocolDecl<UniqueSymbol>) -> Result<(), Syntax> {
        let id = self.next_protocol_id;
        self.next_protocol_id += 1;

        let mut method_defs = Vec::with_capacity(decl.methods.len());
        for m in &decl.methods {
            self.level += 1;
            self.push_ann_scope(HashMap::new());
            let resolved = self.resolve_type_expr(&m.ty);
            self.pop_ann_scope();
            let resolved = match resolved {
                Ok(ty) => ty,
                Err(err) => {
                    self.level -= 1;
                    return Err(err);
                }
            };
            if !matches!(self.prune_ty(&resolved), Ty::Function { .. }) {
                self.level -= 1;
                return Err(Syntax::error(
                    &format!(
                        "Protocol method `{}.{}` must have a function type (e.g. `a -> String`), found `{}`",
                        decl.name,
                        m.name,
                        self.resolve_ty(&resolved)
                    ),
                    &m.ty.span,
                ));
            }
            self.level -= 1;
            let scheme = self.generalize_checked(&resolved, &m.ty.span)?;
            self.env.insert(m.sym.item, scheme);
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
            Scheme::mono(Ty::ProtocolHandle {
                id,
                name: decl.name.clone(),
            }),
        );
        Ok(())
    }

    pub(super) fn resolve_extend_target_ty(&mut self, target: &str) -> Result<Ty, Syntax> {
        match target {
            "Int" => Ok(Ty::Int),
            "Float" => Ok(Ty::Float),
            "Rat" => Ok(Ty::Rat),
            "Bool" => Ok(Ty::Bool),
            "String" => Ok(Ty::String),
            "Bytes" => Ok(Ty::Bytes),
            "F64Array" => Ok(Ty::FloatArray),
            "Regex" => Ok(Ty::Regex),
            "Unit" => Ok(Ty::Unit),
            "List" => Ok(Ty::List(Box::new(self.fresh_skolem("a")))),
            "Map" => Ok(Ty::Map(
                Box::new(self.fresh_skolem("k")),
                Box::new(self.fresh_skolem("v")),
            )),
            "Set" => Ok(Ty::Set(Box::new(self.fresh_skolem("a")))),
            "Record" => Ok(Ty::Record(self.fresh_skolem_field_row("Record"))),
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
                    return Ok(Ty::Named(adt.name, params));
                }
                if let Some((_, adt_ty, _)) = self.instantiate_adt_ctor(other)? {
                    return Ok(adt_ty);
                }
                Ok(Ty::Variant(FieldRow::Extend {
                    label: other.to_string(),
                    ty: Box::new(self.fresh_ty_var(VarKind::Any)),
                    tail: Box::new(FieldRow::Empty),
                }))
            }
        }
    }

    pub(super) fn infer_extend(
        &mut self,
        target: &str,
        target_span: &Span,
        protocol: &Spanned<SST>,
        methods: &[(String, Spanned<SST>)],
        eff: &EffectRow,
        span: &Span,
    ) -> Result<(), Syntax> {
        let proto_ty = self.infer(protocol, eff)?;
        let proto_id = match self.prune_ty(&proto_ty) {
            Ty::ProtocolHandle { id, .. } => id,
            other => {
                return Err(Syntax::error(
                    &format!(
                        "Expected a protocol handle after `with`, found `{}`",
                        self.resolve_ty(&other)
                    ),
                    &protocol.span,
                ))
            }
        };
        let proto_def = self.protocols.get(&proto_id).cloned().ok_or_else(|| {
            Syntax::error("Unknown protocol handle in `extend`", &protocol.span)
        })?;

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

            self.push_ann_scope(HashMap::new());
            let sig_ty = self.resolve_type_expr(sig_te);
            self.pop_ann_scope();
            let sig_ty = sig_ty?;

            let (sig_arg, sig_ret, sig_eff) = match self.prune_ty(&sig_ty) {
                Ty::Function { arg, ret, effect } => (*arg, *ret, effect),
                _ => unreachable!("Protocol methods are validated to be functions"),
            };
            self.unify(&sig_arg, &target_ty, target_span)?;

            let impl_ty = self.infer(m_expr, eff)?;
            let expected_fn = Ty::Function {
                arg: Box::new(sig_arg),
                ret: Box::new(sig_ret),
                effect: sig_eff,
            };
            self.unify(&impl_ty, &expected_fn, &m_expr.span)?;
        }

        Ok(())
    }

    /// Instantiates a declared ADT constructor with fresh type parameters,
    /// returning `Some((payload_ty, adt_ty, is_nullary))` or `None` if `tag` is
    /// an unbound open nominal label.
    pub(super) fn instantiate_adt_ctor(&mut self, tag: &str) -> Result<Option<(Ty, Ty, bool)>, Syntax> {
        let adt_name = match self.ctor_to_adt.get(tag) {
            Some(name) => name.clone(),
            None => return Ok(None),
        };
        let adt = match self.type_defs.get(&adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return Ok(None),
        };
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
    pub(super) fn resolve_adt_ctors_for_exhaust(
        &mut self,
        adt_name: &str,
        type_args: &[Ty],
    ) -> Option<Vec<(String, Ty, bool)>> {
        let adt = match self.type_defs.get(adt_name) {
            Some(TypeDef::Adt(def)) => def.clone(),
            _ => return None,
        };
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
/// cannot allocate mutable cells or raise algebraic effects.
pub(super) fn is_non_expansive(sst: &Spanned<SST>) -> bool {
    match &sst.item {
        SST::ScopedLambda(_) => true,
        SST::ScopedModule(sm) => is_non_expansive(&sm.body),
        SST::ScopedHandle(_) | SST::ScopedRestart(_) | SST::ScopedDefer(_) => false,
        SST::Base(base) => match base {
            Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::Builtin(_)
            | Base::TypeDecl(_)
            | Base::Protocol(_) => true,
            Base::TypeAscribe(e, _) => is_non_expansive(e),
            Base::Tuple(xs) | Base::List(xs) => xs.iter().all(is_non_expansive),
            Base::Record(fs) => fs.iter().all(|(_, v)| is_non_expansive(v)),
            Base::RecordUpdate(base, fs) => {
                is_non_expansive(base) && fs.iter().all(|(_, v)| is_non_expansive(v))
            }
            Base::Call(f, a) => {
                matches!(&f.item, SST::Base(Base::Label(_, _))) && is_non_expansive(a)
            }
            Base::Block(stmts) => stmts.iter().all(|s| match &s.item {
                SST::Base(Base::Assign(_, rhs)) => is_non_expansive(rhs),
                _ => is_non_expansive(s),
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
        Pattern::Record(fs) => fs.iter().any(|(_, p)| pattern_has_mut(&p.item, muts)),
        Pattern::Typed(inner, _) => pattern_has_mut(&inner.item, muts),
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
        Pattern::Record(fs) => {
            for (_, p) in fs {
                collect_bound_schemes(p, unifier, out);
            }
        }
        Pattern::Typed(inner, _) => collect_bound_schemes(inner, unifier, out),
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
