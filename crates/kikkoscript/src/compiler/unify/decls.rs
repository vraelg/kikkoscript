use crate::{
    common::{
        Builtin, Lit, Span, SpanKey, Spanned,
        EffectRow, EffectTag, FieldRow, RecordConstraint, RowVarId, Scheme, Ty, TyVarId, VarKind,
    },
    compat::*,
    compiler::{
        interface::{
            PortableConst, PortableEffectRow, PortableEffectTail, PortableTypeExpr,
            MAX_RECORD_DEFAULT_DEPTH, MAX_RECORD_DEFAULT_NODES,
        },
        syntax::Syntax,
    },
    construct::{
        symbol::{SharedSymbol, UniqueSymbol},
        tree::{
            Base, BinOp, HandleArmKind, HandleArmMatch, Pattern, ScopedModule, TypeDecl,
            TypeDeclBody, TypeEffectTail, TypeExpr, UnaryOp, SST,
        },
    },
};

use super::{
    traits::{ContractCheck, ContractScalarKind},
    AdtDef, ContractKind, DictAccess, TyVarState, TypeDef, Unifier,
};

type InstantiatedRecord = (BTreeMap<String, Ty>, Ty, Ty, Vec<ContractCheck>);
type ResolvedNamedRecord = (BTreeMap<String, Ty>, bool);
pub(super) type PendingBlockRecordDecls<'a> =
    HashMap<String, (&'a TypeDecl<Spanned<SST>, UniqueSymbol>, &'a Span)>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParamDelivery {
    UnconditionalProduct,
    CoLocatedBranch,
    None,
}

/// Per-escape-check cache holding memoized nominal handle-delivery modes and
/// the lazily precomputed set of externally accessible non-opaque ADT
/// `qualified_name`s, turning per-ADT visibility checks from `O(N^2)` into
/// amortized `O(1)` while metering every table entry against `MAX_UNIFY_STEPS`.
#[derive(Default)]
struct EscapeDeliveryCache {
    modes: HashMap<String, Vec<ParamDelivery>>,
    accessible_adts: Option<HashSet<String>>,
}

struct EscapeScanCtx<'a, 'b> {
    fn_tags: &'a mut HashSet<u64>,
    visited: &'a mut HashSet<(TyVarId, bool)>,
    visited_row: &'a mut HashSet<(RowVarId, bool)>,
    visited_named: &'a mut HashSet<String>,
    delivery_memo: &'a mut EscapeDeliveryCache,
    adt_vis: &'a super::AdtEscapeVisibility<'b>,
    unify_steps: &'a mut usize,
    span: &'a Span,
}

macro_rules! define_builtin_nominal_type_names {
    ($($name:literal),+ $(,)?) => {
        /// Returns `true` if `name` is a built-in language, prelude, or `std.*`
        /// nominal type name (or internal compiler type starting with `"__"`) that
        /// must never match bare-vs-qualified against a provenance-qualified user shadow.
        pub(in crate::compiler::unify) fn is_builtin_nominal_type_name(name: &str) -> bool {
            if name.starts_with("__") || crate::common::is_reserved_builtin_type_name(name) {
                return true;
            }
            matches!(name, $($name)|+)
        }

        #[cfg(test)]
        const BUILTIN_NOMINAL_TYPE_NAMES: &[&str] = &[$($name),+];
    };
}

define_builtin_nominal_type_names!(
    "Option",
    "Result",
    "Ordering",
    "Cond-Msg",
    "Op-Cond",
    "Index-Cond",
    "Byte-Slice-Cond",
    "Unwrap-Err-Cond",
    "Assert-Eq-Cond",
    "Contract-Fail",
    "Token-Tree",
    "Spanned-Token",
    "Token-Node",
    "Json",
    "II",
    "Parse-Node",
    "Span-Node",
    "Parse-Error",
    "Grammar-Opts",
    "Line-Index",
    "Source-Loc",
    "Scan-Span",
    "Span-Diagnostic",
    "Action-Ctx",
    "Span-Action-Ctx",
    "Action-Env-Ctx",
    "Stream-Step",
    "Sink",
    "Ord-Spec",
    "Int-Range",
    "Spec-Problem",
    "Spec-Report",
    "Spec",
    "Keys-Spec",
    "Tcp-Read",
    "Tcp-Read-Str",
    "Tcp-Target",
    "Tcp-Write-Data",
    "Tcp-Write-Req",
    "Tcp-Read-Req",
    "Proc-Cwd",
    "Proc-Stdin",
    "Proc-Req",
    "Interactive-Proc-Req",
    "Proc-Output",
    "Proc-Error",
    "Fs-Entry-Kind",
    "Fs-Stat",
    "Os-Uid-Info",
    "Dir-Cap",
    "Mktemp-Dir",
    "Dir-Path",
    "Write-Opts",
    "Dir-Write-Data",
    "Dir-Write-Req",
    "Dir-Mode-Req",
    "Dir-Symlink-Req",
    "Dir-Rename-Req",
    "Batch-Opts",
    "Dir-Walk-Entry",
    "Task-Handle",
    "Scope-Handle",
    "Async-Queue",
    "Queue",
    "Scope-Token",
    "Coop-Sig",
    "Coop-Fork-Res",
    "Task-State",
    "Coop-Scope",
    "Coop-Step",
    "Restart-Strategy",
    "Child-Policy",
    "Child-Spec",
    "Supervisor-Opts",
    "Child-Outcome",
    "Supervisor-Report",
    "Sup-Event",
    "Child-Slot",
    "Flag-Spec",
    "Opt-Spec",
    "Arg-Spec",
    "Cmd-Info",
    "Cmd-Spec",
    "Parsed-Cli",
    "Cli-Outcome",
    "Term-Key",
    "Term-Event",
    "Dirty-Step",
    "Map-Select-Spec",
    "Map-Selected",
    "Map-Selected-All",
);

impl Unifier {
    /// Lowers a surface [`TypeExpr`] annotation into a unification [`Ty`],
    /// sharing lowercase type variables (`a`, `b`) within the current lexical
    /// annotation scope.
    pub(super) fn resolve_type_expr(&mut self, te: &Spanned<TypeExpr>) -> Result<Ty, Syntax> {
        self.resolve_type_expr_inner(te, 0)
    }

    fn resolve_type_expr_inner(
        &mut self,
        te: &Spanned<TypeExpr>,
        depth: usize,
    ) -> Result<Ty, Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type annotation exceeded maximum nesting depth",
                &te.span,
            ));
        }
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, 1, &te.span)?;
        match &te.item {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::Int => Ok(Ty::Int),
            TypeExpr::Float => Ok(Ty::Float),
            TypeExpr::Bool => Ok(Ty::Bool),
            TypeExpr::String => Ok(Ty::String),
            TypeExpr::Never => Ok(Ty::Never),
            TypeExpr::LitBool(b) => Ok(Ty::singleton_bool(*b)),
            TypeExpr::LitInt(n) => Ok(Ty::singleton_int(*n)),
            TypeExpr::LitString(s) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(s),
                    &te.span,
                )?;
                Ok(Ty::singleton_str(s.as_str()))
            }
            TypeExpr::LitKeyword(k) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(k),
                    &te.span,
                )?;
                Ok(Ty::singleton_keyword(k.as_str()))
            }
            TypeExpr::Neg(inner) => {
                let res = Ty::neg(self.resolve_type_expr_inner(inner, depth + 1)?);
                self.charge_ty_nodes(&res, &te.span)?;
                Ok(res)
            }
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
                        &self.arena.ty_vars,
                        &self.arena.row_vars,
                        &mut self.limits.resolve_type_budget,
                        &te.span,
                    )?;
                    return Ok(ty.clone());
                }
                let fresh = self.fresh_ty_var(VarKind::Any);
                self.insert_ann_var(*sym, fresh.clone());
                Ok(fresh)
            }
            TypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(self.resolve_type_expr_inner(elem, depth + 1)?);
                }
                Ok(Ty::Tuple(out))
            }
            TypeExpr::List(inner) => {
                let mut cur = inner.as_ref();
                let mut list_count = 1usize;
                let mut cur_depth = depth + 1;
                while let TypeExpr::List(next) = &cur.item {
                    if cur_depth > super::MAX_TY_WALK_DEPTH {
                        return Err(Syntax::error(
                            "Type annotation exceeded maximum nesting depth",
                            &cur.span,
                        ));
                    }
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        1,
                        &cur.span,
                    )?;
                    cur = next.as_ref();
                    list_count += 1;
                    cur_depth += 1;
                }
                let mut ty = self.resolve_type_expr_inner(cur, cur_depth)?;
                for _ in 0..list_count {
                    ty = Ty::List(Box::new(ty));
                }
                Ok(ty)
            }
            TypeExpr::Record { fields, open } => {
                let mut map = BTreeMap::new();
                for (name, fty) in fields {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(name),
                        &te.span,
                    )?;
                    map.insert(name.clone(), self.resolve_type_expr_inner(fty, depth + 1)?);
                }
                if *open && !self.limits.resolve_open_record_as_row {
                    return self
                        .fresh_record_var_checked(RecordConstraint::from_fields(map), &te.span);
                }
                let tail = if *open {
                    Some(self.fresh_field_row_var())
                } else {
                    None
                };
                Ok(Ty::Record(FieldRow::from_fields(map, tail)))
            }
            TypeExpr::Function { arg, ret, effects } => {
                let arg_ty = self.resolve_type_expr_inner(arg, depth + 1)?;
                let ret_ty = self.resolve_type_expr_inner(ret, depth + 1)?;
                let eff_row = match effects {
                    // Design 3: annotated function arrows `A -> B` with no `can`
                    // clause are strictly pure (`EffectRow::Empty`). Unannotated
                    // functions remain freely inferred and effect-polymorphic.
                    None => EffectRow::Empty,
                    Some(eff_spec) => {
                        self.debit_effect_tag_names_cost(&eff_spec.tags, &te.span)?;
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
                                    self.insert_ann_eff(sym, fresh);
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
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(name),
                    &te.span,
                )?;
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
                    resolved.push(self.resolve_type_expr_inner(a, depth + 1)?);
                }
                crate::common::builtin_type_from_name(name, resolved).ok_or_else(|| {
                    Syntax::error(&format!("Unknown built-in type `{}`", name), &te.span)
                })
            }
            TypeExpr::Named(name, args) => {
                enum NamedAction {
                    Nominal(String),
                    TransparentAlias { is_contract: bool },
                }
                let (qname_cost, action) = {
                    let Some(def) = self.scopes.type_defs.get(name) else {
                        return Err(Syntax::error(
                            &format!(
                                "Unknown type `{}` (built-in types are Int, Float, Bool, String, Keyword, (), List[T], Set[T], Map[K, V], (A, B), {{ k :: T }}, A -> B, or declare `type {} = ...` / `record {} = {{ ... }}`)",
                                name, name, name
                            ),
                            &te.span,
                        ));
                    };
                    Self::record_session_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        name,
                        def,
                    );
                    let (kind_label, param_count, is_transparent, is_contract) = match def {
                        TypeDef::Adt(adt) => ("Type", adt.param_count, false, false),
                        TypeDef::Record(rec) => ("Record", rec.param_count, false, false),
                        TypeDef::Alias { param_count, .. } => ("Type alias", *param_count, true, false),
                        TypeDef::Contract { param_count, .. } => ("Contract type", *param_count, true, true),
                    };
                    let cost = Self::ty_str_cost(def.qualified_name());
                    if args.len() != param_count {
                        return Err(Syntax::error(
                            &format!(
                                "{} `{}` expects {} type argument(s), found {}",
                                kind_label,
                                name,
                                param_count,
                                args.len()
                            ),
                            &te.span,
                        ));
                    }
                    let act = if is_transparent {
                        NamedAction::TransparentAlias { is_contract }
                    } else {
                        NamedAction::Nominal(def.qualified_name().to_string())
                    };
                    (cost, act)
                };
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    qname_cost,
                    &te.span,
                )?;
                let mut resolved = Vec::with_capacity(args.len());
                for arg in args {
                    resolved.push(self.resolve_type_expr_inner(arg, depth + 1)?);
                }
                match action {
                    NamedAction::Nominal(qualified_name) => Ok(Ty::Named(qualified_name, resolved)),
                    NamedAction::TransparentAlias { is_contract } => {
                        if self.limits.alias_depth >= 32 {
                            return Err(if is_contract {
                                Syntax::error(
                                    &format!("Cyclic contract type `{}` detected", name),
                                    &te.span,
                                )
                            } else {
                                Syntax::error(
                                    &format!(
                                        "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                        name, name
                                    ),
                                    &te.span,
                                )
                            });
                        }
                        if depth + 1 > super::MAX_TY_WALK_DEPTH {
                            return Err(Syntax::error(
                                "Type annotation exceeded maximum nesting depth",
                                &te.span,
                            ));
                        }
                        let target = match self.scopes.type_defs.get(name) {
                            Some(TypeDef::Alias { target, .. }) => target.clone(),
                            Some(TypeDef::Contract { base, .. }) => base.clone(),
                            _ => unreachable!("transparent alias disappeared mid-resolution"),
                        };
                        self.limits.alias_depth += 1;
                        let res = self.resolve_portable_type_expr_at_depth(
                            &target,
                            &resolved,
                            None,
                            &te.span,
                            depth + 1,
                        );
                        self.limits.alias_depth -= 1;
                        res
                    }
                }
            }
            TypeExpr::Union(members) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    members.len(),
                    &te.span,
                )?;
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_type_expr_inner(m, depth + 1)?);
                }
                let res = Ty::union(resolved);
                self.charge_ty_nodes(&res, &te.span)?;
                Ok(res)
            }
            TypeExpr::Intersection(members) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    members.len(),
                    &te.span,
                )?;
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_type_expr_inner(m, depth + 1)?);
                }
                let res = Ty::intersection(resolved);
                self.charge_ty_nodes(&res, &te.span)?;
                Ok(res)
            }
            TypeExpr::InferIntersection => Err(Syntax::error(
                "`multi` is only allowed as a standalone function declaration header above `| pat -> body` clauses (e.g. `f :: multi`)",
                &te.span,
            )),
            TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(&c.trait_name),
                        &c.span,
                    )?;
                    if let Some(ref eff_spec) = c.effect {
                        for tag_name in &eff_spec.tags {
                            Self::debit_resolve_type_budget(
                                &mut self.limits.resolve_type_budget,
                                Self::ty_str_cost(tag_name),
                                &c.span,
                            )?;
                        }
                        self.record_session_effect_names(&eff_spec.tags);
                    }
                    let Some((param_count, unpersisted)) = self
                        .traits
                        .trait_defs
                        .get(&c.trait_name)
                        .map(|t| (t.param_count, t.is_unpersisted_session_trait()))
                    else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            &c.span,
                        ));
                    };
                    if unpersisted && !self.scopes.session_dep_capture_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                    }
                    if c.type_vars.len() != param_count {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                param_count,
                                c.type_vars.len()
                            ),
                            &c.span,
                        ));
                    }
                    for &tv in &c.type_vars {
                        let _ = self.resolve_type_expr_inner(
                            &Spanned::new(TypeExpr::Var(tv), c.span.clone()),
                            depth + 1,
                        )?;
                    }
                }
                for hf in has_fields {
                    let var_ty = self.resolve_type_expr_inner(
                        &Spanned::new(TypeExpr::Var(hf.var), hf.span.clone()),
                        depth + 1,
                    )?;
                    let mut fields = BTreeMap::new();
                    for (fname, fte) in &hf.fields {
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            Self::ty_str_cost(fname),
                            &hf.span,
                        )?;
                        fields.insert(fname.clone(), self.resolve_type_expr_inner(fte, depth + 1)?);
                    }
                    self.attach_record_constraint(
                        &var_ty,
                        RecordConstraint::from_fields(fields),
                        &hf.span,
                    )?;
                }
                self.resolve_type_expr_inner(ty, depth + 1)
            }
        }
    }

    /// Charges `budget` using string-weighted AST cost across `ty` (including
    /// `RecordConstraint` field labels/lacks/homogeneous types, `Named`,
    /// `Skolem`, `Singleton`, `EffectHandle`, `FieldRow::Extend` labels,
    /// `EffectRow::Extend` tags, and `Link` targets behind `Ty::Var(id)` with
    /// an active-var cycle guard) before cloning an already-expanded type
    /// argument or after materializing set-theoretic `Neg`/`Union`/`Intersection`
    /// outputs.
    fn charge_ty_nodes_budget(
        ty: &Ty,
        ty_vars: &[TyVarState],
        row_vars: &[super::RowVarState],
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        enum Work<'a> {
            Visit(&'a Ty),
            ExitVar(TyVarId),
        }
        let mut stack: Vec<Work<'_>> = vec![Work::Visit(ty)];
        let mut active_vars: HashSet<TyVarId> = HashSet::new();
        let mut seen_rows: HashSet<RowVarId> = HashSet::new();
        while let Some(item) = stack.pop() {
            let cur = match item {
                Work::ExitVar(id) => {
                    active_vars.remove(&id);
                    continue;
                }
                Work::Visit(t) => t,
            };
            Self::debit_resolve_type_budget(budget, 1, span)?;
            match cur {
                Ty::Var(id) => {
                    if active_vars.insert(*id) {
                        match ty_vars.get(id.0) {
                            Some(TyVarState::Link(next)) => {
                                stack.push(Work::ExitVar(*id));
                                stack.push(Work::Visit(next));
                            }
                            Some(TyVarState::Unbound {
                                record: Some(rc), ..
                            }) => {
                                for label in rc.fields.keys() {
                                    Self::debit_resolve_type_budget(
                                        budget,
                                        Self::ty_str_cost(label),
                                        span,
                                    )?;
                                }
                                let child_count =
                                    rc.fields.len() + usize::from(rc.homogeneous.is_some());
                                if child_count > *budget {
                                    *budget = 0;
                                    return Err(Syntax::error(
                                        "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                                        span,
                                    ));
                                }
                                stack.push(Work::ExitVar(*id));
                                if let Some(ref hom) = rc.homogeneous {
                                    stack.push(Work::Visit(hom));
                                }
                                for fty in rc.fields.values() {
                                    stack.push(Work::Visit(fty));
                                }
                            }
                            _ => {
                                active_vars.remove(id);
                            }
                        }
                    }
                }
                Ty::Singleton(
                    crate::common::SingletonTy::String(s) | crate::common::SingletonTy::Keyword(s),
                ) => {
                    Self::debit_resolve_type_budget(budget, Self::ty_str_cost(s), span)?;
                }
                Ty::Skolem(_, name) => {
                    Self::debit_resolve_type_budget(budget, Self::ty_str_cost(name), span)?;
                }
                Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => {
                    stack.push(Work::Visit(inner));
                }
                Ty::Map(k, v) => {
                    stack.push(Work::Visit(k));
                    stack.push(Work::Visit(v));
                }
                Ty::Function { arg, ret, effect } => {
                    stack.push(Work::Visit(arg));
                    stack.push(Work::Visit(ret));
                    let mut er = effect;
                    loop {
                        match er {
                            EffectRow::Empty => break,
                            EffectRow::Extend { tag, tail } => {
                                Self::debit_resolve_type_budget(
                                    budget,
                                    Self::ty_str_cost(&tag.name),
                                    span,
                                )?;
                                er = tail;
                            }
                            EffectRow::Var(rv) => {
                                if !seen_rows.insert(*rv) {
                                    break;
                                }
                                if let Some(super::RowVarState::LinkEffect(next)) =
                                    row_vars.get(rv.0)
                                {
                                    er = next;
                                } else {
                                    break;
                                }
                            }
                        }
                    }
                }
                Ty::EffectHandle { tag, arg, ret } => {
                    Self::debit_resolve_type_budget(budget, Self::ty_str_cost(&tag.name), span)?;
                    stack.push(Work::Visit(arg));
                    stack.push(Work::Visit(ret));
                }
                Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                    if xs.len() > *budget {
                        *budget = 0;
                        return Err(Syntax::error(
                            "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                            span,
                        ));
                    }
                    for x in xs {
                        stack.push(Work::Visit(x));
                    }
                }
                Ty::Named(name, xs) => {
                    Self::debit_resolve_type_budget(budget, Self::ty_str_cost(name), span)?;
                    if xs.len() > *budget {
                        *budget = 0;
                        return Err(Syntax::error(
                            "Type resolution exceeded maximum complexity limit (possible exponential type alias expansion)",
                            span,
                        ));
                    }
                    for x in xs {
                        stack.push(Work::Visit(x));
                    }
                }
                Ty::Record(row) | Ty::Variant(row) => {
                    let mut r = row;
                    loop {
                        match r {
                            FieldRow::Empty => break,
                            FieldRow::Extend {
                                label,
                                ty: fty,
                                tail,
                            } => {
                                Self::debit_resolve_type_budget(
                                    budget,
                                    Self::ty_str_cost(label),
                                    span,
                                )?;
                                stack.push(Work::Visit(fty));
                                r = tail;
                            }
                            FieldRow::Var(rv) => {
                                if !seen_rows.insert(*rv) {
                                    break;
                                }
                                match row_vars.get(rv.0) {
                                    Some(super::RowVarState::LinkField(next)) => r = next,
                                    Some(super::RowVarState::UnboundField {
                                        lacks,
                                        homogeneous,
                                        ..
                                    }) => {
                                        for lack in lacks {
                                            Self::debit_resolve_type_budget(
                                                budget,
                                                Self::ty_str_cost(lack),
                                                span,
                                            )?;
                                        }
                                        if let Some(ref hom) = homogeneous {
                                            stack.push(Work::Visit(hom));
                                        }
                                        break;
                                    }
                                    Some(super::RowVarState::SkolemField { name, .. }) => {
                                        Self::debit_resolve_type_budget(
                                            budget,
                                            Self::ty_str_cost(name),
                                            span,
                                        )?;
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

    pub(in crate::compiler::unify) fn charge_ty_nodes(&mut self, ty: &Ty, span: &Span) -> Result<(), Syntax> {
        Self::charge_ty_nodes_budget(
            ty,
            &self.arena.ty_vars,
            &self.arena.row_vars,
            &mut self.limits.resolve_type_budget,
            span,
        )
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
        self.resolve_portable_type_expr_at_depth(te, param_tys, eff_rv, span, 0)
    }

    fn resolve_portable_type_expr_at_depth(
        &mut self,
        te: &PortableTypeExpr,
        param_tys: &[Ty],
        eff_rv: Option<RowVarId>,
        span: &Span,
        depth: usize,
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
            depth,
        )
    }

    fn resolve_portable_type_expr_inner(
        &mut self,
        te: &PortableTypeExpr,
        param_tys: &[Ty],
        extra_vars: &mut HashMap<u32, Ty>,
        extra_effs: &mut HashMap<u32, RowVarId>,
        span: &Span,
        depth: usize,
    ) -> Result<Ty, Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type annotation exceeded maximum nesting depth",
                span,
            ));
        }
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, 1, span)?;
        match te {
            PortableTypeExpr::Unit => Ok(Ty::Unit),
            PortableTypeExpr::Int => Ok(Ty::Int),
            PortableTypeExpr::Float => Ok(Ty::Float),
            PortableTypeExpr::Bool => Ok(Ty::Bool),
            PortableTypeExpr::String => Ok(Ty::String),
            PortableTypeExpr::Never => Ok(Ty::Never),
            PortableTypeExpr::LitBool(b) => Ok(Ty::singleton_bool(*b)),
            PortableTypeExpr::LitInt(n) => Ok(Ty::singleton_int(*n)),
            PortableTypeExpr::LitString(s) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(s),
                    span,
                )?;
                Ok(Ty::singleton_str(s.as_str()))
            }
            PortableTypeExpr::LitKeyword(k) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(k),
                    span,
                )?;
                Ok(Ty::singleton_keyword(k.as_str()))
            }
            PortableTypeExpr::Neg(inner) => {
                let res = Ty::neg(self.resolve_portable_type_expr_inner(
                    inner,
                    param_tys,
                    extra_vars,
                    extra_effs,
                    span,
                    depth + 1,
                )?);
                self.charge_ty_nodes(&res, span)?;
                Ok(res)
            }
            PortableTypeExpr::Wildcard => Ok(self.fresh_ty_var(VarKind::Any)),
            PortableTypeExpr::Var(idx) => {
                if let Some(ty) = param_tys.get(*idx as usize) {
                    self.charge_ty_nodes(ty, span)?;
                    return Ok(ty.clone());
                }
                let ty = extra_vars
                    .entry(*idx)
                    .or_insert_with(|| self.fresh_ty_var(VarKind::Any));
                Self::charge_ty_nodes_budget(
                    ty,
                    &self.arena.ty_vars,
                    &self.arena.row_vars,
                    &mut self.limits.resolve_type_budget,
                    span,
                )?;
                Ok(ty.clone())
            }
            PortableTypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for elem in elems {
                    out.push(self.resolve_portable_type_expr_inner(
                        elem,
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                        depth + 1,
                    )?);
                }
                Ok(Ty::Tuple(out))
            }
            PortableTypeExpr::List(inner) => {
                let mut cur = inner.as_ref();
                let mut list_count = 1usize;
                let mut cur_depth = depth + 1;
                while let PortableTypeExpr::List(next) = cur {
                    if cur_depth > super::MAX_TY_WALK_DEPTH {
                        return Err(Syntax::error(
                            "Type annotation exceeded maximum nesting depth",
                            span,
                        ));
                    }
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        1,
                        span,
                    )?;
                    cur = next.as_ref();
                    list_count += 1;
                    cur_depth += 1;
                }
                let mut ty = self.resolve_portable_type_expr_inner(
                    cur,
                    param_tys,
                    extra_vars,
                    extra_effs,
                    span,
                    cur_depth,
                )?;
                for _ in 0..list_count {
                    ty = Ty::List(Box::new(ty));
                }
                Ok(ty)
            }
            PortableTypeExpr::Record { fields, open } => {
                let mut map = BTreeMap::new();
                for (name, fty) in fields {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(name),
                        span,
                    )?;
                    map.insert(
                        name.clone(),
                        self.resolve_portable_type_expr_inner(
                            fty,
                            param_tys,
                            extra_vars,
                            extra_effs,
                            span,
                            depth + 1,
                        )?,
                    );
                }
                if *open && !self.limits.resolve_open_record_as_row {
                    return self.fresh_record_var_checked(RecordConstraint::from_fields(map), span);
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
                    arg,
                    param_tys,
                    extra_vars,
                    extra_effs,
                    span,
                    depth + 1,
                )?;
                let ret_ty = self.resolve_portable_type_expr_inner(
                    ret,
                    param_tys,
                    extra_vars,
                    extra_effs,
                    span,
                    depth + 1,
                )?;
                let eff_row = match effects {
                    None => EffectRow::Empty,
                    Some(eff_spec) => {
                        let tags: BTreeSet<EffectTag> =
                            if let Some(ref resolved) = eff_spec.resolved_tags {
                                for tag in resolved {
                                    Self::debit_resolve_type_budget(
                                        &mut self.limits.resolve_type_budget,
                                        Self::ty_str_cost(&tag.name),
                                        span,
                                    )?;
                                    self.record_session_effect_tag_lookup(tag);
                                }
                                resolved.iter().cloned().collect()
                            } else {
                                self.debit_effect_tag_names_cost(&eff_spec.tags, span)?;
                                self.resolve_effect_tag_names(&eff_spec.tags, span)?
                            };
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
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(name),
                    span,
                )?;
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
                        a,
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                        depth + 1,
                    )?);
                }
                crate::common::builtin_type_from_name(name, resolved).ok_or_else(|| {
                    Syntax::error(&format!("Unknown built-in type `{}`", name), span)
                })
            }
            PortableTypeExpr::Named(name, args) => {
                enum PortableNamedAction {
                    Nominal(String),
                    TransparentAlias {
                        display_name: String,
                        is_contract: bool,
                    },
                }
                let (qname_cost, action) = {
                    let def = if let Some(cdef) = self.scopes.canonical_type_defs.get(name) {
                        Self::record_session_canonical_dep_lookup_on(
                            &mut self.scopes.session_dep_capture_stack,
                            cdef,
                        );
                        cdef
                    } else if let Some(tdef) = self.scopes.type_defs.get(name) {
                        Self::record_session_dep_lookup_on(
                            &mut self.scopes.session_dep_capture_stack,
                            name,
                            tdef,
                        );
                        tdef
                    } else {
                        let display = crate::common::nominal_display_name(name);
                        return Err(Syntax::error(
                            &format!(
                                "Unknown type `{}` (built-in types are Int, Float, Bool, String, Keyword, (), List[T], Set[T], Map[K, V], (A, B), {{ k :: T }}, A -> B, or declare `type {} = ...` / `record {} = {{ ... }}`)",
                                display, display, display
                            ),
                            span,
                        ));
                    };
                    let (kind_label, disp_name, param_count, is_transparent, is_contract) =
                        match def {
                            TypeDef::Adt(adt) => ("Type", adt.name.as_str(), adt.param_count, false, false),
                            TypeDef::Record(rec) => ("Record", rec.name.as_str(), rec.param_count, false, false),
                            TypeDef::Alias {
                                name: alias_name,
                                param_count,
                                ..
                            } => ("Type alias", alias_name.as_str(), *param_count, true, false),
                            TypeDef::Contract {
                                name: contract_name,
                                param_count,
                                ..
                            } => ("Contract type", contract_name.as_str(), *param_count, true, true),
                        };
                    let cost = Self::ty_str_cost(def.qualified_name());
                    if args.len() != param_count {
                        return Err(Syntax::error(
                            &format!(
                                "{} `{}` expects {} type argument(s), found {}",
                                kind_label,
                                disp_name,
                                param_count,
                                args.len()
                            ),
                            span,
                        ));
                    }
                    let act = if is_transparent {
                        PortableNamedAction::TransparentAlias {
                            display_name: String::from(disp_name),
                            is_contract,
                        }
                    } else {
                        PortableNamedAction::Nominal(def.qualified_name().to_string())
                    };
                    (cost, act)
                };
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    qname_cost,
                    span,
                )?;
                let mut resolved = Vec::with_capacity(args.len());
                for arg in args {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        arg,
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                        depth + 1,
                    )?);
                }
                match action {
                    PortableNamedAction::Nominal(qualified_name) => {
                        Ok(Ty::Named(qualified_name, resolved))
                    }
                    PortableNamedAction::TransparentAlias {
                        display_name,
                        is_contract,
                    } => {
                        if self.limits.alias_depth >= 32 {
                            return Err(if is_contract {
                                Syntax::error(
                                    &format!("Cyclic contract type `{}` detected", display_name),
                                    span,
                                )
                            } else {
                                Syntax::error(
                                    &format!(
                                        "Cyclic type alias `{}` detected (use `type {} = | Ctor ...` for recursive data types)",
                                        display_name, display_name
                                    ),
                                    span,
                                )
                            });
                        }
                        if depth + 1 > super::MAX_TY_WALK_DEPTH {
                            return Err(Syntax::error(
                                "Type annotation exceeded maximum nesting depth",
                                span,
                            ));
                        }
                        let target = match self
                            .scopes
                            .canonical_type_defs
                            .get(name)
                            .or_else(|| self.scopes.type_defs.get(name))
                        {
                            Some(TypeDef::Alias { target, .. }) => target.clone(),
                            Some(TypeDef::Contract { base, .. }) => base.clone(),
                            _ => unreachable!("transparent alias disappeared mid-resolution"),
                        };
                        self.limits.alias_depth += 1;
                        let res = self.resolve_portable_type_expr_at_depth(
                            &target,
                            &resolved,
                            None,
                            span,
                            depth + 1,
                        );
                        self.limits.alias_depth -= 1;
                        res
                    }
                }
            }
            PortableTypeExpr::Union(members) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    members.len(),
                    span,
                )?;
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        m,
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                        depth + 1,
                    )?);
                }
                let res = Ty::union(resolved);
                self.charge_ty_nodes(&res, span)?;
                Ok(res)
            }
            PortableTypeExpr::Intersection(members) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    members.len(),
                    span,
                )?;
                let mut resolved = Vec::with_capacity(members.len());
                for m in members {
                    resolved.push(self.resolve_portable_type_expr_inner(
                        m,
                        param_tys,
                        extra_vars,
                        extra_effs,
                        span,
                        depth + 1,
                    )?);
                }
                let res = Ty::intersection(resolved);
                self.charge_ty_nodes(&res, span)?;
                Ok(res)
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(&c.trait_name),
                        span,
                    )?;
                    if let Some(ref eff_spec) = c.effect {
                        if let Some(ref resolved) = eff_spec.resolved_tags {
                            for tag in resolved {
                                Self::debit_resolve_type_budget(
                                    &mut self.limits.resolve_type_budget,
                                    Self::ty_str_cost(&tag.name),
                                    span,
                                )?;
                                self.record_session_effect_tag_lookup(tag);
                            }
                        } else {
                            for tag_name in &eff_spec.tags {
                                Self::debit_resolve_type_budget(
                                    &mut self.limits.resolve_type_budget,
                                    Self::ty_str_cost(tag_name),
                                    span,
                                )?;
                            }
                            self.record_session_effect_names(&eff_spec.tags);
                        }
                    }
                    let Some((param_count, unpersisted)) = self
                        .traits
                        .trait_defs
                        .get(&c.trait_name)
                        .map(|t| (t.param_count, t.is_unpersisted_session_trait()))
                    else {
                        return Err(Syntax::error(
                            &format!("Unknown trait `{}` in type constraint", c.trait_name),
                            span,
                        ));
                    };
                    if unpersisted && !self.scopes.session_dep_capture_stack.is_empty() {
                        self.mark_session_dep_capture_overflow();
                    }
                    if c.type_vars.len() != param_count {
                        return Err(Syntax::error(
                            &format!(
                                "Trait `{}` takes {} type parameter(s), found {}",
                                c.trait_name,
                                param_count,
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
                            depth + 1,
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
                        depth + 1,
                    )?;
                    let mut fields = BTreeMap::new();
                    for (fname, fte) in &hf.fields {
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            Self::ty_str_cost(fname),
                            span,
                        )?;
                        fields.insert(
                            fname.clone(),
                            self.resolve_portable_type_expr_inner(
                                fte,
                                param_tys,
                                extra_vars,
                                extra_effs,
                                span,
                                depth + 1,
                            )?,
                        );
                    }
                    self.attach_record_constraint(
                        &var_ty,
                        RecordConstraint::from_fields(fields),
                        span,
                    )?;
                }
                self.resolve_portable_type_expr_inner(
                    ty,
                    param_tys,
                    extra_vars,
                    extra_effs,
                    span,
                    depth + 1,
                )
            }
        }
    }

    /// Returns `true` strictly when `td` is a replayed historical session
    /// contracted `TypeDecl` (`__contract_hist_*`).
    pub(super) fn is_hist_contract_type_decl(
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
    ) -> bool {
        match &td.body {
            TypeDeclBody::Contract {
                check_field_name, ..
            } => check_field_name.starts_with("__contract_hist_"),
            TypeDeclBody::Record {
                contract: Some(c), ..
            } => c.check_field_name.starts_with("__contract_hist_"),
            _ => false,
        }
    }

    /// Returns `true` strictly when `td` is a newly declared user contracted
    /// `TypeDecl` (not a replayed `__contract_hist_*` declaration).
    pub(super) fn is_user_contract_type_decl(
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
    ) -> bool {
        match &td.body {
            TypeDeclBody::Contract {
                check_field_name, ..
            } => !check_field_name.starts_with("__contract_hist_"),
            TypeDeclBody::Record {
                contract: Some(c), ..
            } => !c.check_field_name.starts_with("__contract_hist_"),
            _ => false,
        }
    }

    /// Builds the provenance-qualified canonical identifier for a type declared
    /// in the active module (`"Name"` for built-in `prelude`/`std.*`,
    /// `"Name\x1froot.t<next_top_type_id>"` for REPL session top-level types,
    /// `"Name\x1f<module_provenance_prefix>"` for user modules and inline `mod`s,
    /// and `"Name\x1f<prefix>.s<decl_scope_id>"` for nested lexical scopes),
    /// disambiguating any same-scope redeclaration already present in
    /// `canonical_type_defs`.
    ///
    /// Consults `pinned_type_qnames` strictly when `is_hist_contract` is `true`
    /// so user-written `TypeDecl`s can never steal or consume a pinned qname.
    pub(super) fn qualify_type_name(&mut self, name: &str, is_hist_contract: bool) -> String {
        if self.local_decl_scope_depth() == 0
            && self.scopes.session_top_type_mode
            && self.scopes.module_provenance_prefix == "root"
        {
            if is_hist_contract {
                if let Some(pinned) = self.scopes.pinned_type_qnames.remove(name) {
                    return pinned;
                }
            }
            loop {
                let idx = self.scopes.next_top_type_id;
                self.scopes.next_top_type_id = idx.wrapping_add(1);
                let candidate = format!(
                    "{}{}root.t{}",
                    name,
                    crate::common::NOMINAL_PROVENANCE_SEP,
                    idx
                );
                if !self.scopes.canonical_type_defs.contains_key(&candidate) {
                    return candidate;
                }
            }
        }
        let base = if self.local_decl_scope_depth() > 0 {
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
        if name == super::STD_MAP_PATH_MODULE_TY_NAME
            || name == super::OPAQUE_SESSION_VALUE_TY_NAME
        {
            return None;
        }
        if let Some(exact) = self.scopes.canonical_type_defs.get(name) {
            return Some(exact);
        }
        if name.contains(crate::common::NOMINAL_PROVENANCE_SEP)
            || is_builtin_nominal_type_name(name)
        {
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
    /// - Built-in nominal type names and compiler-internal `__*` names never
    ///   match bare-vs-qualified against provenance-qualified user shadows.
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
        if is_builtin_nominal_type_name(bare)
            || crate::common::nominal_display_name(qual) != bare
        {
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

    /// Resolves the declared fields of a nominal `TypeDef::Record` instantiated
    /// with `args`, returning `Some((fields, is_sealed))` or `None` if `name` is
    /// not a `TypeDef::Record` or has an arity mismatch.
    pub(super) fn resolve_named_record_fields(
        &mut self,
        name: &str,
        args: &[Ty],
        span: &Span,
    ) -> Result<Option<ResolvedNamedRecord>, Syntax> {
        let (clone_cost, record_fields, is_sealed, canon_dep) = {
            let Some(def) = self.lookup_canonical_type_def(name) else {
                return Ok(None);
            };
            let TypeDef::Record(rdef) = def else {
                return Ok(None);
            };
            if rdef.param_count != args.len() {
                return Ok(None);
            }
            let sealed = rdef.is_opaque && rdef.sealed;
            let canon_dep = (!self.scopes.session_dep_capture_stack.is_empty()
                && rdef
                    .qualified_name
                    .contains(crate::common::NOMINAL_PROVENANCE_SEP))
            .then(|| (rdef.qualified_name.clone(), sealed));
            let budget = self.limits.resolve_type_budget;
            let cost = Self::type_def_clone_cost_capped(def, budget.saturating_add(1));
            if cost > budget {
                (cost, Vec::new(), false, canon_dep)
            } else {
                (cost, rdef.fields.clone(), sealed, canon_dep)
            }
        };
        if let Some((qname, sealed)) = canon_dep {
            Self::record_session_canonical_dep_qname_on(
                &mut self.scopes.session_dep_capture_stack,
                &qname,
                sealed,
            );
        }
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, clone_cost, span)?;
        let mut fields = BTreeMap::new();
        for (fname, fte) in &record_fields {
            fields.insert(
                fname.clone(),
                self.resolve_portable_type_expr(fte, args, None, span)?,
            );
        }
        Ok(Some((fields, is_sealed)))
    }

    /// Resolves the runtime-verifiable ground scalar kind of a `where`
    /// contract's underlying base type by peeling transparent aliases and
    /// nested contracts. Non-scalar base types (functions, records, opaque
    /// records, ADTs, lists, maps, sets, tuples, generics, unions) return
    /// `None` so elaboration emits a direct non-restartable raise.
    fn resolve_contract_scalar_kind(
        &self,
        te: &PortableTypeExpr,
        depth: usize,
        seen_qnames: &mut HashSet<String>,
    ) -> Option<ContractScalarKind> {
        if depth >= 64 {
            return None;
        }
        match te {
            PortableTypeExpr::Unit => Some(ContractScalarKind::Unit),
            PortableTypeExpr::Int => Some(ContractScalarKind::Int),
            PortableTypeExpr::Float => Some(ContractScalarKind::Float),
            PortableTypeExpr::Bool => Some(ContractScalarKind::Bool),
            PortableTypeExpr::String => Some(ContractScalarKind::String),
            PortableTypeExpr::Constrained { ty, .. } => {
                self.resolve_contract_scalar_kind(ty, depth + 1, seen_qnames)
            }
            PortableTypeExpr::Named(name, args) if args.is_empty() => match name.as_str() {
                "Int" => Some(ContractScalarKind::Int),
                "Float" => Some(ContractScalarKind::Float),
                "Rat" => Some(ContractScalarKind::Rat),
                "Bool" => Some(ContractScalarKind::Bool),
                "String" => Some(ContractScalarKind::String),
                "Keyword" => Some(ContractScalarKind::Keyword),
                "Bytes" => Some(ContractScalarKind::Bytes),
                _ => {
                    let def = self
                        .scopes
                        .canonical_type_defs
                        .get(name)
                        .or_else(|| self.scopes.type_defs.get(name))?;
                    match def {
                        TypeDef::Alias {
                            qualified_name,
                            target,
                            param_count: 0,
                            ..
                        } => {
                            if !seen_qnames.insert(qualified_name.clone()) {
                                return None;
                            }
                            self.resolve_contract_scalar_kind(target, depth + 1, seen_qnames)
                        }
                        TypeDef::Contract {
                            qualified_name,
                            base,
                            param_count: 0,
                            ..
                        } => {
                            if !seen_qnames.insert(qualified_name.clone()) {
                                return None;
                            }
                            self.resolve_contract_scalar_kind(base, depth + 1, seen_qnames)
                        }
                        _ => None,
                    }
                }
            },
            _ => None,
        }
    }

    /// Collects the ordered boundary contract chain (outermost-base first) for
    /// a surface [`TypeExpr`], chasing transparent aliases and chained contracts.
    pub(super) fn contract_chain_for_type_expr(
        &self,
        te: &TypeExpr,
        check_opaque: bool,
    ) -> Vec<ContractCheck> {
        let mut out = Vec::new();
        let mut seen_qnames = HashSet::new();
        match te {
            TypeExpr::Constrained { ty, .. } => {
                return self.contract_chain_for_type_expr(&ty.item, check_opaque);
            }
            TypeExpr::Named(name, _) => {
                if let Some(def) = self
                    .scopes
                    .type_defs
                    .get(name)
                    .or_else(|| self.scopes.canonical_type_defs.get(name))
                {
                    self.collect_contract_chain_for_def(
                        def,
                        check_opaque,
                        0,
                        &mut seen_qnames,
                        &mut out,
                    );
                }
            }
            _ => {}
        }
        super::traits::normalize_chain_scalar_kinds(&mut out);
        out
    }

    /// Collects the ordered boundary contract chain for a [`PortableTypeExpr`].
    pub(super) fn contract_chain_for_portable_type_expr(
        &self,
        te: &PortableTypeExpr,
        check_opaque: bool,
    ) -> Vec<ContractCheck> {
        let mut out = Vec::new();
        let mut seen_qnames = HashSet::new();
        self.collect_contract_chain_portable(te, check_opaque, 0, &mut seen_qnames, &mut out);
        super::traits::normalize_chain_scalar_kinds(&mut out);
        out
    }

    fn collect_contract_chain_portable(
        &self,
        te: &PortableTypeExpr,
        check_opaque: bool,
        depth: usize,
        seen_qnames: &mut HashSet<String>,
        out: &mut Vec<ContractCheck>,
    ) {
        if depth >= 64 {
            return;
        }
        match te {
            PortableTypeExpr::Constrained { ty, .. } => {
                self.collect_contract_chain_portable(ty, check_opaque, depth + 1, seen_qnames, out);
            }
            PortableTypeExpr::Named(name, _) => {
                self.collect_contract_chain_by_name(name, check_opaque, depth, seen_qnames, out);
            }
            _ => {}
        }
    }

    fn collect_contract_chain_by_name(
        &self,
        name: &str,
        check_opaque: bool,
        depth: usize,
        seen_qnames: &mut HashSet<String>,
        out: &mut Vec<ContractCheck>,
    ) {
        if depth >= 64 {
            return;
        }
        if let Some(def) = self
            .scopes
            .canonical_type_defs
            .get(name)
            .or_else(|| self.scopes.type_defs.get(name))
        {
            self.collect_contract_chain_for_def(def, check_opaque, depth, seen_qnames, out);
        }
    }

    fn collect_contract_chain_for_def(
        &self,
        def: &TypeDef,
        check_opaque: bool,
        depth: usize,
        seen_qnames: &mut HashSet<String>,
        out: &mut Vec<ContractCheck>,
    ) {
        if depth >= 64 {
            return;
        }
        match def {
            TypeDef::Alias { target, .. } => {
                self.collect_contract_chain_portable(
                    target,
                    check_opaque,
                    depth + 1,
                    seen_qnames,
                    out,
                );
            }
            TypeDef::Contract {
                name: contract_name,
                qualified_name,
                param_count,
                base,
                check_access,
                ..
            } => {
                self.collect_contract_chain_portable(
                    base,
                    check_opaque,
                    depth + 1,
                    seen_qnames,
                    out,
                );
                if seen_qnames.insert(qualified_name.clone()) {
                    let scalar_kind = if *param_count == 0 {
                        let mut scalar_seen = HashSet::new();
                        scalar_seen.insert(qualified_name.clone());
                        self.resolve_contract_scalar_kind(base, 0, &mut scalar_seen)
                    } else {
                        None
                    };
                    out.push(ContractCheck {
                        name: contract_name.clone(),
                        qualified_name: qualified_name.clone(),
                        access: check_access.clone(),
                        scalar_kind,
                    });
                }
            }
            TypeDef::Record(rec) => {
                if let Some((ref check_access, _)) = rec.contract {
                    if rec.is_opaque && (!check_opaque || rec.sealed) {
                        return;
                    }
                    if seen_qnames.insert(rec.qualified_name.clone()) {
                        out.push(ContractCheck {
                            name: rec.name.clone(),
                            qualified_name: rec.qualified_name.clone(),
                            access: check_access.clone(),
                            scalar_kind: None,
                        });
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

    /// Debits the string-weighted expansion cost of `names` (including every
    /// expanded `EffectTag` inside any referenced `effect_aliases`) against
    /// `self.limits.resolve_type_budget` BEFORE allocating resolved tag sets or
    /// vectors.
    pub(super) fn debit_effect_tag_names_cost(
        &mut self,
        names: &[String],
        span: &Span,
    ) -> Result<(), Syntax> {
        for name in names {
            Self::debit_resolve_type_budget(
                &mut self.limits.resolve_type_budget,
                Self::ty_str_cost(name),
                span,
            )?;
            if let Some(tag) = self.effects.effect_tags_by_name.get(name) {
                let cost = Self::ty_str_cost(&tag.name);
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    cost,
                    span,
                )?;
            } else if let Some(expanded) = self.effects.effect_aliases.get(name) {
                let mut total_cost = 0usize;
                for tag in expanded {
                    total_cost = total_cost.saturating_add(Self::ty_str_cost(&tag.name));
                    if total_cost > self.limits.resolve_type_budget {
                        return Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            total_cost,
                            span,
                        );
                    }
                }
                if total_cost > 0 {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        total_cost,
                        span,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn qualify_portable_effect_row(
        &mut self,
        mut row: PortableEffectRow,
        span: &Span,
    ) -> Result<PortableEffectRow, Syntax> {
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, 1, span)?;
        if let Some(ref resolved) = row.resolved_tags {
            for tag in resolved {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(&tag.name),
                    span,
                )?;
            }
        } else {
            self.debit_effect_tag_names_cost(&row.tags, span)?;
            if let Ok(tags) = self.resolve_effect_tag_names(&row.tags, span) {
                row.resolved_tags = Some(tags.into_iter().collect());
            }
        }
        Ok(row)
    }

    pub(super) fn qualify_portable_type_expr(
        &mut self,
        pte: PortableTypeExpr,
        self_decl: (&str, &str),
        span: &Span,
    ) -> Result<PortableTypeExpr, Syntax> {
        self.qualify_portable_type_expr_inner(pte, self_decl, span, 0)
    }

    fn qualify_portable_type_expr_inner(
        &mut self,
        pte: PortableTypeExpr,
        self_decl: (&str, &str),
        span: &Span,
        depth: usize,
    ) -> Result<PortableTypeExpr, Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type declaration exceeded maximum nesting depth",
                span,
            ));
        }
        Self::debit_resolve_type_budget(&mut self.limits.resolve_type_budget, 1, span)?;
        match pte {
            PortableTypeExpr::LitString(s) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(&s),
                    span,
                )?;
                Ok(PortableTypeExpr::LitString(s))
            }
            PortableTypeExpr::LitKeyword(k) => {
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(&k),
                    span,
                )?;
                Ok(PortableTypeExpr::LitKeyword(k))
            }
            PortableTypeExpr::Named(name, args) => {
                let mut qargs = Vec::with_capacity(args.len());
                for a in args {
                    qargs.push(self.qualify_portable_type_expr_inner(
                        a,
                        self_decl,
                        span,
                        depth + 1,
                    )?);
                }
                let qname = if !self_decl.0.is_empty() && name == self_decl.0 {
                    String::from(self_decl.1)
                } else if let Some(def) = self.scopes.type_defs.get(&name) {
                    Self::record_session_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        &name,
                        def,
                    );
                    def.qualified_name().to_string()
                } else {
                    name
                };
                Self::debit_resolve_type_budget(
                    &mut self.limits.resolve_type_budget,
                    Self::ty_str_cost(&qname),
                    span,
                )?;
                Ok(PortableTypeExpr::Named(qname, qargs))
            }
            PortableTypeExpr::List(inner) => Ok(PortableTypeExpr::List(Box::new(
                self.qualify_portable_type_expr_inner(*inner, self_decl, span, depth + 1)?,
            ))),
            PortableTypeExpr::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.qualify_portable_type_expr_inner(
                        x,
                        self_decl,
                        span,
                        depth + 1,
                    )?);
                }
                Ok(PortableTypeExpr::Tuple(out))
            }
            PortableTypeExpr::Record { fields, open } => {
                let mut qfields = Vec::with_capacity(fields.len());
                for (k, v) in fields {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(&k),
                        span,
                    )?;
                    qfields.push((
                        k,
                        self.qualify_portable_type_expr_inner(v, self_decl, span, depth + 1)?,
                    ));
                }
                Ok(PortableTypeExpr::Record {
                    fields: qfields,
                    open,
                })
            }
            PortableTypeExpr::Function { arg, ret, effects } => {
                let qarg = self.qualify_portable_type_expr_inner(*arg, self_decl, span, depth + 1)?;
                let qret = self.qualify_portable_type_expr_inner(*ret, self_decl, span, depth + 1)?;
                let qeff = match effects {
                    Some(er) => Some(self.qualify_portable_effect_row(er, span)?),
                    None => None,
                };
                Ok(PortableTypeExpr::Function {
                    arg: Box::new(qarg),
                    ret: Box::new(qret),
                    effects: qeff,
                })
            }
            PortableTypeExpr::Union(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.qualify_portable_type_expr_inner(
                        x,
                        self_decl,
                        span,
                        depth + 1,
                    )?);
                }
                Ok(PortableTypeExpr::Union(out))
            }
            PortableTypeExpr::Intersection(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.qualify_portable_type_expr_inner(
                        x,
                        self_decl,
                        span,
                        depth + 1,
                    )?);
                }
                Ok(PortableTypeExpr::Intersection(out))
            }
            PortableTypeExpr::Neg(inner) => Ok(PortableTypeExpr::Neg(Box::new(
                self.qualify_portable_type_expr_inner(*inner, self_decl, span, depth + 1)?,
            ))),
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                let mut qconstraints = Vec::with_capacity(constraints.len());
                for mut c in constraints {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(&c.trait_name),
                        span,
                    )?;
                    c.effect = match c.effect {
                        Some(er) => Some(self.qualify_portable_effect_row(er, span)?),
                        None => None,
                    };
                    qconstraints.push(c);
                }
                let mut qhas_fields = Vec::with_capacity(has_fields.len());
                for hf in has_fields {
                    let mut qf = Vec::with_capacity(hf.fields.len());
                    for (k, v) in hf.fields {
                        Self::debit_resolve_type_budget(
                            &mut self.limits.resolve_type_budget,
                            Self::ty_str_cost(&k),
                            span,
                        )?;
                        qf.push((
                            k,
                            self.qualify_portable_type_expr_inner(v, self_decl, span, depth + 1)?,
                        ));
                    }
                    qhas_fields.push(crate::compiler::interface::PortableHasFieldsConstraint {
                        var: hf.var,
                        fields: qf,
                    });
                }
                let qty = self.qualify_portable_type_expr_inner(*ty, self_decl, span, depth + 1)?;
                Ok(PortableTypeExpr::Constrained {
                    constraints: qconstraints,
                    has_fields: qhas_fields,
                    ty: Box::new(qty),
                })
            }
            other => Ok(other),
        }
    }

    /// Pre-registers a placeholder [`TypeDef`] stub for a block-level `TypeDecl`
    /// before Pass 1b lowers declaration bodies so mutual and forward type
    /// references in the same block resolve immediately to canonical qualified
    /// names.
    pub(super) fn pre_register_type_decl_stub(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
        bind_bare_name: bool,
    ) -> Result<String, Syntax> {
        if crate::common::is_reserved_builtin_type_name(&td.name) {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in primitive type `{}`", td.name),
                span,
            ));
        }
        let qualified_name =
            self.qualify_type_name(&td.name, Self::is_hist_contract_type_decl(td));
        let stub = TypeDef::Adt(AdtDef {
            name: td.name.clone(),
            qualified_name: qualified_name.clone(),
            param_count: td.params.len(),
            constructors: BTreeMap::new(),
            ctor_order: Vec::new(),
            is_opaque: td.is_opaque,
            sealed: false,
        });
        self.insert_scoped_canonical_type_def(qualified_name.clone(), stub.clone());
        if bind_bare_name {
            self.insert_scoped_type_def(td.name.clone(), stub);
        }
        Ok(qualified_name)
    }

    pub(super) fn register_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
    ) -> Result<String, Syntax> {
        let qualified_name =
            self.qualify_type_name(&td.name, Self::is_hist_contract_type_decl(td));
        self.register_type_decl_with_qname(td, span, &qualified_name)?;
        Ok(qualified_name)
    }

    pub(super) fn build_type_def_with_qname(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
        qualified_name: &str,
    ) -> Result<TypeDef, Syntax> {
        if crate::common::is_reserved_builtin_type_name(&td.name) {
            return Err(Syntax::error(
                &format!("Cannot redefine built-in primitive type `{}`", td.name),
                span,
            ));
        }
        Self::debit_resolve_type_budget(
            &mut self.limits.resolve_type_budget,
            Self::ty_str_cost(qualified_name),
            span,
        )?;
        let self_decl = (td.name.as_str(), qualified_name);
        let qualified_name_owned = String::from(qualified_name);
        let def = match &td.body {
            TypeDeclBody::Adt(variants) => {
                let mut constructors = BTreeMap::new();
                let mut ctor_order = Vec::with_capacity(variants.len());
                for v in variants {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(&v.name),
                        &v.span,
                    )?;
                    let portable = match &v.payload {
                        Some(p) => Some(self.qualify_portable_type_expr(
                            PortableTypeExpr::from_spanned(p, &td.params),
                            self_decl,
                            &p.span,
                        )?),
                        None => None,
                    };
                    constructors.insert(v.name.clone(), portable);
                    ctor_order.push(v.name.clone());
                }
                TypeDef::Adt(AdtDef {
                    name: td.name.clone(),
                    qualified_name: qualified_name_owned,
                    param_count: td.params.len(),
                    constructors,
                    ctor_order,
                    is_opaque: td.is_opaque,
                    sealed: false,
                })
            }
            TypeDeclBody::Alias(target) => {
                if td.is_opaque {
                    return Err(Syntax::error(
                        &format!(
                            "`opaque type {}` must declare at least one `|` constructor",
                            td.name
                        ),
                        span,
                    ));
                }
                TypeDef::Alias {
                    name: td.name.clone(),
                    qualified_name: qualified_name_owned,
                    param_count: td.params.len(),
                    target: self.qualify_portable_type_expr(
                        PortableTypeExpr::from_spanned(target, &td.params),
                        self_decl,
                        &target.span,
                    )?,
                }
            }
            TypeDeclBody::Contract {
                base,
                check_sym,
                check_field_name,
                ..
            } => {
                if td.is_opaque {
                    return Err(Syntax::error(
                        &format!(
                            "`opaque type {}` must declare at least one `|` constructor",
                            td.name
                        ),
                        span,
                    ));
                }
                TypeDef::Contract {
                    name: td.name.clone(),
                    qualified_name: qualified_name_owned,
                    param_count: td.params.len(),
                    base: self.qualify_portable_type_expr(
                        PortableTypeExpr::from_spanned(base, &td.params),
                        self_decl,
                        &base.span,
                    )?,
                    check_access: DictAccess::Local(*check_sym),
                    check_field_name: check_field_name.clone(),
                    kind: ContractKind::Fn,
                }
            }
            TypeDeclBody::Record {
                fields, contract, ..
            } => {
                let mut portable_fields = Vec::with_capacity(fields.len());
                for (k, fte) in fields {
                    Self::debit_resolve_type_budget(
                        &mut self.limits.resolve_type_budget,
                        Self::ty_str_cost(k),
                        &fte.span,
                    )?;
                    portable_fields.push((
                        k.clone(),
                        self.qualify_portable_type_expr(
                            PortableTypeExpr::from_spanned(fte, &td.params),
                            self_decl,
                            &fte.span,
                        )?,
                    ));
                }
                TypeDef::Record(super::RecordDef {
                    name: td.name.clone(),
                    qualified_name: qualified_name_owned,
                    param_count: td.params.len(),
                    fields: portable_fields,
                    defaults: Arc::new(BTreeMap::new()),
                    is_opaque: td.is_opaque,
                    sealed: false,
                    contract: contract.as_ref().map(|c| {
                        (DictAccess::Local(c.check_sym), c.check_field_name.clone())
                    }),
                })
            }
        };
        Ok(def)
    }

    fn register_local_contract_sym_mapping(&mut self, def: &TypeDef) {
        match def {
            TypeDef::Contract {
                qualified_name,
                check_access: DictAccess::Local(sym),
                kind,
                ..
            } => {
                self.scopes
                    .contract_sym_to_qname
                    .insert(*sym, (qualified_name.clone(), *kind));
            }
            TypeDef::Record(rec) => {
                if let Some((DictAccess::Local(sym), _)) = &rec.contract {
                    self.scopes.contract_sym_to_qname.insert(
                        *sym,
                        (rec.qualified_name.clone(), ContractKind::Fn),
                    );
                }
            }
            _ => {}
        }
    }

    pub(super) fn activate_type_def(&mut self, bare_name: &str, def: TypeDef) {
        if self.local_decl_scope_depth() == 0 {
            if let Some(frame) = self.scopes.local_declared_types_stack.last_mut() {
                let entry = (String::from(bare_name), String::from(def.qualified_name()));
                if !frame.contains(&entry) {
                    frame.push(entry);
                }
            }
        }
        if let TypeDef::Adt(adt) = &def {
            for ctor in &adt.ctor_order {
                self.insert_scoped_ctor_to_adt(ctor.clone(), String::from(bare_name));
            }
        }
        self.register_local_contract_sym_mapping(&def);
        self.insert_scoped_type_def(String::from(bare_name), def);
    }

    pub(super) fn register_type_decl_with_qname(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
        qualified_name: &str,
    ) -> Result<(), Syntax> {
        self.register_type_decl_with_qname_opts(td, span, qualified_name, true)
    }

    pub(super) fn register_type_decl_with_qname_opts(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
        qualified_name: &str,
        register_ctors: bool,
    ) -> Result<(), Syntax> {
        let def = self.build_type_def_with_qname(td, span, qualified_name)?;
        if self.local_decl_scope_depth() == 0 {
            if let Some(frame) = self.scopes.local_declared_types_stack.last_mut() {
                let entry = (td.name.clone(), String::from(qualified_name));
                if !frame.contains(&entry) {
                    frame.push(entry);
                }
            }
        }
        if register_ctors {
            if let TypeDef::Adt(adt) = &def {
                for ctor in &adt.ctor_order {
                    self.insert_scoped_ctor_to_adt(ctor.clone(), td.name.clone());
                }
            }
        }
        self.register_local_contract_sym_mapping(&def);
        self.insert_scoped_canonical_type_def(String::from(qualified_name), def.clone());
        self.insert_scoped_type_def(td.name.clone(), def);
        Ok(())
    }

    fn portable_alias_has_cycle(
        &self,
        te: &PortableTypeExpr,
        visiting: &mut HashSet<String>,
        acyclic: &mut HashSet<String>,
        budget: &mut usize,
        depth: usize,
        span: &Span,
    ) -> Result<bool, Syntax> {
        super::walk::visit_portable_ty(te, depth, true, |node, d| {
            if d > super::MAX_TY_WALK_DEPTH {
                return super::walk::PortableVisit::Break(Err(Syntax::error(
                    "Type alias declaration exceeded maximum nesting depth",
                    span,
                )));
            }
            if *budget == 0 {
                return super::walk::PortableVisit::Break(Ok(true));
            }
            *budget -= 1;
            if let PortableTypeExpr::Named(name, _) = node {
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
                        return super::walk::PortableVisit::Break(Ok(true));
                    }
                    if !acyclic.contains(qualified_name) {
                        visiting.insert(qualified_name.clone());
                        let has_cycle = self.portable_alias_has_cycle(
                            target,
                            visiting,
                            acyclic,
                            budget,
                            d + 1,
                            span,
                        );
                        visiting.remove(qualified_name);
                        match has_cycle {
                            Ok(true) => return super::walk::PortableVisit::Break(Ok(true)),
                            Err(e) => return super::walk::PortableVisit::Break(Err(e)),
                            Ok(false) => {
                                acyclic.insert(qualified_name.clone());
                            }
                        }
                    }
                }
            }
            super::walk::PortableVisit::Descend
        })
        .unwrap_or(Ok(false))
    }

    /// Validates that a nominal type declaration (`record` or `type` ADT)
    /// contains no undeclared type variables, wildcards (`_`), open structural
    /// records (`{ .. }`), or unbound effect variables (`can e`), including
    /// through any referenced transparent type aliases or contracts.
    fn validate_nominal_type_expr_closed(
        &self,
        te: &Spanned<TypeExpr>,
        decl_name: &str,
        bound_vars: &HashSet<SharedSymbol>,
        visiting_aliases: &mut HashSet<String>,
        unify_steps: &mut usize,
    ) -> Result<(), Syntax> {
        enum Work<'a> {
            Surface(&'a Spanned<TypeExpr>, usize),
            Portable(&'a PortableTypeExpr, usize, &'a Span, usize),
            CheckAlias(&'a str, bool, &'a Span, usize),
            ExitAlias(String),
        }

        let err_wildcard = |sp: &Span| {
            Syntax::error(
                &format!(
                    "Wildcard type `_` is not allowed in nominal type declaration `{}`",
                    decl_name
                ),
                sp,
            )
        };
        let err_open_rec = |sp: &Span| {
            Syntax::error(
                &format!(
                    "Open structural record `{{ .. }}` is not allowed in nominal type declaration `{}`",
                    decl_name
                ),
                sp,
            )
        };
        let err_eff = |sp: &Span| {
            Syntax::error(
                &format!(
                    "Unbound effect variable in nominal type declaration `{}`",
                    decl_name
                ),
                sp,
            )
        };
        let err_has_var = |sp: &Span| {
            Syntax::error(
                &format!(
                    "Undeclared type variable in record field constraint `has` of nominal type declaration `{}`",
                    decl_name
                ),
                sp,
            )
        };
        let err_trait_var = |tr: &str, sp: &Span| {
            Syntax::error(
                &format!(
                    "Undeclared type variable in trait constraint `{}` of nominal type declaration `{}`",
                    tr, decl_name
                ),
                sp,
            )
        };
        let err_trait_eff = |tr: &str, sp: &Span| {
            Syntax::error(
                &format!(
                    "Unbound effect variable in trait constraint `{}` of nominal type declaration `{}`",
                    tr, decl_name
                ),
                sp,
            )
        };

        let mut stack: Vec<Work<'_>> = vec![Work::Surface(te, 0)];
        while let Some(item) = stack.pop() {
            let (span, depth) = match item {
                Work::ExitAlias(qname) => {
                    visiting_aliases.remove(&qname);
                    continue;
                }
                Work::CheckAlias(alias_name, prefer_canonical, sp, next_depth) => {
                    if crate::common::builtin_type_arity(alias_name).is_none() {
                        let def = if prefer_canonical {
                            self.lookup_canonical_type_def(alias_name)
                                .or_else(|| self.scopes.type_defs.get(alias_name))
                        } else {
                            self.scopes.type_defs.get(alias_name)
                        };
                        if let Some(
                            TypeDef::Alias {
                                qualified_name,
                                param_count: sub_param_count,
                                target,
                                ..
                            }
                            | TypeDef::Contract {
                                qualified_name,
                                param_count: sub_param_count,
                                base: target,
                                ..
                            },
                        ) = def
                        {
                            if visiting_aliases.insert(qualified_name.clone()) {
                                stack.push(Work::ExitAlias(qualified_name.clone()));
                                stack.push(Work::Portable(
                                    target,
                                    *sub_param_count,
                                    sp,
                                    next_depth,
                                ));
                            }
                        }
                    }
                    continue;
                }
                Work::Surface(s, d) => (&s.span, d),
                Work::Portable(_, _, sp, d) => (sp, d),
            };
            if depth > super::MAX_TY_WALK_DEPTH {
                return Err(Syntax::error(
                    "Type declaration exceeded maximum nesting depth",
                    span,
                ));
            }
            super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type declaration exceeded complexity limit during validation",
                span,
            )?;
            let next_depth = depth + 1;
            match item {
                Work::ExitAlias(_) | Work::CheckAlias(..) => unreachable!(),
                Work::Surface(s, _) => match &s.item {
                    TypeExpr::Var(sym) => {
                        if !bound_vars.contains(sym) {
                            let vname = s.span.as_str().unwrap_or("_");
                            return Err(Syntax::error(
                                &format!(
                                    "Undeclared type variable `{}` in nominal type declaration `{}`",
                                    vname, decl_name
                                ),
                                &s.span,
                            ));
                        }
                    }
                    TypeExpr::Wildcard => return Err(err_wildcard(&s.span)),
                    TypeExpr::Record { fields, open } => {
                        if *open {
                            return Err(err_open_rec(&s.span));
                        }
                        for (_, fte) in fields.iter().rev() {
                            stack.push(Work::Surface(fte, next_depth));
                        }
                    }
                    TypeExpr::Function { arg, ret, effects } => {
                        if effects
                            .as_ref()
                            .is_some_and(|e| matches!(e.tail, TypeEffectTail::OpenVar(_)))
                        {
                            return Err(err_eff(&s.span));
                        }
                        stack.push(Work::Surface(ret, next_depth));
                        stack.push(Work::Surface(arg, next_depth));
                    }
                    TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
                        stack.push(Work::Surface(inner, next_depth));
                    }
                    TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
                        for x in xs.iter().rev() {
                            stack.push(Work::Surface(x, next_depth));
                        }
                    }
                    TypeExpr::Named(name, args) => {
                        stack.push(Work::CheckAlias(name.as_str(), false, &s.span, next_depth));
                        for arg in args.iter().rev() {
                            stack.push(Work::Surface(arg, next_depth));
                        }
                    }
                    TypeExpr::Constrained {
                        constraints,
                        has_fields,
                        ty,
                    } => {
                        for hf in has_fields {
                            if !bound_vars.contains(&hf.var) {
                                return Err(err_has_var(&hf.span));
                            }
                        }
                        for c in constraints {
                            if c.type_vars.iter().any(|tv| !bound_vars.contains(tv)) {
                                return Err(err_trait_var(&c.trait_name, &c.span));
                            }
                            if c.effect
                                .as_ref()
                                .is_some_and(|e| matches!(e.tail, TypeEffectTail::OpenVar(_)))
                            {
                                return Err(err_trait_eff(&c.trait_name, &c.span));
                            }
                        }
                        stack.push(Work::Surface(ty, next_depth));
                        for hf in has_fields.iter().rev() {
                            for (_, fte) in hf.fields.iter().rev() {
                                stack.push(Work::Surface(fte, next_depth));
                            }
                        }
                    }
                    TypeExpr::Unit
                    | TypeExpr::Int
                    | TypeExpr::Float
                    | TypeExpr::Bool
                    | TypeExpr::String
                    | TypeExpr::Never
                    | TypeExpr::LitBool(_)
                    | TypeExpr::LitInt(_)
                    | TypeExpr::LitString(_)
                    | TypeExpr::LitKeyword(_)
                    | TypeExpr::InferIntersection => {}
                },
                Work::Portable(pte, param_count, sp, _) => match pte {
                    PortableTypeExpr::Var(idx) => {
                        if (*idx as usize) >= param_count {
                            return Err(Syntax::error(
                                &format!(
                                    "Undeclared type variable in transparent alias referenced by nominal type declaration `{}`",
                                    decl_name
                                ),
                                sp,
                            ));
                        }
                    }
                    PortableTypeExpr::Wildcard => return Err(err_wildcard(sp)),
                    PortableTypeExpr::Record { fields, open } => {
                        if *open {
                            return Err(err_open_rec(sp));
                        }
                        for (_, fte) in fields.iter().rev() {
                            stack.push(Work::Portable(fte, param_count, sp, next_depth));
                        }
                    }
                    PortableTypeExpr::Function { arg, ret, effects } => {
                        if effects
                            .as_ref()
                            .is_some_and(|e| matches!(e.tail, PortableEffectTail::OpenVar(_)))
                        {
                            return Err(err_eff(sp));
                        }
                        stack.push(Work::Portable(ret, param_count, sp, next_depth));
                        stack.push(Work::Portable(arg, param_count, sp, next_depth));
                    }
                    PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                        stack.push(Work::Portable(inner, param_count, sp, next_depth));
                    }
                    PortableTypeExpr::Tuple(xs)
                    | PortableTypeExpr::Union(xs)
                    | PortableTypeExpr::Intersection(xs) => {
                        for x in xs.iter().rev() {
                            stack.push(Work::Portable(x, param_count, sp, next_depth));
                        }
                    }
                    PortableTypeExpr::Named(sub_name, sub_args) => {
                        stack.push(Work::CheckAlias(sub_name.as_str(), true, sp, next_depth));
                        for arg in sub_args.iter().rev() {
                            stack.push(Work::Portable(arg, param_count, sp, next_depth));
                        }
                    }
                    PortableTypeExpr::Constrained {
                        constraints,
                        has_fields,
                        ty,
                    } => {
                        if has_fields.iter().any(|hf| (hf.var as usize) >= param_count) {
                            return Err(err_has_var(sp));
                        }
                        for c in constraints {
                            if c.type_vars.iter().any(|&tv| (tv as usize) >= param_count) {
                                return Err(err_trait_var(&c.trait_name, sp));
                            }
                            if c.effect
                                .as_ref()
                                .is_some_and(|e| matches!(e.tail, PortableEffectTail::OpenVar(_)))
                            {
                                return Err(err_trait_eff(&c.trait_name, sp));
                            }
                        }
                        stack.push(Work::Portable(ty, param_count, sp, next_depth));
                        for hf in has_fields.iter().rev() {
                            for (_, fte) in hf.fields.iter().rev() {
                                stack.push(Work::Portable(fte, param_count, sp, next_depth));
                            }
                        }
                    }
                    PortableTypeExpr::Unit
                    | PortableTypeExpr::Int
                    | PortableTypeExpr::Float
                    | PortableTypeExpr::Bool
                    | PortableTypeExpr::String
                    | PortableTypeExpr::Never
                    | PortableTypeExpr::LitBool(_)
                    | PortableTypeExpr::LitInt(_)
                    | PortableTypeExpr::LitString(_)
                    | PortableTypeExpr::LitKeyword(_) => {}
                },
            }
        }
        Ok(())
    }

    pub(super) fn validate_type_decl(
        &mut self,
        td: &TypeDecl<Spanned<SST>, UniqueSymbol>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let is_nominal = matches!(
            &td.body,
            TypeDeclBody::Record { .. } | TypeDeclBody::Adt(_)
        );
        if is_nominal {
            let bound_vars: HashSet<SharedSymbol> = td.params.iter().copied().collect();
            let mut visiting_aliases: HashSet<String> = HashSet::new();
            let mut unify_steps = self.limits.unify_steps;
            let closed_res = match &td.body {
                TypeDeclBody::Adt(variants) => variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .try_for_each(|payload_te| {
                        self.validate_nominal_type_expr_closed(
                            payload_te,
                            &td.name,
                            &bound_vars,
                            &mut visiting_aliases,
                            &mut unify_steps,
                        )
                    }),
                TypeDeclBody::Record { fields, .. } => fields.iter().try_for_each(|(_, fte)| {
                    self.validate_nominal_type_expr_closed(
                        fte,
                        &td.name,
                        &bound_vars,
                        &mut visiting_aliases,
                        &mut unify_steps,
                    )
                }),
                TypeDeclBody::Alias(_) | TypeDeclBody::Contract { .. } => Ok(()),
            };
            self.limits.unify_steps = unify_steps;
            closed_res?;
        }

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
                if self.portable_alias_has_cycle(
                    target,
                    &mut visiting,
                    &mut acyclic,
                    &mut budget,
                    0,
                    span,
                )? {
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
        &mut self,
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
                        if let Some(tag) = self.effects.effect_tags_by_name.get(other).cloned() {
                            self.record_session_effect_tag_lookup(&tag);
                            tags.insert(tag);
                        } else if let Some(expanded) = self.effects.effect_aliases.get(other).cloned()
                        {
                            self.record_session_effect_alias_lookup(other);
                            for t in expanded {
                                self.record_session_effect_tag_lookup(&t);
                                tags.insert(t);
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
        Self::debit_resolve_type_budget(
            &mut self.limits.resolve_type_budget,
            Self::ty_str_cost(name),
            span,
        )?;
        self.debit_effect_tag_names_cost(&row.tags, span)?;
        let expanded: Vec<EffectTag> = self
            .resolve_effect_tag_names(&row.tags, span)?
            .into_iter()
            .collect();
        self.insert_scoped_effect_alias(name.to_string(), expanded);
        Ok(())
    }

    /// Rejects any generative `effect` owned by a non-root local block scope
    /// that escapes in `eff`, in a returned value/closure type `result_ty`, in
    /// any mutated pre-existing outer unification variable (`TyVarId` /
    /// `RowVarId`), or through a captured outer `mut` binding without its
    /// `Ty::EffectHandle` escaping alongside it (preventing uncatchable
    /// closure-private aborts). Any local effect whose handle IS returned
    /// transfers ownership up to the enclosing block scope so dropping the
    /// handle later is still caught.
    pub(super) fn check_no_escaping_local_effects(
        &mut self,
        frame: super::EffectScopeFrame,
        result_ty: &Ty,
        eff: &EffectRow,
        pre_mut_len: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        self.check_no_escaping_local_effects_many(
            frame,
            &[result_ty],
            &[],
            &[],
            &[],
            eff,
            pre_mut_len,
            &super::AdtEscapeVisibility::ActiveScope,
            span,
        )
    }

    #[inline]
    fn charge_escape_steps(unify_steps: &mut usize, delta: usize, span: &Span) -> Result<(), Syntax> {
        super::cost::charge_unify_steps(
            unify_steps,
            delta,
            "Type inference exceeded unification complexity limit while checking local effect escape",
            span,
        )
    }

    fn scan_smartmatch_escape(
        &self,
        sm: &super::traits::DeferredSmartMatch,
        ctx: &mut EscapeScanCtx<'_, '_>,
    ) -> Result<(), Syntax> {
        self.collect_effect_row_tag_ids(
            &sm.eff,
            ctx.fn_tags,
            ctx.visited_row,
            ctx.unify_steps,
            ctx.span,
        )?;
        self.collect_effect_handles_and_fn_tags_inner(&sm.lhs_ty, None, None, 0, ctx)?;
        self.collect_effect_handles_and_fn_tags_inner(&sm.rhs_ty, None, None, 0, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_local_effect_escape_channels(
        &self,
        frame: &super::EffectScopeFrame,
        result_tys: &[&Ty],
        non_handle_tys: &[&Ty],
        extra_eff_rows: &[&EffectRow],
        eff: &EffectRow,
        mut_bound: usize,
        pending_smartmatches: Option<&[super::traits::DeferredSmartMatch]>,
        returned_handles: &mut HashSet<u64>,
        co_located_handles: &mut HashSet<u64>,
        result_fn_tags: &mut HashSet<u64>,
        side_channel_tags: &mut HashSet<u64>,
        delivery_memo: &mut EscapeDeliveryCache,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited: HashSet<(TyVarId, bool)> = HashSet::new();
        let mut visited_row: HashSet<(RowVarId, bool)> = HashSet::new();
        let mut visited_named: HashSet<String> = HashSet::new();
        let mut ctx = EscapeScanCtx {
            fn_tags: side_channel_tags,
            visited: &mut visited,
            visited_row: &mut visited_row,
            visited_named: &mut visited_named,
            delivery_memo,
            adt_vis,
            unify_steps,
            span,
        };

        self.collect_effect_row_tag_ids(eff, ctx.fn_tags, ctx.visited_row, ctx.unify_steps, ctx.span)?;
        for extra_eff in extra_eff_rows {
            self.collect_effect_row_tag_ids(
                extra_eff,
                ctx.fn_tags,
                ctx.visited_row,
                ctx.unify_steps,
                ctx.span,
            )?;
        }

        if let Some(sms) = pending_smartmatches {
            for sm in sms {
                self.scan_smartmatch_escape(sm, &mut ctx)?;
            }
        } else {
            for sm_frame in &self.traits.smartmatch_stack {
                for sm in sm_frame {
                    self.scan_smartmatch_escape(sm, &mut ctx)?;
                }
            }
        }

        // Defense-in-depth: scan every still-pending deferred tuple-index
        // constraint for local effect tags, matching `smartmatch_stack` so an
        // unresolved projection cannot silently bridge a local effect out of
        // its declaring scope.
        for ti_frame in &self.traits.tuple_index_stack {
            for ti in ti_frame {
                Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
                if self.traits.solved_tuple_indices.contains_key(&ti.id) {
                    continue;
                }
                self.collect_effect_handles_and_fn_tags_inner(
                    &ti.target_ty,
                    None,
                    None,
                    0,
                    &mut ctx,
                )?;
                self.collect_effect_handles_and_fn_tags_inner(
                    &ti.elem_ty,
                    None,
                    None,
                    0,
                    &mut ctx,
                )?;
            }
        }

        // Scan the scope's direct return value(s) into `result_fn_tags` with its
        // own `visited_named` / `visited` maps so `result_ty` cannot poison the
        // side-channel walk (and vice versa).
        {
            let mut res_visited: HashSet<(TyVarId, bool)> = HashSet::new();
            let mut res_visited_row: HashSet<(RowVarId, bool)> = HashSet::new();
            let mut res_visited_named: HashSet<String> = HashSet::new();
            let mut res_ctx = EscapeScanCtx {
                fn_tags: result_fn_tags,
                visited: &mut res_visited,
                visited_row: &mut res_visited_row,
                visited_named: &mut res_visited_named,
                delivery_memo: ctx.delivery_memo,
                adt_vis: ctx.adt_vis,
                unify_steps: ctx.unify_steps,
                span: ctx.span,
            };
            for result_ty in result_tys {
                self.collect_effect_handles_and_fn_tags_inner(
                    result_ty,
                    Some(returned_handles),
                    Some(co_located_handles),
                    0,
                    &mut res_ctx,
                )?;
            }
        }

        for non_handle_ty in non_handle_tys {
            self.collect_effect_handles_and_fn_tags_inner(non_handle_ty, None, None, 0, &mut ctx)?;
        }

        for &(sym, _) in &self.scopes.live_mut_syms[..mut_bound] {
            if let Some(sch) = self.scopes.env.get(&sym) {
                self.collect_effect_handles_and_fn_tags_inner(&sch.ty, None, None, 0, &mut ctx)?;
            }
        }

        // Scan every pre-existing outer `RowVarId` mutated during this scope
        // (metered unconditionally per entry). Bare outer row variables never
        // deliver an `EffectHandle`.
        let mut seen_mut_row: HashSet<RowVarId> = HashSet::new();
        let row_log_start = frame
            .pre_mut_row_log_len
            .min(self.effects.mutated_row_vars.len());
        for &rv in &self.effects.mutated_row_vars[row_log_start..] {
            Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
            if rv.0 >= frame.pre_row_vars_len || !seen_mut_row.insert(rv) {
                continue;
            }
            match self.arena.row_vars.get(rv.0) {
                Some(super::RowVarState::LinkEffect(erow)) => {
                    self.collect_effect_row_tag_ids(
                        erow,
                        ctx.fn_tags,
                        ctx.visited_row,
                        ctx.unify_steps,
                        ctx.span,
                    )?;
                }
                Some(super::RowVarState::LinkField(frow)) => {
                    self.scan_field_row_escape(frow, true, None, None, true, 0, &mut ctx)?;
                }
                Some(super::RowVarState::UnboundField {
                    homogeneous: Some(hom),
                    ..
                }) => {
                    self.collect_effect_handles_and_fn_tags_inner(hom, None, None, 0, &mut ctx)?;
                }
                _ => {}
            }
        }

        // Scan every pre-existing outer `TyVarId` mutated during this scope,
        // deduplicated by pruned root and metered unconditionally per entry.
        // Mutated outer unification variables are non-handle-delivering side
        // channels (including sealed `opaque` box setters and outer
        // `EffectHandle` payloads) and MUST NEVER use `run_colocated_branch_scan`
        // or be excused by `returned_handles` (`set-and-return` soundness).
        let mut seen_mut_ty: HashSet<TyVarId> = HashSet::new();
        let ty_log_start = frame
            .pre_mut_ty_log_len
            .min(self.effects.mutated_ty_vars.len());
        for &tv in &self.effects.mutated_ty_vars[ty_log_start..] {
            Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
            if tv.0 >= frame.pre_ty_vars_len {
                continue;
            }
            let mut cur_id = tv;
            let mut chain_seen = false;
            loop {
                if !seen_mut_ty.insert(cur_id) {
                    chain_seen = true;
                    break;
                }
                Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
                match self.arena.ty_vars.get(cur_id.0) {
                    Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                        cur_id = *next_id;
                    }
                    _ => break,
                }
            }
            if chain_seen {
                continue;
            }
            match self.arena.ty_vars.get(cur_id.0) {
                Some(super::TyVarState::Unbound {
                    record: Some(_), ..
                }) => {
                    self.collect_effect_handles_and_fn_tags_inner(
                        &Ty::Var(cur_id),
                        None,
                        None,
                        0,
                        &mut ctx,
                    )?;
                }
                Some(super::TyVarState::Link(target)) => {
                    if matches!(
                        target,
                        Ty::Unit
                            | Ty::Bool
                            | Ty::Int
                            | Ty::Float
                            | Ty::Rat
                            | Ty::String
                            | Ty::Keyword
                            | Ty::Bytes
                            | Ty::FloatArray
                            | Ty::Regex
                            | Ty::Never
                            | Ty::Skolem(_, _)
                            | Ty::Singleton(_)
                    ) {
                        continue;
                    }
                    self.collect_effect_handles_and_fn_tags_inner(target, None, None, 0, &mut ctx)?;
                }
                _ => {}
            }
        }

        // Scan every dynamically-dispatched escape payload (`raise`, `warn`,
        // `k.restart`, `k.try-restart`, instantiated/linked sink type/row vars,
        // and solved sink trait constraints) observed inside this scope.
        let payload_log_start = frame
            .pre_payload_log_len
            .min(self.effects.escape_payloads.len());
        for payload in &self.effects.escape_payloads[payload_log_start..] {
            Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
            match payload {
                super::EscapePayload::Ty(payload_ty)
                | super::EscapePayload::LocalOnlyTy(payload_ty) => {
                    self.collect_effect_handles_and_fn_tags_inner(
                        payload_ty, None, None, 0, &mut ctx,
                    )?;
                }
                super::EscapePayload::EffectRow(erow) => {
                    self.collect_effect_row_tag_ids(
                        erow,
                        ctx.fn_tags,
                        ctx.visited_row,
                        ctx.unify_steps,
                        ctx.span,
                    )?;
                }
                super::EscapePayload::FieldRow(frow) => {
                    self.scan_field_row_escape(frow, true, None, None, true, 0, &mut ctx)?;
                }
            }
        }

        // Scan any still-pending trait constraint created within this effect
        // scope (`wc.id >= frame.pre_constraint_id`) that may resolve to an
        // escape-sink `impl` or local given dictionary. Pre-existing outer
        // constraints (`wc.id < frame.pre_constraint_id`) cannot statically
        // contain tags declared after `push_effect_scope()`, and any mutation
        // to their type/row variables inside this scope is already scanned
        // unconditionally via `mutated_ty_vars`/`mutated_row_vars`.
        for wc_frame in &self.traits.wanted_stack {
            for wc in wc_frame {
                Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
                if wc.id < frame.pre_constraint_id || !self.wanted_may_hit_escape_sink_impl(wc) {
                    continue;
                }
                self.collect_effect_handles_and_fn_tags_inner(&wc.ty, None, None, 0, &mut ctx)?;
                if let Some(ref mty) = wc.method_ty {
                    self.collect_effect_handles_and_fn_tags_inner(mty, None, None, 0, &mut ctx)?;
                }
                if let Some(ref weff) = wc.effect {
                    self.collect_effect_row_tag_ids(
                        weff,
                        ctx.fn_tags,
                        ctx.visited_row,
                        ctx.unify_steps,
                        ctx.span,
                    )?;
                }
            }
        }

        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_no_escaping_local_effects_many(
        &mut self,
        frame: super::EffectScopeFrame,
        result_tys: &[&Ty],
        non_handle_tys: &[&Ty],
        extra_eff_rows: &[&EffectRow],
        extra_escaping_tag_ids: &[u64],
        eff: &EffectRow,
        pre_mut_len: usize,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        span: &Span,
    ) -> Result<(), Syntax> {
        if frame.tags.is_empty() {
            return Ok(());
        }
        let mut returned_handles: HashSet<u64> = HashSet::new();
        let mut co_located_handles: HashSet<u64> = HashSet::new();
        let mut result_fn_tags: HashSet<u64> = extra_escaping_tag_ids.iter().copied().collect();
        let mut side_channel_tags: HashSet<u64> = HashSet::new();
        let mut delivery_memo = EscapeDeliveryCache::default();
        let mut_bound = pre_mut_len.min(self.scopes.live_mut_syms.len());

        // Propagate effects from concrete deferred smartmatches without ever
        // mutating outer `smartmatch_stack` frames while inside speculative
        // backtracking (`trail_depth > 0`), so rollback cannot lose deferred `~~`.
        if self.arena.trail_depth == 0 {
            self.drain_all_concrete_smartmatches(span)?;
            let mut unify_steps = self.limits.unify_steps;
            let scan_res = self.scan_local_effect_escape_channels(
                &frame,
                result_tys,
                non_handle_tys,
                extra_eff_rows,
                eff,
                mut_bound,
                None,
                &mut returned_handles,
                &mut co_located_handles,
                &mut result_fn_tags,
                &mut side_channel_tags,
                &mut delivery_memo,
                adt_vis,
                &mut unify_steps,
                span,
            );
            self.limits.unify_steps = unify_steps;
            scan_res?;
        } else {
            let total_pending: usize = self.traits.smartmatch_stack.iter().map(Vec::len).sum();
            let has_pending_ti = total_pending == 0 && self.has_pending_tuple_indices();
            let mut has_pending_wanted = false;
            if total_pending == 0 && !has_pending_ti {
                'scan_wanted: for f in &self.traits.wanted_stack {
                    for wc in f {
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1,
                            "Type inference exceeded unification complexity limit while checking escaping local effects",
                            span,
                        )?;
                        if !self.is_constraint_blocked_by_active_decl_scopes(
                            wc.origin_id,
                            &wc.trait_name,
                        ) {
                            has_pending_wanted = true;
                            break 'scan_wanted;
                        }
                    }
                }
            }
            if total_pending == 0 && !has_pending_ti && !has_pending_wanted {
                let mut unify_steps = self.limits.unify_steps;
                let scan_res = self.scan_local_effect_escape_channels(
                    &frame,
                    result_tys,
                    non_handle_tys,
                    extra_eff_rows,
                    eff,
                    mut_bound,
                    Some(&[]),
                    &mut returned_handles,
                    &mut co_located_handles,
                    &mut result_fn_tags,
                    &mut side_channel_tags,
                    &mut delivery_memo,
                    adt_vis,
                    &mut unify_steps,
                    span,
                );
                self.limits.unify_steps = unify_steps;
                scan_res?;
            } else {
                if total_pending > 0 {
                    self.charge_pending_smartmatches_cost(span)?;
                }
                let mut pending_sm: Vec<super::traits::DeferredSmartMatch> = self
                    .traits
                    .smartmatch_stack
                    .iter()
                    .flat_map(|sm_frame| sm_frame.iter().cloned())
                    .collect();
                let probe_mark = self.begin_trail();
                let mut probe_wanted = Vec::new();
                let probe_res: Result<Vec<super::traits::DeferredSmartMatch>, Syntax> = (|| {
                    loop {
                        let ti_changed = self.drain_active_tuple_indices_progress(span)?;
                        let sm_changed = if !pending_sm.is_empty() {
                            let (still_pending, changed) = self
                                .drain_resolved_smartmatches_progress(
                                    core::mem::take(&mut pending_sm),
                                    &mut probe_wanted,
                                    true,
                                )?;
                            pending_sm = still_pending;
                            changed
                        } else {
                            false
                        };
                        let probe_wanted_changed =
                            self.improve_wanted_slice_progress(&probe_wanted)?;
                        let mut active_wanted_changed = false;
                        let wanted_frame_count = self.traits.wanted_stack.len();
                        for w_idx in (0..wanted_frame_count).rev() {
                            if self.traits.wanted_stack[w_idx].is_empty() {
                                continue;
                            }
                            let frame_w = core::mem::take(&mut self.traits.wanted_stack[w_idx]);
                            let imp_res = self.improve_wanted_slice_progress(&frame_w);
                            let extra =
                                core::mem::replace(&mut self.traits.wanted_stack[w_idx], frame_w);
                            self.traits.wanted_stack[w_idx].extend(extra);
                            if imp_res? {
                                active_wanted_changed = true;
                            }
                        }
                        let any_changed = ti_changed
                            || sm_changed
                            || probe_wanted_changed
                            || active_wanted_changed;
                        if !any_changed {
                            break;
                        }
                        super::cost::charge_unify_steps(
                            &mut self.limits.unify_steps,
                            1,
                            "Type inference exceeded unification complexity limit while resolving smartmatches",
                            span,
                        )?;
                    }
                    Ok(pending_sm)
                })();
                match probe_res {
                    Ok(still_pending) => {
                        // Expose all probe-created wanted constraints to
                        // `scan_local_effect_escape_channels` before rolling
                        // back `probe_mark` (`rollback_trail` restores
                        // `wanted_stack` cleanly to `probe_mark.wanted_top_len`).
                        if !probe_wanted.is_empty() {
                            if let Some(top_w) = self.traits.wanted_stack.last_mut() {
                                top_w.extend(probe_wanted);
                            } else {
                                self.traits.wanted_stack.push(probe_wanted);
                            }
                        }
                        let mut unify_steps = self.limits.unify_steps;
                        // Scan every escaping channel BEFORE rolling back `probe_mark`
                        // so links and wanted constraints produced by fixed-point
                        // tuple-index and smartmatch probing are observed.
                        let collect_res = self.scan_local_effect_escape_channels(
                            &frame,
                            result_tys,
                            non_handle_tys,
                            extra_eff_rows,
                            eff,
                            mut_bound,
                            Some(&still_pending),
                            &mut returned_handles,
                            &mut co_located_handles,
                            &mut result_fn_tags,
                            &mut side_channel_tags,
                            &mut delivery_memo,
                            adt_vis,
                            &mut unify_steps,
                            span,
                        );
                        self.limits.unify_steps = unify_steps;
                        self.rollback_trail(probe_mark);
                        collect_res?;
                    }
                    Err(err) => {
                        self.rollback_trail(probe_mark);
                        return Err(err);
                    }
                }
            }
        }

        for tag in frame.tags {
            if side_channel_tags.contains(&tag.id) {
                return Err(Syntax::error(
                    &format!(
                        "Local effect `{}` escapes its declaring scope without its handle and can never be handled by callers; handle it inside this scope, return its handle, or declare it at top level",
                        tag.name
                    ),
                    span,
                ));
            } else if returned_handles.contains(&tag.id) {
                if let Some(parent) = self.effects.effect_scope_stack.last_mut() {
                    Self::push_effect_tag_dedup(&mut parent.tags, tag);
                }
            } else if result_fn_tags.contains(&tag.id) {
                return Err(Syntax::error(
                    &format!(
                        "Local effect `{}` escapes its declaring scope without its handle and can never be handled by callers; handle it inside this scope, return its handle, or declare it at top level",
                        tag.name
                    ),
                    span,
                ));
            } else if co_located_handles.contains(&tag.id) {
                if let Some(parent) = self.effects.effect_scope_stack.last_mut() {
                    Self::push_effect_tag_dedup(&mut parent.tags, tag);
                }
            }
        }
        Ok(())
    }

    /// Defense-in-depth escape check for rigid `impl` / contract effect-parameter
    /// Skolem tags across the enclosing `eff`, pre-existing outer `mut` bindings,
    /// and outer deferred smartmatches.
    pub(super) fn check_no_escaping_impl_effect_skolems(
        &mut self,
        skolem_eff_tags: &[EffectTag],
        eff: &EffectRow,
        pre_mut_len: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if skolem_eff_tags.is_empty() {
            return Ok(());
        }
        let mut leaked_tags: HashSet<u64> = HashSet::new();
        let mut visited: HashSet<(TyVarId, bool)> = HashSet::new();
        let mut visited_row: HashSet<(RowVarId, bool)> = HashSet::new();
        let mut visited_named: HashSet<String> = HashSet::new();
        let mut delivery_memo = EscapeDeliveryCache::default();
        let mut unify_steps = self.limits.unify_steps;
        let mut_bound = pre_mut_len.min(self.scopes.live_mut_syms.len());
        let scan_res: Result<(), Syntax> = (|| {
            let adt_vis = super::AdtEscapeVisibility::ActiveScope;
            let mut ctx = EscapeScanCtx {
                fn_tags: &mut leaked_tags,
                visited: &mut visited,
                visited_row: &mut visited_row,
                visited_named: &mut visited_named,
                delivery_memo: &mut delivery_memo,
                adt_vis: &adt_vis,
                unify_steps: &mut unify_steps,
                span,
            };
            self.collect_effect_row_tag_ids(
                eff,
                ctx.fn_tags,
                ctx.visited_row,
                ctx.unify_steps,
                ctx.span,
            )?;
            for &(sym, _) in &self.scopes.live_mut_syms[..mut_bound] {
                if let Some(sch) = self.scopes.env.get(&sym) {
                    self.collect_effect_handles_and_fn_tags_inner(&sch.ty, None, None, 0, &mut ctx)?;
                }
            }
            for frame in &self.traits.smartmatch_stack {
                for sm in frame {
                    self.scan_smartmatch_escape(sm, &mut ctx)?;
                }
            }
            Ok(())
        })();
        self.limits.unify_steps = unify_steps;
        scan_res?;
        for tag in skolem_eff_tags {
            if leaked_tags.contains(&tag.id) {
                return Err(Syntax::error(
                    &format!(
                        "Rigid polymorphic effect variable `{}` cannot escape its `impl` or contract scope",
                        tag.name
                    ),
                    span,
                ));
            }
        }
        Ok(())
    }

    fn collect_effect_row_tag_ids(
        &self,
        row: &EffectRow,
        tag_ids: &mut HashSet<u64>,
        visited_row: &mut HashSet<(RowVarId, bool)>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut cur = row;
        loop {
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            match cur {
                EffectRow::Empty => return Ok(()),
                EffectRow::Extend { tag, tail } => {
                    tag_ids.insert(tag.id);
                    cur = tail;
                }
                EffectRow::Var(id) => {
                    if !visited_row.insert((*id, false)) {
                        return Ok(());
                    }
                    match self.arena.row_vars.get(id.0) {
                        Some(super::RowVarState::LinkEffect(next)) => cur = next,
                        _ => return Ok(()),
                    }
                }
            }
        }
    }

    /// Collects every non-opaque, unsealed `TypeDef::Adt` canonical name
    /// publicly exported by `exports` (or any transitively nested exported
    /// submodule) into `out`, metering every module/type entry against
    /// `MAX_UNIFY_STEPS`.
    fn collect_module_exported_adt_qnames(
        exports: &super::ModuleExports,
        out: &mut HashSet<String>,
        seen_mods: &mut HashSet<usize>,
        unify_steps: &mut usize,
        depth: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        if depth > super::MAX_TY_WALK_DEPTH {
            return Ok(());
        }
        let ptr = exports.data_ptr();
        if !seen_mods.insert(ptr) {
            return Ok(());
        }
        for (tdef, _) in exports.traits.types.values() {
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            if let TypeDef::Adt(a) = tdef {
                if !a.is_opaque && !a.sealed {
                    out.insert(a.qualified_name.clone());
                }
            }
        }
        for sub in exports.nested.values() {
            Self::collect_module_exported_adt_qnames(
                sub,
                out,
                seen_mods,
                unify_steps,
                depth + 1,
                span,
            )?;
        }
        Ok(())
    }

    fn collect_outer_module_adt_qnames(
        &self,
        excluded_mod_syms: Option<&HashSet<UniqueSymbol>>,
        out: &mut HashSet<String>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut seen_mods: HashSet<usize> = HashSet::new();
        for (sym, exports) in self.scopes.modules.iter() {
            *unify_steps = unify_steps.saturating_add(1);
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            if self.scopes.dead_mod_syms.contains_key(sym) {
                continue;
            }
            if excluded_mod_syms.is_some_and(|ex| ex.contains(sym)) {
                continue;
            }
            Self::collect_module_exported_adt_qnames(
                exports,
                out,
                &mut seen_mods,
                unify_steps,
                0,
                span,
            )?;
        }
        Ok(())
    }

    fn build_accessible_adt_qnames(
        &self,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<HashSet<String>, Syntax> {
        let mut out: HashSet<String> = HashSet::new();
        match adt_vis {
            super::AdtEscapeVisibility::ActiveScope => {
                for d in self.scopes.type_defs.values() {
                    *unify_steps = unify_steps.saturating_add(1);
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    if let TypeDef::Adt(a) = d {
                        if !a.is_opaque && !a.sealed {
                            out.insert(a.qualified_name.clone());
                        }
                    }
                }
                self.collect_outer_module_adt_qnames(None, &mut out, unify_steps, span)?;
            }
            super::AdtEscapeVisibility::ExitingLexicalScope {
                excluded_type_def_keys,
                restored_qnames,
                excluded_mod_syms,
                ..
            } => {
                out.extend(restored_qnames.iter().cloned());
                for (k, d) in &self.scopes.type_defs {
                    *unify_steps = unify_steps.saturating_add(1);
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    if excluded_type_def_keys.contains(k) {
                        continue;
                    }
                    if let TypeDef::Adt(a) = d {
                        if !a.is_opaque && !a.sealed {
                            out.insert(a.qualified_name.clone());
                        }
                    }
                }
                self.collect_outer_module_adt_qnames(
                    Some(excluded_mod_syms),
                    &mut out,
                    unify_steps,
                    span,
                )?;
            }
            super::AdtEscapeVisibility::ExitingModule { exported_qnames } => {
                out.extend(exported_qnames.iter().cloned());
                for d in self.scopes.type_defs.values() {
                    *unify_steps = unify_steps.saturating_add(1);
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    if let TypeDef::Adt(a) = d {
                        if !a.is_opaque && !a.sealed {
                            out.insert(a.qualified_name.clone());
                        }
                    }
                }
                self.collect_outer_module_adt_qnames(None, &mut out, unify_steps, span)?;
            }
        }
        Ok(out)
    }

    /// Returns `true` iff callers outside the exiting scope/module can
    /// legally import or pattern-match `adt`'s constructors. Private/out-of-scope
    /// non-opaque ADTs MUST NOT deliver handles because callers cannot
    /// destructure them to obtain the wrapped `EffectHandle`.
    fn is_adt_accessible_for_escape(
        &self,
        adt: &super::AdtDef,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        cache: &mut EscapeDeliveryCache,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if adt.is_opaque || adt.sealed {
            return Ok(false);
        }
        let qname = adt.qualified_name.as_str();
        if let super::AdtEscapeVisibility::ExitingLexicalScope { exiting_qnames, .. } = adt_vis {
            if exiting_qnames.contains(qname) {
                return Ok(false);
            }
        }
        if cache.accessible_adts.is_none() {
            cache.accessible_adts =
                Some(self.build_accessible_adt_qnames(adt_vis, unify_steps, span)?);
        }
        Ok(cache
            .accessible_adts
            .as_ref()
            .is_some_and(|set| set.contains(qname)))
    }

    /// Computes monotone handle-delivery modes for each type parameter of a
    /// nominal `TypeDef` (`UnconditionalProduct`, `CoLocatedBranch`, or `None`),
    /// distinct from algebraic subtyping variance so double-negated callbacks,
    /// double-negated types, opaque wrappers, and private/out-of-scope ADTs
    /// never forge handle ownership.
    ///
    /// Threads cumulative `depth` across all mutual recursion with
    /// `scan_pte_handle_delivery` and `mark_pte_vars_disallowed`, failing closed
    /// conservatively to `ParamDelivery::None` whenever `depth > MAX_TY_WALK_DEPTH`.
    #[allow(clippy::too_many_arguments)]
    fn type_def_handle_delivery_modes(
        &self,
        name: &str,
        memo: &mut EscapeDeliveryCache,
        visiting: &mut HashSet<String>,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(Vec<ParamDelivery>, bool), Syntax> {
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        let Some(def) = self.lookup_canonical_type_def(name) else {
            return Ok((Vec::new(), false));
        };
        let qname = def.qualified_name();
        if let Some(cached) = memo.modes.get(qname) {
            return Ok((cached.clone(), false));
        }
        let (param_count, is_blocked) = match def {
            TypeDef::Adt(adt) => (
                adt.param_count,
                !self.is_adt_accessible_for_escape(adt, adt_vis, memo, unify_steps, span)?,
            ),
            TypeDef::Record(rec) => (rec.param_count, rec.is_opaque || rec.sealed),
            TypeDef::Alias { param_count, .. } | TypeDef::Contract { param_count, .. } => {
                (*param_count, false)
            }
        };
        if param_count == 0 || is_blocked {
            let res = vec![ParamDelivery::None; param_count];
            memo.modes.insert(qname.to_string(), res.clone());
            return Ok((res, false));
        }
        if depth > super::MAX_TY_WALK_DEPTH {
            return Ok((vec![ParamDelivery::None; param_count], true));
        }
        if !visiting.insert(qname.to_string()) {
            return Ok((vec![ParamDelivery::None; param_count], true));
        }
        let mut uncond = vec![false; param_count];
        let mut data_pos = vec![false; param_count];
        let mut disallowed = vec![false; param_count];
        let mut hit_cycle = false;
        let scan_res: Result<(), Syntax> = match def {
            TypeDef::Record(rec) => {
                for (_, fty) in &rec.fields {
                    self.scan_pte_handle_delivery(
                        fty,
                        qname,
                        param_count,
                        true,
                        &mut uncond,
                        &mut data_pos,
                        &mut disallowed,
                        memo,
                        visiting,
                        adt_vis,
                        &mut hit_cycle,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            TypeDef::Alias { target, .. } => self.scan_pte_handle_delivery(
                target,
                qname,
                param_count,
                true,
                &mut uncond,
                &mut data_pos,
                &mut disallowed,
                memo,
                visiting,
                adt_vis,
                &mut hit_cycle,
                depth + 1,
                unify_steps,
                span,
            ),
            TypeDef::Contract { base, .. } => self.scan_pte_handle_delivery(
                base,
                qname,
                param_count,
                true,
                &mut uncond,
                &mut data_pos,
                &mut disallowed,
                memo,
                visiting,
                adt_vis,
                &mut hit_cycle,
                depth + 1,
                unify_steps,
                span,
            ),
            TypeDef::Adt(adt) => {
                let single_ctor = adt.constructors.len() == 1;
                for payload in adt.constructors.values().flatten() {
                    self.scan_pte_handle_delivery(
                        payload,
                        qname,
                        param_count,
                        single_ctor,
                        &mut uncond,
                        &mut data_pos,
                        &mut disallowed,
                        memo,
                        visiting,
                        adt_vis,
                        &mut hit_cycle,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
        };
        visiting.remove(qname);
        scan_res?;
        let mut modes = Vec::with_capacity(param_count);
        for i in 0..param_count {
            let mode = if uncond[i] {
                ParamDelivery::UnconditionalProduct
            } else if data_pos[i] && !disallowed[i] {
                ParamDelivery::CoLocatedBranch
            } else {
                ParamDelivery::None
            };
            modes.push(mode);
        }
        if !hit_cycle {
            memo.modes.insert(qname.to_string(), modes.clone());
        }
        Ok((modes, hit_cycle))
    }

    #[allow(clippy::too_many_arguments)]
    fn mark_pte_vars_disallowed(
        &self,
        pte: &PortableTypeExpr,
        param_count: usize,
        disallowed: &mut [bool],
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        super::walk::visit_portable_ty(pte, depth, true, |node, d| {
            if d > super::MAX_TY_WALK_DEPTH {
                disallowed.fill(true);
                return super::walk::PortableVisit::SkipChildren;
            }
            if let Err(err) = super::cost::charge_unify_steps(
                unify_steps,
                1,
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ) {
                return super::walk::PortableVisit::Break(Err(err));
            }
            if let PortableTypeExpr::Var(idx) = node {
                if (*idx as usize) < param_count {
                    disallowed[*idx as usize] = true;
                }
            }
            super::walk::PortableVisit::Descend
        })
        .unwrap_or(Ok(()))
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_pte_handle_delivery(
        &self,
        pte: &PortableTypeExpr,
        current_qname: &str,
        param_count: usize,
        in_uncond: bool,
        uncond: &mut [bool],
        data_pos: &mut [bool],
        disallowed: &mut [bool],
        memo: &mut EscapeDeliveryCache,
        visiting: &mut HashSet<String>,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        hit_cycle: &mut bool,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            uncond.fill(false);
            disallowed.fill(true);
            *hit_cycle = true;
            return Ok(());
        }
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        match pte {
            PortableTypeExpr::Var(idx) => {
                let i = *idx as usize;
                if i < param_count {
                    if in_uncond {
                        uncond[i] = true;
                    }
                    data_pos[i] = true;
                }
                Ok(())
            }
            PortableTypeExpr::Tuple(xs) => {
                for x in xs {
                    self.scan_pte_handle_delivery(
                        x,
                        current_qname,
                        param_count,
                        in_uncond,
                        uncond,
                        data_pos,
                        disallowed,
                        memo,
                        visiting,
                        adt_vis,
                        hit_cycle,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.scan_pte_handle_delivery(
                        fty,
                        current_qname,
                        param_count,
                        in_uncond,
                        uncond,
                        data_pos,
                        disallowed,
                        memo,
                        visiting,
                        adt_vis,
                        hit_cycle,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::List(inner) => self.scan_pte_handle_delivery(
                inner,
                current_qname,
                param_count,
                false,
                uncond,
                data_pos,
                disallowed,
                memo,
                visiting,
                adt_vis,
                hit_cycle,
                depth + 1,
                unify_steps,
                span,
            ),
            PortableTypeExpr::Union(xs) => {
                for x in xs {
                    self.scan_pte_handle_delivery(
                        x,
                        current_qname,
                        param_count,
                        false,
                        uncond,
                        data_pos,
                        disallowed,
                        memo,
                        visiting,
                        adt_vis,
                        hit_cycle,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::Named(sub_name, sub_args)
                if (sub_name == "Set" || sub_name == "List") && sub_args.len() == 1 =>
            {
                self.scan_pte_handle_delivery(
                    &sub_args[0],
                    current_qname,
                    param_count,
                    false,
                    uncond,
                    data_pos,
                    disallowed,
                    memo,
                    visiting,
                    adt_vis,
                    hit_cycle,
                    depth + 1,
                    unify_steps,
                    span,
                )
            }
            PortableTypeExpr::Named(sub_name, sub_args)
                if sub_name == "Map" && sub_args.len() == 2 =>
            {
                self.mark_pte_vars_disallowed(
                    &sub_args[0],
                    param_count,
                    disallowed,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                self.scan_pte_handle_delivery(
                    &sub_args[1],
                    current_qname,
                    param_count,
                    false,
                    uncond,
                    data_pos,
                    disallowed,
                    memo,
                    visiting,
                    adt_vis,
                    hit_cycle,
                    depth + 1,
                    unify_steps,
                    span,
                )
            }
            PortableTypeExpr::Named(sub_name, sub_args) => {
                if crate::common::builtin_type_arity(sub_name).is_some() {
                    for sub_arg in sub_args {
                        self.mark_pte_vars_disallowed(
                            sub_arg,
                            param_count,
                            disallowed,
                            depth + 1,
                            unify_steps,
                            span,
                        )?;
                    }
                    return Ok(());
                }
                if let Some(sub_def) = self.lookup_canonical_type_def(sub_name) {
                    let sub_qname = sub_def.qualified_name();
                    if visiting.contains(sub_qname) {
                        *hit_cycle = true;
                        // Only identity self-recursion (`T a b` -> `T a b`)
                        // preserves parameter delivery indices; any permuted
                        // parameter (`Bad b a`), nested wrapper, or mutual cycle
                        // fails closed by marking all referenced vars disallowed.
                        for (j, sub_arg) in sub_args.iter().enumerate() {
                            let is_identity_self_rec = sub_qname == current_qname
                                && matches!(sub_arg, PortableTypeExpr::Var(idx) if *idx as usize == j);
                            if !is_identity_self_rec {
                                self.mark_pte_vars_disallowed(
                                    sub_arg,
                                    param_count,
                                    disallowed,
                                    depth + 1,
                                    unify_steps,
                                    span,
                                )?;
                            }
                        }
                        return Ok(());
                    }
                }
                let (sub_modes, sub_cycle) = self.type_def_handle_delivery_modes(
                    sub_name,
                    memo,
                    visiting,
                    adt_vis,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                if sub_cycle {
                    *hit_cycle = true;
                }
                if sub_modes.len() == sub_args.len() {
                    for (j, sub_arg) in sub_args.iter().enumerate() {
                        match sub_modes[j] {
                            ParamDelivery::UnconditionalProduct => {
                                self.scan_pte_handle_delivery(
                                    sub_arg,
                                    current_qname,
                                    param_count,
                                    in_uncond,
                                    uncond,
                                    data_pos,
                                    disallowed,
                                    memo,
                                    visiting,
                                    adt_vis,
                                    hit_cycle,
                                    depth + 1,
                                    unify_steps,
                                    span,
                                )?;
                            }
                            ParamDelivery::CoLocatedBranch => {
                                self.scan_pte_handle_delivery(
                                    sub_arg,
                                    current_qname,
                                    param_count,
                                    false,
                                    uncond,
                                    data_pos,
                                    disallowed,
                                    memo,
                                    visiting,
                                    adt_vis,
                                    hit_cycle,
                                    depth + 1,
                                    unify_steps,
                                    span,
                                )?;
                            }
                            ParamDelivery::None => {
                                self.mark_pte_vars_disallowed(
                                    sub_arg,
                                    param_count,
                                    disallowed,
                                    depth + 1,
                                    unify_steps,
                                    span,
                                )?;
                            }
                        }
                    }
                } else {
                    for sub_arg in sub_args {
                        self.mark_pte_vars_disallowed(
                            sub_arg,
                            param_count,
                            disallowed,
                            depth + 1,
                            unify_steps,
                            span,
                        )?;
                    }
                }
                Ok(())
            }
            PortableTypeExpr::Function { .. }
            | PortableTypeExpr::Neg(_)
            | PortableTypeExpr::Intersection(_)
            | PortableTypeExpr::Constrained { .. } => self.mark_pte_vars_disallowed(
                pte,
                param_count,
                disallowed,
                depth + 1,
                unify_steps,
                span,
            ),
            _ => Ok(()),
        }
    }

    fn collect_portable_effect_row_tag_ids(
        &self,
        row: &PortableEffectRow,
        fn_tags: &mut HashSet<u64>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if let Some(ref resolved) = row.resolved_tags {
            *unify_steps = unify_steps.saturating_add(resolved.len());
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            for tag in resolved {
                fn_tags.insert(tag.id);
            }
        } else {
            *unify_steps = unify_steps.saturating_add(row.tags.len());
            if *unify_steps > super::MAX_UNIFY_STEPS {
                return Err(Syntax::error(
                    "Type inference exceeded unification complexity limit while checking local effect escape",
                    span,
                ));
            }
            for name in &row.tags {
                if let Some(tag) = self.effects.effect_tags_by_name.get(name) {
                    fn_tags.insert(tag.id);
                } else if let Some(expanded) = self.effects.effect_aliases.get(name) {
                    *unify_steps = unify_steps.saturating_add(expanded.len());
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    for tag in expanded {
                        fn_tags.insert(tag.id);
                    }
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_pte_effect_tags(
        &self,
        pte: &PortableTypeExpr,
        fn_tags: &mut HashSet<u64>,
        visited_named: &mut HashSet<String>,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while checking local effect escape",
                span,
            ));
        }
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        match pte {
            PortableTypeExpr::Function { arg, ret, effects } => {
                if let Some(ref eff_row) = effects {
                    self.collect_portable_effect_row_tag_ids(eff_row, fn_tags, unify_steps, span)?;
                }
                self.collect_pte_effect_tags(arg, fn_tags, visited_named, depth + 1, unify_steps, span)?;
                self.collect_pte_effect_tags(ret, fn_tags, visited_named, depth + 1, unify_steps, span)
            }
            PortableTypeExpr::Named(sub_name, sub_args) => {
                self.collect_type_def_effect_tags(
                    sub_name,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                for arg in sub_args {
                    self.collect_pte_effect_tags(
                        arg,
                        fn_tags,
                        visited_named,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                self.collect_pte_effect_tags(inner, fn_tags, visited_named, depth + 1, unify_steps, span)
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    self.collect_pte_effect_tags(x, fn_tags, visited_named, depth + 1, unify_steps, span)?;
                }
                Ok(())
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, fty) in fields {
                    self.collect_pte_effect_tags(fty, fn_tags, visited_named, depth + 1, unify_steps, span)?;
                }
                Ok(())
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    if let Some(ref eff_row) = c.effect {
                        self.collect_portable_effect_row_tag_ids(
                            eff_row,
                            fn_tags,
                            unify_steps,
                            span,
                        )?;
                    }
                }
                for hf in has_fields {
                    for (_, fty) in &hf.fields {
                        self.collect_pte_effect_tags(
                            fty,
                            fn_tags,
                            visited_named,
                            depth + 1,
                            unify_steps,
                            span,
                        )?;
                    }
                }
                self.collect_pte_effect_tags(ty, fn_tags, visited_named, depth + 1, unify_steps, span)
            }
            _ => Ok(()),
        }
    }

    fn collect_type_def_effect_tags(
        &self,
        name: &str,
        fn_tags: &mut HashSet<u64>,
        visited_named: &mut HashSet<String>,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while checking local effect escape",
                span,
            ));
        }
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        let Some(def) = self.lookup_canonical_type_def(name) else {
            return Ok(());
        };
        self.collect_type_def_ref_effect_tags(
            def,
            fn_tags,
            visited_named,
            depth,
            unify_steps,
            span,
        )
    }

    /// Scans a borrowed [`TypeDef`] body (and any transitively referenced
    /// nominal types) for concrete generative effect tag IDs.
    pub(super) fn collect_type_def_ref_effect_tags(
        &self,
        def: &TypeDef,
        fn_tags: &mut HashSet<u64>,
        visited_named: &mut HashSet<String>,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while checking local effect escape",
                span,
            ));
        }
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        let qname = def.qualified_name();
        if !visited_named.insert(qname.to_string()) {
            return Ok(());
        }
        match def {
            TypeDef::Record(rec) => {
                for (_, fty) in &rec.fields {
                    self.collect_pte_effect_tags(
                        fty,
                        fn_tags,
                        visited_named,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            TypeDef::Adt(adt) => {
                for payload in adt.constructors.values().flatten() {
                    self.collect_pte_effect_tags(
                        payload,
                        fn_tags,
                        visited_named,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            TypeDef::Alias { target, .. } => self.collect_pte_effect_tags(
                target,
                fn_tags,
                visited_named,
                depth + 1,
                unify_steps,
                span,
            ),
            TypeDef::Contract { base, .. } => self.collect_pte_effect_tags(
                base,
                fn_tags,
                visited_named,
                depth + 1,
                unify_steps,
                span,
            ),
        }
    }

    /// Walks a normalized `ImplDef::target_template` (whose `Ty::Var` /
    /// `RowVarId` slots are template parameter indices rather than arena IDs)
    /// to collect every concrete generative `EffectTag` ID reachable directly
    /// or inside referenced `Ty::Named` bodies.
    pub(super) fn collect_template_ty_effect_tags(
        &self,
        ty: &Ty,
        fn_tags: &mut HashSet<u64>,
        visited_named: &mut HashSet<String>,
        depth: usize,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while checking local effect escape",
                span,
            ));
        }
        *unify_steps = unify_steps.saturating_add(1);
        if *unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while checking local effect escape",
                span,
            ));
        }
        match ty {
            Ty::Function { arg, ret, effect } => {
                let mut er = effect;
                loop {
                    *unify_steps = unify_steps.saturating_add(1);
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    match er {
                        EffectRow::Empty | EffectRow::Var(_) => break,
                        EffectRow::Extend { tag, tail } => {
                            fn_tags.insert(tag.id);
                            er = tail;
                        }
                    }
                }
                self.collect_template_ty_effect_tags(
                    arg,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                self.collect_template_ty_effect_tags(
                    ret,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )
            }
            Ty::EffectHandle { tag, arg, ret } => {
                fn_tags.insert(tag.id);
                self.collect_template_ty_effect_tags(
                    arg,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                self.collect_template_ty_effect_tags(
                    ret,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )
            }
            Ty::Named(name, args) => {
                self.collect_type_def_effect_tags(
                    name,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                for a in args {
                    self.collect_template_ty_effect_tags(
                        a,
                        fn_tags,
                        visited_named,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                for x in xs {
                    self.collect_template_ty_effect_tags(
                        x,
                        fn_tags,
                        visited_named,
                        depth + 1,
                        unify_steps,
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::List(x) | Ty::Set(x) | Ty::Neg(x) => self.collect_template_ty_effect_tags(
                x,
                fn_tags,
                visited_named,
                depth + 1,
                unify_steps,
                span,
            ),
            Ty::Map(k, v) => {
                self.collect_template_ty_effect_tags(
                    k,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )?;
                self.collect_template_ty_effect_tags(
                    v,
                    fn_tags,
                    visited_named,
                    depth + 1,
                    unify_steps,
                    span,
                )
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut cur = row;
                loop {
                    *unify_steps = unify_steps.saturating_add(1);
                    if *unify_steps > super::MAX_UNIFY_STEPS {
                        return Err(Syntax::error(
                            "Type inference exceeded unification complexity limit while checking local effect escape",
                            span,
                        ));
                    }
                    match cur {
                        FieldRow::Empty | FieldRow::Var(_) => return Ok(()),
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            self.collect_template_ty_effect_tags(
                                fty,
                                fn_tags,
                                visited_named,
                                depth + 1,
                                unify_steps,
                                span,
                            )?;
                            cur = tail;
                        }
                    }
                }
            }
            _ => Ok(()),
        }
    }

    /// Runs a branch-local scan on a sum/optional/collection payload so handles
    /// and thunks co-located inside the same branch cancel each other locally
    /// without ever promoting handles to outer siblings or leaking branch-local
    /// `visited` entries back into the parent product walk.
    #[allow(clippy::too_many_arguments)]
    fn run_colocated_branch_scan(
        &self,
        branch_ty: &Ty,
        co_located_handles: &mut HashSet<u64>,
        parent_fn_tags: &mut HashSet<u64>,
        depth: usize,
        delivery_memo: &mut EscapeDeliveryCache,
        adt_vis: &super::AdtEscapeVisibility<'_>,
        unify_steps: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut local_handles: HashSet<u64> = HashSet::new();
        let mut local_fn_tags: HashSet<u64> = HashSet::new();
        let mut local_visited: HashSet<(TyVarId, bool)> = HashSet::new();
        let mut local_visited_row: HashSet<(RowVarId, bool)> = HashSet::new();
        let mut local_visited_named: HashSet<String> = HashSet::new();
        let mut local_ctx = EscapeScanCtx {
            fn_tags: &mut local_fn_tags,
            visited: &mut local_visited,
            visited_row: &mut local_visited_row,
            visited_named: &mut local_visited_named,
            delivery_memo,
            adt_vis,
            unify_steps,
            span,
        };
        self.collect_effect_handles_and_fn_tags_inner(
            branch_ty,
            Some(&mut local_handles),
            Some(co_located_handles),
            depth,
            &mut local_ctx,
        )?;
        co_located_handles.extend(local_handles.iter().copied());
        for tag_id in local_fn_tags {
            if !local_handles.contains(&tag_id) {
                parent_fn_tags.insert(tag_id);
            }
        }
        Ok(())
    }

    fn scan_colocated_or_non_handle(
        &self,
        ty: &Ty,
        positive: bool,
        co_located_handles: Option<&mut HashSet<u64>>,
        depth: usize,
        ctx: &mut EscapeScanCtx<'_, '_>,
    ) -> Result<(), Syntax> {
        if positive {
            if let Some(co) = co_located_handles {
                return self.run_colocated_branch_scan(
                    ty,
                    co,
                    ctx.fn_tags,
                    depth,
                    ctx.delivery_memo,
                    ctx.adt_vis,
                    ctx.unify_steps,
                    ctx.span,
                );
            }
        }
        self.collect_effect_handles_and_fn_tags_inner(ty, None, None, depth, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_field_row_escape(
        &self,
        row: &FieldRow,
        is_record: bool,
        mut handles: Option<&mut HashSet<u64>>,
        mut co_located_handles: Option<&mut HashSet<u64>>,
        charge_first: bool,
        depth: usize,
        ctx: &mut EscapeScanCtx<'_, '_>,
    ) -> Result<(), Syntax> {
        let positive = handles.is_some();
        let mut cur_row = row;
        let mut first = true;
        loop {
            if charge_first || !first {
                Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
            }
            first = false;
            match cur_row {
                FieldRow::Empty => break,
                FieldRow::Extend { ty: v, tail, .. } => {
                    if is_record {
                        self.collect_effect_handles_and_fn_tags_inner(
                            v,
                            handles.as_deref_mut(),
                            co_located_handles.as_deref_mut(),
                            depth + 1,
                            ctx,
                        )?;
                    } else {
                        self.scan_colocated_or_non_handle(
                            v,
                            positive,
                            co_located_handles.as_deref_mut(),
                            depth + 1,
                            ctx,
                        )?;
                    }
                    cur_row = tail;
                }
                FieldRow::Var(rv) => {
                    if !ctx.visited_row.insert((*rv, positive)) {
                        break;
                    }
                    match self.arena.row_vars.get(rv.0) {
                        Some(super::RowVarState::LinkField(next)) => {
                            cur_row = next;
                        }
                        Some(super::RowVarState::UnboundField {
                            homogeneous: Some(hom),
                            ..
                        }) => {
                            self.collect_effect_handles_and_fn_tags_inner(
                                hom,
                                None,
                                None,
                                depth + 1,
                                ctx,
                            )?;
                            break;
                        }
                        _ => break,
                    }
                }
            }
        }
        Ok(())
    }

    /// Walks `ty` to collect escaping function effect tag IDs (under all
    /// polarities, including concrete effect rows inside `Ty::Named`
    /// declaration bodies) and strictly unconditional-product `Ty::EffectHandle`
    /// tag IDs.
    ///
    /// Soundness rules:
    /// - Only unconditional product positions (`Ty::Tuple`, concrete `Ty::Record`
    ///   fields, and non-opaque single-constructor `UnconditionalProduct` params
    ///   of `Ty::Named`) deliver handles into `handles`.
    /// - Functions (`arg` and `ret`), negations, intersections, open
    ///   `RecordConstraint`s, open `homogeneous` row tails, `Map` keys, and
    ///   opaque/sealed types permanently drop both `handles` and
    ///   `co_located_handles` to `None`.
    /// - Sum/optional/collection containers (`Ty::List`, `Ty::Set`, `Ty::Map`
    ///   values, `Ty::Union`, `Ty::Variant`, and `CoLocatedBranch` params of
    ///   non-opaque `Ty::Named` such as `Option` and `Result`) run a branch-local
    ///   scan cancelling co-located thunks without promoting handles to siblings,
    ///   ONLY when both `handles` and `co_located_handles` are `Some`.
    fn collect_effect_handles_and_fn_tags_inner(
        &self,
        ty: &Ty,
        mut handles: Option<&mut HashSet<u64>>,
        mut co_located_handles: Option<&mut HashSet<u64>>,
        depth: usize,
        ctx: &mut EscapeScanCtx<'_, '_>,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while checking local effect escape",
                ctx.span,
            ));
        }
        Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
        let positive = handles.is_some();
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                let mut first = true;
                loop {
                    if !ctx.visited.insert((cur_id, positive)) {
                        return Ok(());
                    }
                    if !first {
                        Self::charge_escape_steps(ctx.unify_steps, 1, ctx.span)?;
                    }
                    first = false;
                    match self.arena.ty_vars.get(cur_id.0) {
                        Some(super::TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = *next_id;
                        }
                        Some(super::TyVarState::Link(target)) => {
                            return self.collect_effect_handles_and_fn_tags_inner(
                                target,
                                handles,
                                co_located_handles,
                                depth + 1,
                                ctx,
                            );
                        }
                        Some(super::TyVarState::Unbound {
                            record: Some(rc), ..
                        }) => {
                            for fty in rc.fields.values() {
                                self.collect_effect_handles_and_fn_tags_inner(
                                    fty,
                                    None,
                                    None,
                                    depth + 1,
                                    ctx,
                                )?;
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                self.collect_effect_handles_and_fn_tags_inner(
                                    hom,
                                    None,
                                    None,
                                    depth + 1,
                                    ctx,
                                )?;
                            }
                            return Ok(());
                        }
                        _ => return Ok(()),
                    }
                }
            }
            Ty::EffectHandle { tag, arg, ret } => {
                if let Some(h) = handles.as_deref_mut() {
                    h.insert(tag.id);
                    if let Some(co) = co_located_handles.as_deref_mut() {
                        co.insert(tag.id);
                    }
                }
                self.collect_effect_handles_and_fn_tags_inner(arg, None, None, depth + 1, ctx)?;
                self.collect_effect_handles_and_fn_tags_inner(ret, None, None, depth + 1, ctx)
            }
            Ty::Function { arg, ret, effect } => {
                self.collect_effect_row_tag_ids(
                    effect,
                    ctx.fn_tags,
                    ctx.visited_row,
                    ctx.unify_steps,
                    ctx.span,
                )?;
                self.collect_effect_handles_and_fn_tags_inner(arg, None, None, depth + 1, ctx)?;
                self.collect_effect_handles_and_fn_tags_inner(ret, None, None, depth + 1, ctx)
            }
            Ty::Named(name, xs) => {
                self.collect_type_def_effect_tags(
                    name,
                    ctx.fn_tags,
                    ctx.visited_named,
                    depth + 1,
                    ctx.unify_steps,
                    ctx.span,
                )?;
                if !xs.is_empty() {
                    if positive {
                        let mut visiting = HashSet::new();
                        let (modes, _) = self.type_def_handle_delivery_modes(
                            name,
                            ctx.delivery_memo,
                            &mut visiting,
                            ctx.adt_vis,
                            depth + 1,
                            ctx.unify_steps,
                            ctx.span,
                        )?;
                        let has_modes = modes.len() == xs.len();
                        for (idx, x) in xs.iter().enumerate() {
                            let mode = if has_modes {
                                modes[idx]
                            } else {
                                ParamDelivery::None
                            };
                            match mode {
                                ParamDelivery::UnconditionalProduct => {
                                    self.collect_effect_handles_and_fn_tags_inner(
                                        x,
                                        handles.as_deref_mut(),
                                        co_located_handles.as_deref_mut(),
                                        depth + 1,
                                        ctx,
                                    )?;
                                }
                                ParamDelivery::CoLocatedBranch => {
                                    self.scan_colocated_or_non_handle(
                                        x,
                                        true,
                                        co_located_handles.as_deref_mut(),
                                        depth + 1,
                                        ctx,
                                    )?;
                                }
                                ParamDelivery::None => {
                                    self.collect_effect_handles_and_fn_tags_inner(
                                        x,
                                        None,
                                        None,
                                        depth + 1,
                                        ctx,
                                    )?;
                                }
                            }
                        }
                    } else {
                        for x in xs {
                            self.collect_effect_handles_and_fn_tags_inner(
                                x,
                                None,
                                None,
                                depth + 1,
                                ctx,
                            )?;
                        }
                    }
                }
                Ok(())
            }
            Ty::Tuple(xs) => {
                for x in xs {
                    self.collect_effect_handles_and_fn_tags_inner(
                        x,
                        handles.as_deref_mut(),
                        co_located_handles.as_deref_mut(),
                        depth + 1,
                        ctx,
                    )?;
                }
                Ok(())
            }
            Ty::Union(xs) => {
                for x in xs {
                    self.scan_colocated_or_non_handle(
                        x,
                        positive,
                        co_located_handles.as_deref_mut(),
                        depth + 1,
                        ctx,
                    )?;
                }
                Ok(())
            }
            Ty::Intersection(xs) => {
                for x in xs {
                    self.collect_effect_handles_and_fn_tags_inner(x, None, None, depth + 1, ctx)?;
                }
                Ok(())
            }
            Ty::List(x) | Ty::Set(x) => self.scan_colocated_or_non_handle(
                x,
                positive,
                co_located_handles.as_deref_mut(),
                depth + 1,
                ctx,
            ),
            Ty::Neg(x) => {
                self.collect_effect_handles_and_fn_tags_inner(x, None, None, depth + 1, ctx)
            }
            Ty::Map(k, v) => {
                self.collect_effect_handles_and_fn_tags_inner(k, None, None, depth + 1, ctx)?;
                self.scan_colocated_or_non_handle(
                    v,
                    positive,
                    co_located_handles.as_deref_mut(),
                    depth + 1,
                    ctx,
                )
            }
            Ty::Record(row) => {
                self.scan_field_row_escape(row, true, handles, co_located_handles, false, depth, ctx)
            }
            Ty::Variant(row) => {
                self.scan_field_row_escape(row, false, handles, co_located_handles, false, depth, ctx)
            }
            _ => Ok(()),
        }
    }

    /// Rigidly skolemizes every freshly allocated (`>= pre_ty_vars` /
    /// `>= pre_row_vars`) unbound type variable (including `HasFields`
    /// `RecordConstraint` vars), open field row variable (`UnboundField`), and
    /// open effect row variable (`UnboundEffect`) reachable inside `ty` at the
    /// active `self.arena.level`, registering every new skolem in
    /// `skolem_levels`, `skolem_row_levels`, `skolem_effect_levels`, and
    /// `skolem_eff_tags`.
    pub(super) fn skolemize_fresh_vars_in_ty(
        &mut self,
        ty: &Ty,
        pre_ty_vars: usize,
        pre_row_vars: usize,
        prefix: &str,
        skolem_eff_tags: &mut Vec<EffectTag>,
        span: &Span,
    ) -> Result<(), Syntax> {
        let mut visited_ty: HashSet<TyVarId> = HashSet::new();
        let mut visited_row: HashSet<RowVarId> = HashSet::new();
        let mut next_ty_idx = 0usize;
        let mut next_row_idx = 0usize;
        let mut next_eff_idx = 0usize;
        self.skolemize_fresh_vars_in_ty_inner(
            ty,
            pre_ty_vars,
            pre_row_vars,
            prefix,
            &mut next_ty_idx,
            &mut next_row_idx,
            &mut next_eff_idx,
            skolem_eff_tags,
            &mut visited_ty,
            &mut visited_row,
            0,
            span,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn skolemize_fresh_vars_in_ty_inner(
        &mut self,
        ty: &Ty,
        pre_ty_vars: usize,
        pre_row_vars: usize,
        prefix: &str,
        next_ty_idx: &mut usize,
        next_row_idx: &mut usize,
        next_eff_idx: &mut usize,
        skolem_eff_tags: &mut Vec<EffectTag>,
        visited_ty: &mut HashSet<TyVarId>,
        visited_row: &mut HashSet<RowVarId>,
        depth: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > super::MAX_TY_WALK_DEPTH {
            return Err(Syntax::error(
                "Type inference exceeded maximum type nesting depth while skolemizing signature",
                span,
            ));
        }
        self.limits.unify_steps = self.limits.unify_steps.saturating_add(1);
        if self.limits.unify_steps > super::MAX_UNIFY_STEPS {
            return Err(Syntax::error(
                "Type inference exceeded unification complexity limit while skolemizing signature",
                span,
            ));
        }
        match ty {
            Ty::Var(start_id) => {
                let mut cur_id = *start_id;
                loop {
                    if !visited_ty.insert(cur_id) {
                        return Ok(());
                    }
                    let state = self.arena.ty_vars.get(cur_id.0).cloned();
                    match state {
                        Some(TyVarState::Link(Ty::Var(next_id))) => {
                            cur_id = next_id;
                        }
                        Some(TyVarState::Link(target)) => {
                            return self.skolemize_fresh_vars_in_ty_inner(
                                &target,
                                pre_ty_vars,
                                pre_row_vars,
                                prefix,
                                next_ty_idx,
                                next_row_idx,
                                next_eff_idx,
                                skolem_eff_tags,
                                visited_ty,
                                visited_row,
                                depth + 1,
                                span,
                            );
                        }
                        Some(TyVarState::Unbound {
                            record: Some(rc), ..
                        }) => {
                            for fty in rc.fields.values() {
                                self.skolemize_fresh_vars_in_ty_inner(
                                    fty,
                                    pre_ty_vars,
                                    pre_row_vars,
                                    prefix,
                                    next_ty_idx,
                                    next_row_idx,
                                    next_eff_idx,
                                    skolem_eff_tags,
                                    visited_ty,
                                    visited_row,
                                    depth + 1,
                                    span,
                                )?;
                            }
                            if let Some(ref hom) = rc.homogeneous {
                                self.skolemize_fresh_vars_in_ty_inner(
                                    hom,
                                    pre_ty_vars,
                                    pre_row_vars,
                                    prefix,
                                    next_ty_idx,
                                    next_row_idx,
                                    next_eff_idx,
                                    skolem_eff_tags,
                                    visited_ty,
                                    visited_row,
                                    depth + 1,
                                    span,
                                )?;
                            }
                            if cur_id.0 >= pre_ty_vars {
                                let row_name = format!("{}r{}", prefix, *next_row_idx);
                                *next_row_idx += 1;
                                let sk_tail = self.fresh_skolem_field_row(&row_name);
                                let sk_rv = match sk_tail {
                                    FieldRow::Var(rv) => rv,
                                    _ => unreachable!(),
                                };
                                let sk_rec =
                                    Ty::Record(FieldRow::from_fields(rc.fields, Some(sk_rv)));
                                self.set_ty_var_checked(cur_id, TyVarState::Link(sk_rec), span)?;
                            }
                            return Ok(());
                        }
                        Some(TyVarState::Unbound { record: None, .. }) => {
                            if cur_id.0 >= pre_ty_vars {
                                let name = format!("{}{}", prefix, *next_ty_idx);
                                *next_ty_idx += 1;
                                let sk = self.fresh_skolem(&name);
                                self.set_ty_var_checked(cur_id, TyVarState::Link(sk), span)?;
                            }
                            return Ok(());
                        }
                        None => return Ok(()),
                    }
                }
            }
            Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) | Ty::Named(_, xs) => {
                for x in xs {
                    self.skolemize_fresh_vars_in_ty_inner(
                        x,
                        pre_ty_vars,
                        pre_row_vars,
                        prefix,
                        next_ty_idx,
                        next_row_idx,
                        next_eff_idx,
                        skolem_eff_tags,
                        visited_ty,
                        visited_row,
                        depth + 1,
                        span,
                    )?;
                }
                Ok(())
            }
            Ty::Neg(inner) | Ty::List(inner) | Ty::Set(inner) => self
                .skolemize_fresh_vars_in_ty_inner(
                    inner,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                ),
            Ty::Map(k, v) => {
                self.skolemize_fresh_vars_in_ty_inner(
                    k,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )?;
                self.skolemize_fresh_vars_in_ty_inner(
                    v,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )
            }
            Ty::EffectHandle { arg, ret, .. } => {
                self.skolemize_fresh_vars_in_ty_inner(
                    arg,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )?;
                self.skolemize_fresh_vars_in_ty_inner(
                    ret,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )
            }
            Ty::Function { arg, ret, effect } => {
                self.skolemize_fresh_vars_in_ty_inner(
                    arg,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )?;
                self.skolemize_fresh_vars_in_ty_inner(
                    ret,
                    pre_ty_vars,
                    pre_row_vars,
                    prefix,
                    next_ty_idx,
                    next_row_idx,
                    next_eff_idx,
                    skolem_eff_tags,
                    visited_ty,
                    visited_row,
                    depth + 1,
                    span,
                )?;
                let mut owned_eff: Option<EffectRow>;
                let mut cur_eff: &EffectRow = effect;
                loop {
                    match cur_eff {
                        EffectRow::Empty => break,
                        EffectRow::Extend { tail, .. } => cur_eff = tail,
                        EffectRow::Var(rv) => {
                            let rv = *rv;
                            if !visited_row.insert(rv) {
                                break;
                            }
                            let state = self.arena.row_vars.get(rv.0).cloned();
                            match state {
                                Some(super::RowVarState::LinkEffect(next)) => {
                                    owned_eff = Some(next);
                                    cur_eff = owned_eff.as_ref().unwrap();
                                }
                                Some(super::RowVarState::UnboundEffect { .. }) => {
                                    if rv.0 >= pre_row_vars {
                                        let sk_tag = self.fresh_effect_tag(format!(
                                            "{}e{}",
                                            prefix, *next_eff_idx
                                        ));
                                        *next_eff_idx += 1;
                                        self.effects
                                            .skolem_effect_levels
                                            .insert(sk_tag.id, self.arena.level);
                                        skolem_eff_tags.push(sk_tag.clone());
                                        let sk_row = EffectRow::from_tags(
                                            core::iter::once(sk_tag).collect(),
                                            None,
                                        );
                                        self.set_row_var_checked(
                                            rv,
                                            super::RowVarState::LinkEffect(sk_row),
                                            span,
                                        )?;
                                    }
                                    break;
                                }
                                _ => break,
                            }
                        }
                    }
                }
                Ok(())
            }
            Ty::Record(row) | Ty::Variant(row) => {
                let mut owned_row: Option<FieldRow>;
                let mut cur_row: &FieldRow = row;
                loop {
                    match cur_row {
                        FieldRow::Empty => break,
                        FieldRow::Extend { ty: fty, tail, .. } => {
                            self.skolemize_fresh_vars_in_ty_inner(
                                fty,
                                pre_ty_vars,
                                pre_row_vars,
                                prefix,
                                next_ty_idx,
                                next_row_idx,
                                next_eff_idx,
                                skolem_eff_tags,
                                visited_ty,
                                visited_row,
                                depth + 1,
                                span,
                            )?;
                            cur_row = tail;
                        }
                        FieldRow::Var(rv) => {
                            let rv = *rv;
                            if !visited_row.insert(rv) {
                                break;
                            }
                            let state = self.arena.row_vars.get(rv.0).cloned();
                            match state {
                                Some(super::RowVarState::LinkField(next)) => {
                                    owned_row = Some(next);
                                    cur_row = owned_row.as_ref().unwrap();
                                }
                                Some(super::RowVarState::UnboundField { homogeneous, .. }) => {
                                    if let Some(ref hom) = homogeneous {
                                        self.skolemize_fresh_vars_in_ty_inner(
                                            hom,
                                            pre_ty_vars,
                                            pre_row_vars,
                                            prefix,
                                            next_ty_idx,
                                            next_row_idx,
                                            next_eff_idx,
                                            skolem_eff_tags,
                                            visited_ty,
                                            visited_row,
                                            depth + 1,
                                            span,
                                        )?;
                                    }
                                    if rv.0 >= pre_row_vars {
                                        let name = format!("{}r{}", prefix, *next_row_idx);
                                        *next_row_idx += 1;
                                        let level = self.arena.level;
                                        self.set_row_var_checked(
                                            rv,
                                            super::RowVarState::SkolemField { name, level },
                                            span,
                                        )?;
                                        self.effects.skolem_row_levels.insert(rv, level);
                                    }
                                    break;
                                }
                                _ => break,
                            }
                        }
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Drains deferred tuple indices, smartmatches, and wanted trait
    /// constraints emitted while checking a boundary contract predicate,
    /// marking active session dependency capture frames overflowed if any
    /// unresolved constraint must defer upward to an enclosing frame.
    fn drain_contract_wanted_frame(
        &mut self,
        contract_name: &str,
        outer_level: usize,
        ty_vars_before: usize,
    ) -> Result<(), Syntax> {
        let (mut wanted, smartmatches, tuple_indices) = self.pop_wanted_frame();
        self.default_fractional_vars_above(outer_level);
        let (pending_ti, pending_sm) = self.drain_deferred_ti_and_sm_fixed_point(
            tuple_indices,
            smartmatches,
            &mut wanted,
            false,
        )?;
        for sm in pending_sm {
            let has_outer_var = self.ty_has_var_below_idx(&sm.rhs_ty, ty_vars_before)
                || self.ty_has_var_below_idx(&sm.lhs_ty, ty_vars_before);
            if has_outer_var && !self.traits.smartmatch_stack.is_empty() {
                self.mark_session_dep_capture_overflow();
                self.push_deferred_smartmatch(sm);
            } else {
                self.clear_smartmatch_site(sm.span.key());
                self.check_eq_binop_into_wanted(
                    &sm.lhs_ty,
                    &sm.rhs_ty,
                    &sm.span,
                    false,
                    Some(sm.id),
                    Some(&mut wanted),
                )?;
            }
        }
        let (pending_ti, _) = self.drain_deferred_ti_and_sm_fixed_point(
            pending_ti,
            Vec::new(),
            &mut wanted,
            false,
        )?;
        let mut unresolved_local_ti = Vec::new();
        for ti in pending_ti {
            let has_outer_var = self.ty_has_var_below_idx(&ti.target_ty, ty_vars_before)
                || self.ty_has_var_below_idx(&ti.elem_ty, ty_vars_before);
            if has_outer_var && !self.traits.tuple_index_stack.is_empty() {
                self.mark_session_dep_capture_overflow();
                self.push_deferred_tuple_index_entry(ti);
            } else {
                unresolved_local_ti.push(ti);
            }
        }
        self.finalize_unresolved_tuple_indices(&unresolved_local_ti)?;
        for wc in wanted {
            let target = self.resolve_ty_metered(&wc.ty, &wc.span)?;
            if let Some((dict, uses_sink)) = self.solve_constraint(
                &wc.trait_name,
                &target,
                wc.effect.as_ref(),
                wc.method_name.as_deref(),
                wc.eq_sig_filter,
                &wc.span,
                0,
            )? {
                if uses_sink.triggers_local_note() {
                    self.note_wanted_escape_sink(&wc, &target)?;
                }
                self.traits.trait_plan.resolved_constraints.insert(wc.id, dict);
            } else if self.ty_has_unbound_var(&target) {
                if self.wanted_may_hit_escape_sink_impl(&wc) {
                    self.note_wanted_escape_sink(&wc, &target)?;
                }
                if let Some(parent) = self.traits.wanted_stack.last_mut() {
                    parent.push(wc);
                    self.mark_session_dep_capture_overflow();
                } else if self.has_potential_impl_for(
                    &wc.trait_name,
                    &target,
                    0,
                    wc.eq_sig_filter,
                ) {
                    return Err(Syntax::error(
                        &format!(
                            "Ambiguous type `{}` for trait `{}` inside contract `{}`",
                            target, wc.trait_name, contract_name
                        ),
                        &wc.span,
                    ));
                } else {
                    return Err(Syntax::error(
                        &format!(
                            "No `impl` of trait `{}` for `{}`",
                            wc.trait_name, target
                        ),
                        &wc.span,
                    ));
                }
            } else {
                return Err(Syntax::error(
                    &format!(
                        "No `impl` of trait `{}` for `{}`",
                        wc.trait_name, target
                    ),
                    &wc.span,
                ));
            }
        }
        Ok(())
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
            let outer_level = self.arena.level;
            self.arena.level += 1;
            let wanted_depth_before = self.traits.wanted_stack.len();
            let ty_vars_before = self.arena.ty_vars.len();
            let check_res = self.with_decl_scope_and_effects_unit(
                &Ty::Unit,
                eff,
                &c.predicate.span,
                |u| {
                    u.push_wanted_frame();
                    let mut skolem_args = Vec::with_capacity(td.params.len());
                    for idx in 0..td.params.len() {
                        skolem_args.push(u.fresh_skolem(&format!("c{}", idx)));
                    }
                    let qname = u
                        .scopes
                        .type_defs
                        .get(&td.name)
                        .map(|def| def.qualified_name().to_string())
                        .unwrap_or_else(|| td.name.clone());
                    let rec_ty = Ty::Named(qname, skolem_args);
                    let pred_ty = u.infer(&c.predicate, eff)?;
                    let allowed_eff = EffectRow::Extend {
                        tag: EffectTag::condition(),
                        tail: Box::new(EffectRow::Empty),
                    };
                    let expected_pred = Ty::Function {
                        arg: Box::new(rec_ty),
                        ret: Box::new(Ty::Bool),
                        effect: allowed_eff,
                    };
                    u.check_subtype(&pred_ty, &expected_pred, &c.predicate.span)?;
                    u.drain_contract_wanted_frame(&td.name, outer_level, ty_vars_before)
                },
            );
            while self.traits.wanted_stack.len() > wanted_depth_before {
                self.pop_wanted_frame();
            }
            self.arena.level -= 1;
            check_res?;
            self.traits.trait_plan.contract_defs.insert(c.check_sym, ContractKind::Fn);
            self.note_non_module_binding(c.check_sym);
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

        let outer_level = self.arena.level;
        self.arena.level += 1;
        let pre_mut_len = self.scopes.live_mut_syms.len();
        let decl_mark = self.push_decl_scope();
        self.push_effect_scope();
        let wanted_depth_before = self.traits.wanted_stack.len();
        let ty_vars_before = self.arena.ty_vars.len();
        self.push_wanted_frame();
        let check_kind_res: Result<ContractKind, Syntax> = (|| {
            let mut scope = HashMap::new();
            for (idx, &p) in td.params.iter().enumerate() {
                scope.insert(p, self.fresh_skolem(&format!("c{}", idx)));
            }
            let pre_ty_vars = self.arena.ty_vars.len();
            let pre_row_vars = self.arena.row_vars.len();
            let prev_open_as_row = self.limits.resolve_open_record_as_row;
            self.limits.resolve_open_record_as_row = true;
            self.push_ann_scope(scope);
            let base_ty_res = self.resolve_type_expr(base);
            self.pop_ann_scope();
            self.limits.resolve_open_record_as_row = prev_open_as_row;
            let base_ty_raw = base_ty_res?;
            let mut contract_skolem_effs: Vec<EffectTag> = Vec::new();
            self.skolemize_fresh_vars_in_ty(
                &base_ty_raw,
                pre_ty_vars,
                pre_row_vars,
                "c",
                &mut contract_skolem_effs,
                &base.span,
            )?;
            let base_ty = self.resolve_ty(&base_ty_raw);

            let pred_ty = self.infer(predicate, eff)?;
            let kind = if matches!(self.prune_ty_ref(&pred_ty), Ty::Regex) {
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
            self.drain_contract_wanted_frame(&td.name, outer_level, ty_vars_before)?;
            self.check_no_escaping_impl_effect_skolems(
                &contract_skolem_effs,
                eff,
                pre_mut_len,
                &predicate.span,
            )?;
            Ok(kind)
        })();
        while self.traits.wanted_stack.len() > wanted_depth_before {
            self.pop_wanted_frame();
        }
        let contract_frame = self.pop_effect_scope();
        let kind = match check_kind_res {
            Ok(kind) => {
                let pop_res = self.pop_decl_scope(
                    decl_mark,
                    true,
                    Some((contract_frame, &Ty::Unit, &[], &[], eff, &predicate.span)),
                );
                self.arena.level -= 1;
                pop_res?;
                kind
            }
            Err(err) => {
                let _ = self.pop_decl_scope(decl_mark, false, None);
                self.arena.level -= 1;
                return Err(err);
            }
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
            self.scopes
                .contract_sym_to_qname
                .insert(*check_sym, (qname, kind));
            self.bump_variance_epoch();
        }
        // Bind `check_sym` so module export records include `__contract_*` cleanly.
        self.note_non_module_binding(*check_sym);
        self.scopes.env.insert(*check_sym, Scheme::mono(Ty::Unit));
        Ok(())
    }

    /// Returns the validated Variant A constant default field values for an
    /// in-scope unsealed nominal `record`, or `None` for non-records and sealed
    /// opaque records.
    pub(super) fn record_defaults_for(
        &self,
        rec_name: &str,
    ) -> Option<&Arc<BTreeMap<String, Arc<PortableConst>>>> {
        match self.scopes.type_defs.get(rec_name) {
            Some(TypeDef::Record(def)) if !(def.is_opaque && def.sealed) => Some(&def.defaults),
            _ => None,
        }
    }

    fn charge_record_default_pte_budget(
        &mut self,
        budget: &mut usize,
        cost: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let charge = cost.max(1);
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            charge,
            "Type alias expansion in record field default exceeded unification complexity limit",
            span,
        )?;
        if charge > *budget {
            return Err(Syntax::error(
                "Type alias expansion in record field default exceeded complexity limit",
                span,
            ));
        }
        *budget -= charge;
        Ok(())
    }

    fn charge_record_default_precheck_budget(
        &mut self,
        budget: &mut usize,
        cost: usize,
        rec_name: &str,
        field_name: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        if cost == 0 {
            return Ok(());
        }
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            cost,
            "Record field default precheck exceeded unification complexity limit",
            span,
        )?;
        if cost > *budget {
            return Err(Syntax::error(
                &format!(
                    "Default value of field `{}` in record `{}` exceeded maximum constant size ({})",
                    field_name, rec_name, MAX_RECORD_DEFAULT_NODES
                ),
                span,
            ));
        }
        *budget -= cost;
        Ok(())
    }

    fn charge_record_default_const_budget(
        &mut self,
        node_budget: &mut usize,
        per_record_budget: &mut usize,
        cost: usize,
        rec_name: &str,
        field_name: &str,
        span: &Span,
    ) -> Result<(), Syntax> {
        if cost == 0 {
            return Ok(());
        }
        super::cost::charge_unify_steps(
            &mut self.limits.unify_steps,
            cost,
            "Record field default lowering exceeded unification complexity limit",
            span,
        )?;
        if cost > *node_budget {
            return Err(Syntax::error(
                &format!(
                    "Default value of field `{}` in record `{}` exceeded maximum constant size ({})",
                    field_name, rec_name, MAX_RECORD_DEFAULT_NODES
                ),
                span,
            ));
        }
        if cost > *per_record_budget {
            return Err(Syntax::error(
                &format!(
                    "Default values in record `{}` exceeded maximum cumulative record default budget ({})",
                    rec_name, super::MAX_RECORD_DEFAULT_PER_RECORD_COST
                ),
                span,
            ));
        }
        if cost > self.limits.record_default_const_budget {
            self.limits.record_default_const_budget = 0;
            return Err(Syntax::error(
                &format!(
                    "Record field defaults in compilation unit exceeded maximum cumulative constant budget ({})",
                    super::MAX_RECORD_DEFAULT_TOTAL_COST
                ),
                span,
            ));
        }
        *node_budget -= cost;
        *per_record_budget -= cost;
        self.limits.record_default_const_budget -= cost;
        Ok(())
    }

    fn subst_portable_type_expr(
        &mut self,
        pte: &PortableTypeExpr,
        args: &[PortableTypeExpr],
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<PortableTypeExpr, Syntax> {
        if depth >= 32 {
            return Err(Syntax::error(
                "Type nesting exceeded maximum depth in record field default",
                span,
            ));
        }
        if args.is_empty() {
            let cost = super::cost::portable_type_expr_cost_capped(pte, (*budget).saturating_add(1));
            self.charge_record_default_pte_budget(budget, cost, span)?;
            return Ok(pte.clone());
        }
        self.charge_record_default_pte_budget(budget, 1, span)?;
        match pte {
            PortableTypeExpr::Var(idx) => {
                if let Some(arg) = args.get(*idx as usize) {
                    let arg_cost = super::cost::portable_type_expr_cost_capped(
                        arg,
                        (*budget).saturating_add(1),
                    );
                    self.charge_record_default_pte_budget(budget, arg_cost, span)?;
                    Ok(arg.clone())
                } else {
                    Ok(PortableTypeExpr::Var(*idx))
                }
            }
            PortableTypeExpr::Tuple(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.subst_portable_type_expr(x, args, depth + 1, budget, span)?);
                }
                Ok(PortableTypeExpr::Tuple(out))
            }
            PortableTypeExpr::List(inner) => Ok(PortableTypeExpr::List(Box::new(
                self.subst_portable_type_expr(inner, args, depth + 1, budget, span)?,
            ))),
            PortableTypeExpr::Record { fields, open } => {
                let mut out = Vec::with_capacity(fields.len());
                for (k, v) in fields {
                    self.charge_record_default_pte_budget(
                        budget,
                        super::cost::str_cost(k),
                        span,
                    )?;
                    out.push((
                        k.clone(),
                        self.subst_portable_type_expr(v, args, depth + 1, budget, span)?,
                    ));
                }
                Ok(PortableTypeExpr::Record {
                    fields: out,
                    open: *open,
                })
            }
            PortableTypeExpr::Function { arg, ret, effects } => {
                if let Some(ref eff) = effects {
                    let eff_cost = super::cost::portable_effect_row_cost_capped(
                        eff,
                        (*budget).saturating_add(1),
                    );
                    if eff_cost > 0 {
                        self.charge_record_default_pte_budget(budget, eff_cost, span)?;
                    }
                }
                Ok(PortableTypeExpr::Function {
                    arg: Box::new(self.subst_portable_type_expr(
                        arg,
                        args,
                        depth + 1,
                        budget,
                        span,
                    )?),
                    ret: Box::new(self.subst_portable_type_expr(
                        ret,
                        args,
                        depth + 1,
                        budget,
                        span,
                    )?),
                    effects: effects.clone(),
                })
            }
            PortableTypeExpr::Named(name, nargs) => {
                let name_extra = name.len() / 64;
                if name_extra > 0 {
                    self.charge_record_default_pte_budget(budget, name_extra, span)?;
                }
                let mut out = Vec::with_capacity(nargs.len());
                for a in nargs {
                    out.push(self.subst_portable_type_expr(a, args, depth + 1, budget, span)?);
                }
                Ok(PortableTypeExpr::Named(name.clone(), out))
            }
            PortableTypeExpr::Neg(inner) => Ok(PortableTypeExpr::Neg(Box::new(
                self.subst_portable_type_expr(inner, args, depth + 1, budget, span)?,
            ))),
            PortableTypeExpr::Union(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.subst_portable_type_expr(x, args, depth + 1, budget, span)?);
                }
                Ok(PortableTypeExpr::Union(out))
            }
            PortableTypeExpr::Intersection(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.subst_portable_type_expr(x, args, depth + 1, budget, span)?);
                }
                Ok(PortableTypeExpr::Intersection(out))
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                for c in constraints {
                    let mut c_cost = 1usize
                        .saturating_add(super::cost::str_cost(&c.trait_name))
                        .saturating_add(c.type_vars.len());
                    if let Some(ref eff) = c.effect {
                        c_cost = c_cost.saturating_add(
                            super::cost::portable_effect_row_cost_capped(
                                eff,
                                (*budget).saturating_add(1),
                            ),
                        );
                    }
                    self.charge_record_default_pte_budget(budget, c_cost, span)?;
                }
                let mut out_hf = Vec::with_capacity(has_fields.len());
                for hf in has_fields {
                    self.charge_record_default_pte_budget(budget, 1, span)?;
                    let mut out_fields = Vec::with_capacity(hf.fields.len());
                    for (k, fte) in &hf.fields {
                        self.charge_record_default_pte_budget(
                            budget,
                            super::cost::str_cost(k),
                            span,
                        )?;
                        let sub =
                            self.subst_portable_type_expr(fte, args, depth + 1, budget, span)?;
                        out_fields.push((k.clone(), sub));
                    }
                    out_hf.push(crate::compiler::interface::PortableHasFieldsConstraint {
                        var: hf.var,
                        fields: out_fields,
                    });
                }
                Ok(PortableTypeExpr::Constrained {
                    constraints: constraints.clone(),
                    has_fields: out_hf,
                    ty: Box::new(self.subst_portable_type_expr(ty, args, depth + 1, budget, span)?),
                })
            }
            PortableTypeExpr::LitString(s) => {
                let extra = s.len() / 64;
                if extra > 0 {
                    self.charge_record_default_pte_budget(budget, extra, span)?;
                }
                Ok(PortableTypeExpr::LitString(s.clone()))
            }
            PortableTypeExpr::LitKeyword(s) => {
                let extra = s.len() / 64;
                if extra > 0 {
                    self.charge_record_default_pte_budget(budget, extra, span)?;
                }
                Ok(PortableTypeExpr::LitKeyword(s.clone()))
            }
            other => Ok(other.clone()),
        }
    }

    fn peel_alias_portable_type_expr(
        &mut self,
        pte: &PortableTypeExpr,
        preserve_constrained: bool,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<PortableTypeExpr, Syntax> {
        if depth >= 32 {
            return Err(Syntax::error(
                "Type alias nesting exceeded maximum depth in record field default",
                span,
            ));
        }
        self.charge_record_default_pte_budget(budget, 1, span)?;
        match pte {
            PortableTypeExpr::Constrained { ty, .. } if !preserve_constrained => {
                self.peel_alias_portable_type_expr(ty, false, depth + 1, budget, span)
            }
            PortableTypeExpr::Named(name, args) => {
                let alias_cost = match self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))
                {
                    Some(TypeDef::Alias { target, .. }) => Some(
                        super::cost::portable_type_expr_cost_capped(
                            target,
                            (*budget).saturating_add(1),
                        ),
                    ),
                    _ => None,
                };
                if let Some(cost) = alias_cost {
                    self.charge_record_default_pte_budget(budget, cost, span)?;
                    let target = match self
                        .scopes
                        .canonical_type_defs
                        .get(name)
                        .or_else(|| self.scopes.type_defs.get(name))
                    {
                        Some(TypeDef::Alias { target, .. }) => target.clone(),
                        _ => unreachable!(),
                    };
                    let inst = self.subst_portable_type_expr(&target, args, 0, budget, span)?;
                    return self.peel_alias_portable_type_expr(
                        &inst,
                        preserve_constrained,
                        depth + 1,
                        budget,
                        span,
                    );
                }
                let cost =
                    super::cost::portable_type_expr_cost_capped(pte, (*budget).saturating_add(1));
                self.charge_record_default_pte_budget(budget, cost, span)?;
                Ok(pte.clone())
            }
            _ => {
                let cost =
                    super::cost::portable_type_expr_cost_capped(pte, (*budget).saturating_add(1));
                self.charge_record_default_pte_budget(budget, cost, span)?;
                Ok(pte.clone())
            }
        }
    }

    fn portable_type_expr_has_contract_anywhere(
        &mut self,
        pte: &PortableTypeExpr,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<bool, Syntax> {
        if depth >= 32 {
            return Ok(true);
        }
        self.charge_record_default_pte_budget(budget, 1, span)?;
        let resolved = self.peel_alias_portable_type_expr(pte, true, 0, budget, span)?;
        match &resolved {
            PortableTypeExpr::Named(name, args) => {
                let mut alias_cost: Option<usize> = None;
                if let Some(def) = self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))
                {
                    match def {
                        TypeDef::Contract { .. } => return Ok(true),
                        TypeDef::Record(rdef) if rdef.contract.is_some() => return Ok(true),
                        TypeDef::Alias { target, .. } => {
                            alias_cost = Some(super::cost::portable_type_expr_cost_capped(
                                target,
                                (*budget).saturating_add(1),
                            ));
                        }
                        _ => {}
                    }
                }
                if let Some(cost) = alias_cost {
                    self.charge_record_default_pte_budget(budget, cost, span)?;
                    let target = match self
                        .scopes
                        .canonical_type_defs
                        .get(name)
                        .or_else(|| self.scopes.type_defs.get(name))
                    {
                        Some(TypeDef::Alias { target, .. }) => target.clone(),
                        _ => unreachable!(),
                    };
                    let inst = self.subst_portable_type_expr(&target, args, 0, budget, span)?;
                    return self
                        .portable_type_expr_has_contract_anywhere(&inst, depth + 1, budget, span);
                }
                for a in args {
                    if self.portable_type_expr_has_contract_anywhere(a, depth + 1, budget, span)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                for x in xs {
                    if self.portable_type_expr_has_contract_anywhere(x, depth + 1, budget, span)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            PortableTypeExpr::List(inner) | PortableTypeExpr::Neg(inner) => {
                self.portable_type_expr_has_contract_anywhere(inner, depth + 1, budget, span)
            }
            PortableTypeExpr::Record { fields, .. } => {
                for (_, v) in fields {
                    if self.portable_type_expr_has_contract_anywhere(v, depth + 1, budget, span)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            PortableTypeExpr::Function { arg, ret, .. } => Ok(self
                .portable_type_expr_has_contract_anywhere(arg, depth + 1, budget, span)?
                || self
                    .portable_type_expr_has_contract_anywhere(ret, depth + 1, budget, span)?),
            PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                for hf in has_fields {
                    for (_, fte) in &hf.fields {
                        if self.portable_type_expr_has_contract_anywhere(
                            fte,
                            depth + 1,
                            budget,
                            span,
                        )? {
                            return Ok(true);
                        }
                    }
                }
                self.portable_type_expr_has_contract_anywhere(ty, depth + 1, budget, span)
            }
            _ => Ok(false),
        }
    }

    fn check_expected_pte_not_contract(
        &mut self,
        pte: &PortableTypeExpr,
        rec_name: &str,
        field_name: &str,
        pte_budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let resolved = self.peel_alias_portable_type_expr(pte, true, 0, pte_budget, span)?;
        match &resolved {
            PortableTypeExpr::Named(name, _) => {
                if let Some(def) = self
                    .scopes
                    .canonical_type_defs
                    .get(name)
                    .or_else(|| self.scopes.type_defs.get(name))
                {
                    match def {
                        TypeDef::Contract { name: cname, .. } => {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot declare a constant default on field `{}` of record `{}` because type `{}` has a `where` contract",
                                    field_name, rec_name, cname
                                ),
                                span,
                            ));
                        }
                        TypeDef::Record(rdef) if rdef.contract.is_some() => {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct record `{}` with a `where` contract inside default value of field `{}` in record `{}`",
                                    rdef.name, field_name, rec_name
                                ),
                                span,
                            ));
                        }
                        _ => {}
                    }
                }
            }
            PortableTypeExpr::Union(_)
            | PortableTypeExpr::Intersection(_)
            | PortableTypeExpr::Record { .. }
            | PortableTypeExpr::Neg(_)
            | PortableTypeExpr::Constrained { .. }
                if self.portable_type_expr_has_contract_anywhere(
                    &resolved,
                    0,
                    pte_budget,
                    span,
                )? =>
            {
                return Err(Syntax::error(
                    &format!(
                        "Cannot declare a constant default on field `{}` of record `{}` because its type contains a `where` contract",
                        field_name, rec_name
                    ),
                    span,
                ));
            }
            _ => {}
        }
        Ok(())
    }

    fn lookup_record_default_expected_type_def(&self, exp_name: &str) -> Option<&TypeDef> {
        self.lookup_canonical_type_def(exp_name).or_else(|| {
            if exp_name.contains(crate::common::NOMINAL_PROVENANCE_SEP) {
                None
            } else {
                self.scopes.type_defs.get(exp_name)
            }
        })
    }

    fn fail_closed_if_pte_has_contract(
        &mut self,
        pte: &PortableTypeExpr,
        rec_name: &str,
        field_name: &str,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if self.portable_type_expr_has_contract_anywhere(pte, 0, budget, span)? {
            return Err(Syntax::error(
                &format!(
                    "Cannot validate constant default on field `{}` of record `{}` against type containing a `where` contract",
                    field_name, rec_name
                ),
                span,
            ));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_portable_const_against_expected_pte(
        &mut self,
        val: &PortableConst,
        expected_pte: &PortableTypeExpr,
        rec_name: &str,
        field_name: &str,
        depth: usize,
        budget: &mut usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        if depth > MAX_RECORD_DEFAULT_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Default value of field `{}` in record `{}` exceeded maximum nesting depth ({})",
                    field_name, rec_name, MAX_RECORD_DEFAULT_DEPTH
                ),
                span,
            ));
        }
        self.charge_record_default_pte_budget(budget, 1, span)?;
        self.check_expected_pte_not_contract(expected_pte, rec_name, field_name, budget, span)?;
        let resolved = self.peel_alias_portable_type_expr(expected_pte, false, 0, budget, span)?;
        match (val, &resolved) {
            (PortableConst::Tuple(xs), PortableTypeExpr::Tuple(ts)) if xs.len() == ts.len() => {
                for (x, t) in xs.iter().zip(ts.iter()) {
                    self.validate_portable_const_against_expected_pte(
                        x,
                        t,
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::List(xs), PortableTypeExpr::List(t)) => {
                for x in xs {
                    self.validate_portable_const_against_expected_pte(
                        x,
                        t,
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::List(xs), PortableTypeExpr::Named(n, args))
                if n == "List" && args.len() == 1 =>
            {
                for x in xs {
                    self.validate_portable_const_against_expected_pte(
                        x,
                        &args[0],
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::Map(entries), PortableTypeExpr::Named(n, args))
                if n == "Map" && args.len() == 2 =>
            {
                for (k, v) in entries {
                    self.validate_portable_const_against_expected_pte(
                        k,
                        &args[0],
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                    self.validate_portable_const_against_expected_pte(
                        v,
                        &args[1],
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::Set(xs), PortableTypeExpr::Named(n, args))
                if n == "Set" && args.len() == 1 =>
            {
                for x in xs {
                    self.validate_portable_const_against_expected_pte(
                        x,
                        &args[0],
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::Label(ctor_name), PortableTypeExpr::Named(exp_name, _)) => {
                let confirmed_nullary = match self.lookup_record_default_expected_type_def(exp_name)
                {
                    Some(TypeDef::Adt(adt)) if !(adt.is_opaque && adt.sealed) => {
                        matches!(adt.constructors.get(ctor_name), Some(None))
                    }
                    None => matches!(
                        (
                            crate::common::nominal_display_name(exp_name),
                            ctor_name.as_str()
                        ),
                        ("Option", "None") | ("Ordering", "LT" | "EQ" | "GT")
                    ),
                    _ => false,
                };
                if !confirmed_nullary {
                    self.fail_closed_if_pte_has_contract(
                        &resolved,
                        rec_name,
                        field_name,
                        budget,
                        span,
                    )?;
                }
            }
            (PortableConst::CtorApp(ctor_name, inner), PortableTypeExpr::Named(exp_name, args)) => {
                let payload_cost = self
                    .lookup_record_default_expected_type_def(exp_name)
                    .and_then(|def| match def {
                        TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => adt
                            .constructors
                            .get(ctor_name)
                            .and_then(|opt| opt.as_ref())
                            .map(|pte| {
                                super::cost::portable_type_expr_cost_capped(
                                    pte,
                                    (*budget).saturating_add(1),
                                )
                            }),
                        _ => None,
                    });
                let raw_payload = if let Some(cost) = payload_cost {
                    self.charge_record_default_pte_budget(budget, cost, span)?;
                    self.lookup_record_default_expected_type_def(exp_name)
                        .and_then(|def| match def {
                            TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => {
                                adt.constructors.get(ctor_name).and_then(|opt| opt.clone())
                            }
                            _ => None,
                        })
                } else {
                    None
                };
                if let Some(payload_pte) = raw_payload {
                    let inst =
                        self.subst_portable_type_expr(&payload_pte, args, 0, budget, span)?;
                    self.validate_portable_const_against_expected_pte(
                        inner,
                        &inst,
                        rec_name,
                        field_name,
                        depth + 1,
                        budget,
                        span,
                    )?;
                } else {
                    self.fail_closed_if_pte_has_contract(
                        &resolved,
                        rec_name,
                        field_name,
                        budget,
                        span,
                    )?;
                }
            }
            (
                PortableConst::NominalRecord(_, fs),
                PortableTypeExpr::Record {
                    fields: exp_fields, ..
                },
            ) => {
                for (k, v) in fs {
                    if let Some((_, exp_ft)) = exp_fields.iter().find(|(ek, _)| ek == k) {
                        self.validate_portable_const_against_expected_pte(
                            v,
                            exp_ft,
                            rec_name,
                            field_name,
                            depth + 1,
                            budget,
                            span,
                        )?;
                    } else {
                        self.fail_closed_if_pte_has_contract(
                            &resolved,
                            rec_name,
                            field_name,
                            budget,
                            span,
                        )?;
                    }
                }
            }
            (
                PortableConst::NominalRecord(_, fs),
                PortableTypeExpr::Named(exp_name, args),
            ) => {
                let fields_cost = match self.lookup_record_default_expected_type_def(exp_name) {
                    Some(TypeDef::Record(rdef))
                        if !(rdef.is_opaque && rdef.sealed) && rdef.contract.is_none() =>
                    {
                        Some(super::cost::record_fields_cost_capped(
                            &rdef.fields,
                            (*budget).saturating_add(1),
                        ))
                    }
                    _ => None,
                };
                let rdef_fields = if let Some(cost) = fields_cost {
                    self.charge_record_default_pte_budget(budget, cost, span)?;
                    match self.lookup_record_default_expected_type_def(exp_name) {
                        Some(TypeDef::Record(rdef))
                            if !(rdef.is_opaque && rdef.sealed) && rdef.contract.is_none() =>
                        {
                            Some(rdef.fields.clone())
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(rdef_fields) = rdef_fields {
                    for (k, v) in fs {
                        if let Some((_, fte)) = rdef_fields.iter().find(|(fk, _)| fk == k) {
                            let inst =
                                self.subst_portable_type_expr(fte, args, 0, budget, span)?;
                            self.validate_portable_const_against_expected_pte(
                                v,
                                &inst,
                                rec_name,
                                field_name,
                                depth + 1,
                                budget,
                                span,
                            )?;
                        } else {
                            self.fail_closed_if_pte_has_contract(
                                &resolved,
                                rec_name,
                                field_name,
                                budget,
                                span,
                            )?;
                        }
                    }
                } else {
                    self.fail_closed_if_pte_has_contract(
                        &resolved,
                        rec_name,
                        field_name,
                        budget,
                        span,
                    )?;
                }
            }
            (
                PortableConst::StructVariant(ctor_name, fs),
                PortableTypeExpr::Named(exp_name, args),
            ) => {
                let payload_cost = self
                    .lookup_record_default_expected_type_def(exp_name)
                    .and_then(|def| match def {
                        TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => adt
                            .constructors
                            .get(ctor_name)
                            .and_then(|opt| opt.as_ref())
                            .map(|pte| {
                                super::cost::portable_type_expr_cost_capped(
                                    pte,
                                    (*budget).saturating_add(1),
                                )
                            }),
                        _ => None,
                    });
                let raw_payload = if let Some(cost) = payload_cost {
                    self.charge_record_default_pte_budget(budget, cost, span)?;
                    self.lookup_record_default_expected_type_def(exp_name)
                        .and_then(|def| match def {
                            TypeDef::Adt(adt) if !(adt.is_opaque && adt.sealed) => {
                                adt.constructors.get(ctor_name).and_then(|opt| opt.clone())
                            }
                            _ => None,
                        })
                } else {
                    None
                };
                if let Some(payload_pte) = raw_payload {
                    let inst =
                        self.subst_portable_type_expr(&payload_pte, args, 0, budget, span)?;
                    self.check_expected_pte_not_contract(
                        &inst,
                        rec_name,
                        field_name,
                        budget,
                        span,
                    )?;
                    if let PortableTypeExpr::Record {
                        fields: exp_fields, ..
                    } = self.peel_alias_portable_type_expr(&inst, false, 0, budget, span)?
                    {
                        for (k, v) in fs {
                            if let Some((_, exp_ft)) = exp_fields.iter().find(|(ek, _)| ek == k) {
                                self.validate_portable_const_against_expected_pte(
                                    v,
                                    exp_ft,
                                    rec_name,
                                    field_name,
                                    depth + 1,
                                    budget,
                                    span,
                                )?;
                            } else {
                                self.fail_closed_if_pte_has_contract(
                                    &inst,
                                    rec_name,
                                    field_name,
                                    budget,
                                    span,
                                )?;
                                self.fail_closed_if_pte_has_contract(
                                    &resolved,
                                    rec_name,
                                    field_name,
                                    budget,
                                    span,
                                )?;
                            }
                        }
                    } else {
                        self.fail_closed_if_pte_has_contract(
                            &inst,
                            rec_name,
                            field_name,
                            budget,
                            span,
                        )?;
                        self.fail_closed_if_pte_has_contract(
                            &resolved,
                            rec_name,
                            field_name,
                            budget,
                            span,
                        )?;
                    }
                } else {
                    self.fail_closed_if_pte_has_contract(
                        &resolved,
                        rec_name,
                        field_name,
                        budget,
                        span,
                    )?;
                }
            }
            _ => {
                self.fail_closed_if_pte_has_contract(
                    &resolved,
                    rec_name,
                    field_name,
                    budget,
                    span,
                )?;
            }
        }
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn precheck_record_default_expr<'a>(
        &mut self,
        expr: &Spanned<SST>,
        rec_name: &str,
        field_name: &str,
        pending_block_records: Option<&PendingBlockRecordDecls<'a>>,
        depth: usize,
        budget: &mut usize,
        pte_budget: &mut usize,
    ) -> Result<(), Syntax> {
        if depth > MAX_RECORD_DEFAULT_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Default value of field `{}` in record `{}` exceeded maximum nesting depth ({})",
                    field_name, rec_name, MAX_RECORD_DEFAULT_DEPTH
                ),
                &expr.span,
            ));
        }
        self.charge_record_default_precheck_budget(budget, 1, rec_name, field_name, &expr.span)?;

        match &expr.item {
            SST::Base(Base::Lit(Lit::Regex(_))) => Err(Syntax::error(
                &format!(
                    "Regex literals are not allowed in default value of field `{}` in record `{}`",
                    field_name, rec_name
                ),
                &expr.span,
            )),
            SST::Base(Base::Lit(Lit::String(s) | Lit::Keyword(s))) => {
                let extra = s.len() / 64;
                self.charge_record_default_precheck_budget(
                    budget,
                    extra,
                    rec_name,
                    field_name,
                    &expr.span,
                )
            }
            SST::Base(Base::Lit(_)) => Ok(()),
            SST::Base(Base::UnaryOp(UnaryOp::Neg | UnaryOp::Pos, inner)) => match &inner.item {
                SST::Base(Base::Lit(
                    Lit::Integer(_) | Lit::Float(_) | Lit::Rat(_) | Lit::Decimal(_),
                )) => Ok(()),
                _ => Err(Syntax::error(
                    &format!(
                        "Unary numeric operators in default value of field `{}` in record `{}` may only wrap numeric literals",
                        field_name, rec_name
                    ),
                    &expr.span,
                )),
            },
            SST::Base(Base::Tuple(xs) | Base::List(xs)) => {
                for x in xs {
                    self.precheck_record_default_expr(
                        x,
                        rec_name,
                        field_name,
                        pending_block_records,
                        depth + 1,
                        budget,
                        pte_budget,
                    )?;
                }
                Ok(())
            }
            SST::Base(Base::Label(_, ctor_name)) => {
                let Some(adt_name) = self.scopes.ctor_to_adt.get(ctor_name).cloned() else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    ));
                };
                let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(&adt_name) else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    ));
                };
                if adt.is_opaque || adt.sealed {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                            adt.name, field_name, rec_name
                        ),
                        &expr.span,
                    ));
                }
                match adt.constructors.get(ctor_name) {
                    Some(None) => Ok(()),
                    Some(Some(_)) => Err(Syntax::error(
                        &format!(
                            "Constructor `{}` requires a payload argument in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    )),
                    None => Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    )),
                }
            }
            SST::Base(Base::Call(fun, arg)) => match &fun.item {
                SST::Base(Base::Builtin(
                    Builtin::BytesEmpty | Builtin::MapEmpty | Builtin::SetEmpty,
                )) => {
                    if matches!(&arg.item, SST::Base(Base::Lit(Lit::Unit))) {
                        Ok(())
                    } else {
                        Err(Syntax::error(
                            &format!(
                                "Expected `()` argument in constant container/bytes default of field `{}` in record `{}`",
                                field_name, rec_name
                            ),
                            &arg.span,
                        ))
                    }
                }
                SST::Base(Base::Builtin(Builtin::MapFrom)) => match &arg.item {
                    SST::Base(Base::List(pairs)) => {
                        for pair in pairs {
                            match &pair.item {
                                SST::Base(Base::Tuple(kv)) if kv.len() == 2 => {
                                    self.precheck_record_default_expr(
                                        &kv[0],
                                        rec_name,
                                        field_name,
                                        pending_block_records,
                                        depth + 1,
                                        budget,
                                        pte_budget,
                                    )?;
                                    self.precheck_record_default_expr(
                                        &kv[1],
                                        rec_name,
                                        field_name,
                                        pending_block_records,
                                        depth + 1,
                                        budget,
                                        pte_budget,
                                    )?;
                                }
                                _ => {
                                    return Err(Syntax::error(
                                        &format!(
                                            "Non-constant map literal entry in default value of field `{}` in record `{}`",
                                            field_name, rec_name
                                        ),
                                        &pair.span,
                                    ));
                                }
                            }
                        }
                        Ok(())
                    }
                    _ => Err(Syntax::error(
                        &format!(
                            "Non-constant `map-from` call in default value of field `{}` in record `{}`",
                            field_name, rec_name
                        ),
                        &expr.span,
                    )),
                },
                SST::Base(Base::Builtin(Builtin::SetFrom)) => match &arg.item {
                    SST::Base(Base::List(items)) => {
                        for item in items {
                            self.precheck_record_default_expr(
                                item,
                                rec_name,
                                field_name,
                                pending_block_records,
                                depth + 1,
                                budget,
                                pte_budget,
                            )?;
                        }
                        Ok(())
                    }
                    _ => Err(Syntax::error(
                        &format!(
                            "Non-constant `set-from` call in default value of field `{}` in record `{}`",
                            field_name, rec_name
                        ),
                        &expr.span,
                    )),
                },
                SST::Base(Base::Label(_, ctor_name)) => {
                    let Some(adt_name) = self.scopes.ctor_to_adt.get(ctor_name).cloned() else {
                        return Err(Syntax::error(
                            &format!(
                                "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                                ctor_name, field_name, rec_name
                            ),
                            &fun.span,
                        ));
                    };
                    let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(&adt_name) else {
                        return Err(Syntax::error(
                            &format!(
                                "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                                ctor_name, field_name, rec_name
                            ),
                            &fun.span,
                        ));
                    };
                    if adt.is_opaque || adt.sealed {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                                adt.name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                    let payload_cost = match adt.constructors.get(ctor_name) {
                        Some(Some(payload_pte)) => Some(super::cost::portable_type_expr_cost_capped(
                            payload_pte,
                            (*pte_budget).saturating_add(1),
                        )),
                        Some(None) => {
                            return Err(Syntax::error(
                                &format!(
                                    "Nullary constructor `{}` does not accept an argument in default value of field `{}` in record `{}`",
                                    ctor_name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        None => {
                            return Err(Syntax::error(
                                &format!(
                                    "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                                    ctor_name, field_name, rec_name
                                ),
                                &fun.span,
                            ));
                        }
                    };
                    if let Some(cost) = payload_cost {
                        self.charge_record_default_pte_budget(pte_budget, cost, &expr.span)?;
                        let payload_pte = match self.scopes.type_defs.get(&adt_name) {
                            Some(TypeDef::Adt(adt)) => adt
                                .constructors
                                .get(ctor_name)
                                .and_then(|opt| opt.as_ref())
                                .cloned(),
                            _ => None,
                        };
                        if let Some(payload_pte) = payload_pte {
                            self.check_expected_pte_not_contract(
                                &payload_pte,
                                rec_name,
                                field_name,
                                pte_budget,
                                &expr.span,
                            )?;
                        }
                    }
                    self.precheck_record_default_expr(
                        arg,
                        rec_name,
                        field_name,
                        pending_block_records,
                        depth + 1,
                        budget,
                        pte_budget,
                    )
                }
                _ => Err(Syntax::error(
                    &format!(
                        "Arbitrary function calls are not allowed in default value of field `{}` in record `{}` (only constant literals, containers, `bytes-empty ()`, and non-opaque contract-free constructors are allowed)",
                        field_name, rec_name
                    ),
                    &expr.span,
                )),
            },
            SST::Base(Base::NominalRecord(inner_name, fs)) => {
                if let Some(TypeDef::Record(rdef)) = self.scopes.type_defs.get(inner_name) {
                    if rdef.is_opaque || rdef.sealed {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot construct opaque record `{}` inside default value of field `{}` in record `{}`",
                                inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                    if rdef.contract.is_some() {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot construct record `{}` with a `where` contract inside default value of field `{}` in record `{}`",
                                inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                } else if let Some(adt_name) = self.scopes.ctor_to_adt.get(inner_name).cloned() {
                    let payload_cost = if let Some(TypeDef::Adt(adt)) =
                        self.scopes.type_defs.get(&adt_name)
                    {
                        if adt.is_opaque || adt.sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                                    adt.name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        adt.constructors
                            .get(inner_name)
                            .and_then(|opt| opt.as_ref())
                            .map(|pte| {
                                super::cost::portable_type_expr_cost_capped(
                                    pte,
                                    (*pte_budget).saturating_add(1),
                                )
                            })
                    } else {
                        None
                    };
                    if let Some(cost) = payload_cost {
                        self.charge_record_default_pte_budget(pte_budget, cost, &expr.span)?;
                        let payload_pte = match self.scopes.type_defs.get(&adt_name) {
                            Some(TypeDef::Adt(adt)) => adt
                                .constructors
                                .get(inner_name)
                                .and_then(|opt| opt.as_ref())
                                .cloned(),
                            _ => None,
                        };
                        if let Some(payload_pte) = payload_pte {
                            self.check_expected_pte_not_contract(
                                &payload_pte,
                                rec_name,
                                field_name,
                                pte_budget,
                                &expr.span,
                            )?;
                        }
                    }
                }
                for (_, val) in fs {
                    self.precheck_record_default_expr(
                        val,
                        rec_name,
                        field_name,
                        pending_block_records,
                        depth + 1,
                        budget,
                        pte_budget,
                    )?;
                }
                Ok(())
            }
            SST::Base(Base::NominalRecordDefaults(inner_name, fs)) => {
                if let Some(TypeDef::Record(rdef)) = self.scopes.type_defs.get(inner_name) {
                    let inner_qname = rdef.qualified_name.clone();
                    let is_opaque = rdef.is_opaque;
                    let sealed = rdef.sealed;
                    let has_contract = rdef.contract.is_some();
                    let has_defaults = !rdef.defaults.is_empty();
                    if is_opaque || sealed {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot construct opaque record `{}` inside default value of field `{}` in record `{}`",
                                inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                    if has_contract {
                        return Err(Syntax::error(
                            &format!(
                                "Cannot construct record `{}` with a `where` contract inside default value of field `{}` in record `{}`",
                                inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                    if self.scopes.visiting_record_defaults.contains(&inner_qname) {
                        return Err(Syntax::error(
                            &format!(
                                "Cyclic record field default involving record `{}`",
                                inner_name
                            ),
                            &expr.span,
                        ));
                    }
                    if !has_defaults {
                        if let Some((pending_td, pending_span)) = pending_block_records
                            .and_then(|m| m.get(&inner_qname))
                            .copied()
                        {
                            self.validate_and_lower_record_defaults(
                                pending_td,
                                &inner_qname,
                                pending_block_records,
                                depth + 1,
                                pending_span,
                            )?;
                        }
                    }
                } else if self.is_struct_variant_ctor(inner_name) {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot use default field fill `..` on ADT struct variant `{}`",
                            inner_name
                        ),
                        &expr.span,
                    ));
                }
                for (_, val) in fs {
                    self.precheck_record_default_expr(
                        val,
                        rec_name,
                        field_name,
                        pending_block_records,
                        depth + 1,
                        budget,
                        pte_budget,
                    )?;
                }
                Ok(())
            }
            SST::Base(Base::Symbol(sym)) => {
                let name = self
                    .scopes
                    .symbol_names
                    .get(sym)
                    .map(String::as_str)
                    .unwrap_or("<unknown>");
                Err(Syntax::error(
                    &format!(
                        "Free variable `{}` is not allowed in default value of field `{}` in record `{}` (only constant literals, containers, `bytes-empty ()`, and non-opaque contract-free constructors are allowed)",
                        name, field_name, rec_name
                    ),
                    &expr.span,
                ))
            }
            SST::ScopedLambda(_) => Err(Syntax::error(
                &format!(
                    "Closures are not allowed in default value of field `{}` in record `{}` (only constant literals and constructors over constants are allowed)",
                    field_name, rec_name
                ),
                &expr.span,
            )),
            SST::Base(Base::DeclareMut(_, _) | Base::MutAssign(_, _)) => Err(Syntax::error(
                &format!(
                    "Mutable bindings are not allowed in default value of field `{}` in record `{}`",
                    field_name, rec_name
                ),
                &expr.span,
            )),
            SST::Base(Base::Raise(_) | Base::Warn(_) | Base::Defer(_))
            | SST::ScopedHandle(_)
            | SST::ScopedRestart(_)
            | SST::ScopedDefer(_) => Err(Syntax::error(
                &format!(
                    "Effectful expressions are not allowed in default value of field `{}` in record `{}`",
                    field_name, rec_name
                ),
                &expr.span,
            )),
            _ => Err(Syntax::error(
                &format!(
                    "Non-constant expression is not allowed in default value of field `{}` in record `{}` (only constant literals, containers, `bytes-empty ()`, and non-opaque contract-free constructors are allowed)",
                    field_name, rec_name
                ),
                &expr.span,
            )),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_record_default_to_portable_const(
        &mut self,
        expr: &Spanned<SST>,
        expected_pte: Option<&PortableTypeExpr>,
        float_decimal_spans: &HashSet<SpanKey>,
        rec_name: &str,
        field_name: &str,
        depth: usize,
        node_budget: &mut usize,
        per_record_budget: &mut usize,
        pte_budget: &mut usize,
    ) -> Result<PortableConst, Syntax> {
        if depth > MAX_RECORD_DEFAULT_DEPTH {
            return Err(Syntax::error(
                &format!(
                    "Default value of field `{}` in record `{}` exceeded maximum nesting depth ({})",
                    field_name, rec_name, MAX_RECORD_DEFAULT_DEPTH
                ),
                &expr.span,
            ));
        }
        self.charge_record_default_const_budget(
            node_budget,
            per_record_budget,
            1,
            rec_name,
            field_name,
            &expr.span,
        )?;

        if let Some(pte) = expected_pte {
            self.check_expected_pte_not_contract(
                pte,
                rec_name,
                field_name,
                pte_budget,
                &expr.span,
            )?;
        }
        let resolved_pte = match expected_pte {
            Some(pte) => {
                Some(self.peel_alias_portable_type_expr(pte, false, 0, pte_budget, &expr.span)?)
            }
            None => None,
        };

        match &expr.item {
            SST::Base(Base::Lit(lit)) => match lit {
                Lit::Unit => Ok(PortableConst::Unit),
                Lit::Boolean(b) => Ok(PortableConst::Bool(*b)),
                Lit::Integer(n) => Ok(PortableConst::Int(*n)),
                Lit::Float(f) => Ok(PortableConst::float(*f)),
                Lit::Rat(r) => Ok(PortableConst::Rat(**r)),
                Lit::Decimal(pair) => {
                    if float_decimal_spans.contains(&expr.span.key()) {
                        Ok(PortableConst::float(pair.1))
                    } else {
                        Ok(PortableConst::Rat(pair.0))
                    }
                }
                Lit::String(s) => {
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        s.len() / 64,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    Ok(PortableConst::String(s.clone()))
                }
                Lit::Keyword(k) => {
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        k.len() / 64,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    Ok(PortableConst::Keyword(k.clone()))
                }
                Lit::Regex(_) => Err(Syntax::error(
                    &format!(
                        "Regex literals are not allowed in default value of field `{}` in record `{}`",
                        field_name, rec_name
                    ),
                    &expr.span,
                )),
            },
            SST::Base(Base::UnaryOp(UnaryOp::Neg, inner)) => match &inner.item {
                SST::Base(Base::Lit(Lit::Integer(n))) => {
                    let neg = n.checked_neg().ok_or_else(|| {
                        Syntax::error(
                            &format!(
                                "Integer literal overflow in default value of field `{}` in record `{}`",
                                field_name, rec_name
                            ),
                            &expr.span,
                        )
                    })?;
                    Ok(PortableConst::Int(neg))
                }
                SST::Base(Base::Lit(Lit::Float(f))) => Ok(PortableConst::float(-*f)),
                SST::Base(Base::Lit(Lit::Rat(r))) => {
                    let neg = r.checked_neg().ok_or_else(|| {
                        Syntax::error(
                            &format!(
                                "Rational literal overflow in default value of field `{}` in record `{}`",
                                field_name, rec_name
                            ),
                            &expr.span,
                        )
                    })?;
                    Ok(PortableConst::Rat(neg))
                }
                SST::Base(Base::Lit(Lit::Decimal(pair))) => {
                    if float_decimal_spans.contains(&inner.span.key()) {
                        Ok(PortableConst::float(-pair.1))
                    } else {
                        let neg = pair.0.checked_neg().ok_or_else(|| {
                            Syntax::error(
                                &format!(
                                    "Decimal literal overflow in default value of field `{}` in record `{}`",
                                    field_name, rec_name
                                ),
                                &expr.span,
                            )
                        })?;
                        Ok(PortableConst::Rat(neg))
                    }
                }
                _ => Err(Syntax::error(
                    &format!(
                        "Unary `-` in default value of field `{}` in record `{}` may only wrap numeric literals",
                        field_name, rec_name
                    ),
                    &expr.span,
                )),
            },
            SST::Base(Base::UnaryOp(UnaryOp::Pos, inner)) => self
                .lower_record_default_to_portable_const(
                    inner,
                    resolved_pte.as_ref(),
                    float_decimal_spans,
                    rec_name,
                    field_name,
                    depth + 1,
                    node_budget,
                    per_record_budget,
                    pte_budget,
                ),
            SST::Base(Base::Tuple(xs)) => {
                let elem_ptes = match resolved_pte.as_ref() {
                    Some(PortableTypeExpr::Tuple(ts)) if ts.len() == xs.len() => Some(ts.as_slice()),
                    _ => None,
                };
                let mut out = Vec::with_capacity(xs.len());
                for (i, x) in xs.iter().enumerate() {
                    out.push(self.lower_record_default_to_portable_const(
                        x,
                        elem_ptes.and_then(|ts| ts.get(i)),
                        float_decimal_spans,
                        rec_name,
                        field_name,
                        depth + 1,
                        node_budget,
                        per_record_budget,
                        pte_budget,
                    )?);
                }
                Ok(PortableConst::Tuple(out))
            }
            SST::Base(Base::List(xs)) => {
                let elem_pte = match resolved_pte.as_ref() {
                    Some(PortableTypeExpr::List(t)) => Some(t.as_ref()),
                    Some(PortableTypeExpr::Named(n, args))
                        if n == "List" && args.len() == 1 =>
                    {
                        Some(&args[0])
                    }
                    _ => None,
                };
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(self.lower_record_default_to_portable_const(
                        x,
                        elem_pte,
                        float_decimal_spans,
                        rec_name,
                        field_name,
                        depth + 1,
                        node_budget,
                        per_record_budget,
                        pte_budget,
                    )?);
                }
                Ok(PortableConst::List(out))
            }
            SST::Base(Base::Label(_, ctor_name)) => {
                let adt_name = self.scopes.ctor_to_adt.get(ctor_name).ok_or_else(|| {
                    Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    )
                })?;
                let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(adt_name) else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                            ctor_name, field_name, rec_name
                        ),
                        &expr.span,
                    ));
                };
                if adt.is_opaque || adt.sealed {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                            adt.name, field_name, rec_name
                        ),
                        &expr.span,
                    ));
                }
                self.charge_record_default_const_budget(
                    node_budget,
                    per_record_budget,
                    ctor_name.len() / 64,
                    rec_name,
                    field_name,
                    &expr.span,
                )?;
                Ok(PortableConst::Label(ctor_name.clone()))
            }
            SST::Base(Base::Call(fun, arg)) => match &fun.item {
                SST::Base(Base::Builtin(Builtin::BytesEmpty))
                    if matches!(&arg.item, SST::Base(Base::Lit(Lit::Unit))) =>
                {
                    Ok(PortableConst::BytesEmpty)
                }
                SST::Base(Base::Builtin(Builtin::MapEmpty))
                    if matches!(&arg.item, SST::Base(Base::Lit(Lit::Unit))) =>
                {
                    Ok(PortableConst::Map(Vec::new()))
                }
                SST::Base(Base::Builtin(Builtin::SetEmpty))
                    if matches!(&arg.item, SST::Base(Base::Lit(Lit::Unit))) =>
                {
                    Ok(PortableConst::Set(Vec::new()))
                }
                SST::Base(Base::Builtin(Builtin::MapFrom)) => {
                    let SST::Base(Base::List(pairs)) = &arg.item else {
                        return Err(Syntax::error(
                            &format!(
                                "Non-constant `map-from` call in default value of field `{}` in record `{}`",
                                field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    };
                    let (k_pte, v_pte) = match resolved_pte.as_ref() {
                        Some(PortableTypeExpr::Named(n, args))
                            if n == "Map" && args.len() == 2 =>
                        {
                            (Some(&args[0]), Some(&args[1]))
                        }
                        _ => (None, None),
                    };
                    let mut entries = Vec::with_capacity(pairs.len());
                    for pair in pairs {
                        let SST::Base(Base::Tuple(kv)) = &pair.item else {
                            return Err(Syntax::error(
                                &format!(
                                    "Non-constant map entry in default value of field `{}` in record `{}`",
                                    field_name, rec_name
                                ),
                                &pair.span,
                            ));
                        };
                        if kv.len() != 2 {
                            return Err(Syntax::error(
                                &format!(
                                    "Non-constant map entry in default value of field `{}` in record `{}`",
                                    field_name, rec_name
                                ),
                                &pair.span,
                            ));
                        }
                        let k = self.lower_record_default_to_portable_const(
                            &kv[0],
                            k_pte,
                            float_decimal_spans,
                            rec_name,
                            field_name,
                            depth + 1,
                            node_budget,
                            per_record_budget,
                            pte_budget,
                        )?;
                        let v = self.lower_record_default_to_portable_const(
                            &kv[1],
                            v_pte,
                            float_decimal_spans,
                            rec_name,
                            field_name,
                            depth + 1,
                            node_budget,
                            per_record_budget,
                            pte_budget,
                        )?;
                        entries.push((k, v));
                    }
                    Ok(PortableConst::Map(entries))
                }
                SST::Base(Base::Builtin(Builtin::SetFrom)) => {
                    let SST::Base(Base::List(items)) = &arg.item else {
                        return Err(Syntax::error(
                            &format!(
                                "Non-constant `set-from` call in default value of field `{}` in record `{}`",
                                field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    };
                    let elem_pte = match resolved_pte.as_ref() {
                        Some(PortableTypeExpr::Named(n, args))
                            if n == "Set" && args.len() == 1 =>
                        {
                            Some(&args[0])
                        }
                        _ => None,
                    };
                    let mut out = Vec::with_capacity(items.len());
                    for item in items {
                        out.push(self.lower_record_default_to_portable_const(
                            item,
                            elem_pte,
                            float_decimal_spans,
                            rec_name,
                            field_name,
                            depth + 1,
                            node_budget,
                            per_record_budget,
                            pte_budget,
                        )?);
                    }
                    Ok(PortableConst::Set(out))
                }
                SST::Base(Base::Label(_, ctor_name)) => {
                    let adt_name = self.scopes.ctor_to_adt.get(ctor_name).cloned().ok_or_else(|| {
                        Syntax::error(
                            &format!(
                                "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                                ctor_name, field_name, rec_name
                            ),
                            &fun.span,
                        )
                    })?;
                    let payload_cost = {
                        let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(&adt_name) else {
                            return Err(Syntax::error(
                                &format!(
                                    "Unknown constructor `{}` in default value of field `{}` in record `{}`",
                                    ctor_name, field_name, rec_name
                                ),
                                &fun.span,
                            ));
                        };
                        if adt.is_opaque || adt.sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                                    adt.name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        adt.constructors
                            .get(ctor_name)
                            .and_then(|opt| opt.as_ref())
                            .map(|pte| {
                                super::cost::portable_type_expr_cost_capped(
                                    pte,
                                    (*pte_budget).saturating_add(1),
                                )
                            })
                    };
                    let raw_payload_pte = if let Some(cost) = payload_cost {
                        self.charge_record_default_pte_budget(pte_budget, cost, &expr.span)?;
                        match self.scopes.type_defs.get(&adt_name) {
                            Some(TypeDef::Adt(adt)) => adt
                                .constructors
                                .get(ctor_name)
                                .and_then(|opt| opt.as_ref())
                                .cloned(),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        ctor_name.len() / 64,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    let inst_payload_pte = match raw_payload_pte {
                        Some(payload_pte) => {
                            if let Some(PortableTypeExpr::Named(_, args)) = resolved_pte.as_ref() {
                                Some(self.subst_portable_type_expr(
                                    &payload_pte,
                                    args,
                                    0,
                                    pte_budget,
                                    &expr.span,
                                )?)
                            } else {
                                Some(payload_pte)
                            }
                        }
                        None => None,
                    };
                    let lowered_arg = self.lower_record_default_to_portable_const(
                        arg,
                        inst_payload_pte.as_ref(),
                        float_decimal_spans,
                        rec_name,
                        field_name,
                        depth + 1,
                        node_budget,
                        per_record_budget,
                        pte_budget,
                    )?;
                    Ok(PortableConst::CtorApp(
                        ctor_name.clone(),
                        Box::new(lowered_arg),
                    ))
                }
                _ => Err(Syntax::error(
                    &format!(
                        "Non-constant call expression in default value of field `{}` in record `{}`",
                        field_name, rec_name
                    ),
                    &expr.span,
                )),
            },
            SST::Base(Base::NominalRecord(inner_name, fs)) => {
                let rec_fields_cost = match self.scopes.type_defs.get(inner_name) {
                    Some(TypeDef::Record(rdef)) => {
                        if rdef.is_opaque || rdef.sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct opaque record `{}` inside default value of field `{}` in record `{}`",
                                    inner_name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        if rdef.contract.is_some() {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct record `{}` with a `where` contract inside default value of field `{}` in record `{}`",
                                    inner_name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        Some(super::cost::record_fields_cost_capped(
                            &rdef.fields,
                            (*pte_budget).saturating_add(1),
                        ))
                    }
                    _ => None,
                };
                if let Some(fields_cost) = rec_fields_cost {
                    self.charge_record_default_pte_budget(pte_budget, fields_cost, &expr.span)?;
                    let rdef_fields = match self.scopes.type_defs.get(inner_name) {
                        Some(TypeDef::Record(rdef)) => rdef.fields.clone(),
                        _ => unreachable!(),
                    };
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        inner_name.len() / 64,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    let type_args = match resolved_pte.as_ref() {
                        Some(PortableTypeExpr::Named(_, args)) => args.as_slice(),
                        _ => &[],
                    };
                    let exp_rec_fields = match resolved_pte.as_ref() {
                        Some(PortableTypeExpr::Record { fields, .. }) => Some(fields.as_slice()),
                        _ => None,
                    };
                    let mut out_fs = Vec::with_capacity(fs.len());
                    for (k, v) in fs {
                        self.charge_record_default_const_budget(
                            node_budget,
                            per_record_budget,
                            1usize.saturating_add(k.len() / 64),
                            rec_name,
                            field_name,
                            &v.span,
                        )?;
                        let child_pte = match rdef_fields.iter().find(|(fk, _)| fk == k) {
                            Some((_, fte)) => Some(self.subst_portable_type_expr(
                                fte,
                                type_args,
                                0,
                                pte_budget,
                                &v.span,
                            )?),
                            None => None,
                        };
                        let lowered = self.lower_record_default_to_portable_const(
                            v,
                            child_pte.as_ref(),
                            float_decimal_spans,
                            rec_name,
                            field_name,
                            depth + 1,
                            node_budget,
                            per_record_budget,
                            pte_budget,
                        )?;
                        if let Some((_, exp_ft)) =
                            exp_rec_fields.and_then(|efs| efs.iter().find(|(ek, _)| ek == k))
                        {
                            self.validate_portable_const_against_expected_pte(
                                &lowered,
                                exp_ft,
                                rec_name,
                                field_name,
                                depth + 1,
                                pte_budget,
                                &v.span,
                            )?;
                        }
                        out_fs.push((k.clone(), lowered));
                    }
                    return Ok(PortableConst::NominalRecord(inner_name.clone(), out_fs));
                }
                if let Some(adt_name) = self.scopes.ctor_to_adt.get(inner_name).cloned() {
                    let adt_payload_cost = match self.scopes.type_defs.get(&adt_name) {
                        Some(TypeDef::Adt(adt)) => {
                            if adt.is_opaque || adt.sealed {
                                return Err(Syntax::error(
                                    &format!(
                                        "Cannot construct opaque ADT `{}` inside default value of field `{}` in record `{}`",
                                        adt.name, field_name, rec_name
                                    ),
                                    &expr.span,
                                ));
                            }
                            Some(
                                adt.constructors
                                    .get(inner_name)
                                    .and_then(|opt| opt.as_ref())
                                    .map(|pte| {
                                        super::cost::portable_type_expr_cost_capped(
                                            pte,
                                            (*pte_budget).saturating_add(1),
                                        )
                                    }),
                            )
                        }
                        _ => None,
                    };
                    if let Some(opt_payload_cost) = adt_payload_cost {
                        let raw_payload_pte = if let Some(cost) = opt_payload_cost {
                            self.charge_record_default_pte_budget(pte_budget, cost, &expr.span)?;
                            match self.scopes.type_defs.get(&adt_name) {
                                Some(TypeDef::Adt(adt)) => adt
                                    .constructors
                                    .get(inner_name)
                                    .and_then(|opt| opt.as_ref())
                                    .cloned(),
                                _ => None,
                            }
                        } else {
                            None
                        };
                        self.charge_record_default_const_budget(
                            node_budget,
                            per_record_budget,
                            inner_name.len() / 64,
                            rec_name,
                            field_name,
                            &expr.span,
                        )?;
                        let type_args = match resolved_pte.as_ref() {
                            Some(PortableTypeExpr::Named(_, args)) => args.as_slice(),
                            _ => &[],
                        };
                        let payload_fields: Option<Vec<(String, PortableTypeExpr)>> =
                            match raw_payload_pte {
                                Some(payload_pte) => {
                                    let inst = self.subst_portable_type_expr(
                                        &payload_pte,
                                        type_args,
                                        0,
                                        pte_budget,
                                        &expr.span,
                                    )?;
                                    self.check_expected_pte_not_contract(
                                        &inst,
                                        rec_name,
                                        field_name,
                                        pte_budget,
                                        &expr.span,
                                    )?;
                                    match self.peel_alias_portable_type_expr(
                                        &inst,
                                        false,
                                        0,
                                        pte_budget,
                                        &expr.span,
                                    )? {
                                        PortableTypeExpr::Record { fields, .. } => Some(fields),
                                        _ => None,
                                    }
                                }
                                None => None,
                            };
                        let mut out_fs = Vec::with_capacity(fs.len());
                        for (k, v) in fs {
                            self.charge_record_default_const_budget(
                                node_budget,
                                per_record_budget,
                                1usize.saturating_add(k.len() / 64),
                                rec_name,
                                field_name,
                                &v.span,
                            )?;
                            let child_pte = payload_fields
                                .as_ref()
                                .and_then(|pfs| pfs.iter().find(|(fk, _)| fk == k))
                                .map(|(_, fte)| fte);
                            let lowered = self.lower_record_default_to_portable_const(
                                v,
                                child_pte,
                                float_decimal_spans,
                                rec_name,
                                field_name,
                                depth + 1,
                                node_budget,
                                per_record_budget,
                                pte_budget,
                            )?;
                            out_fs.push((k.clone(), lowered));
                        }
                        return Ok(PortableConst::StructVariant(inner_name.clone(), out_fs));
                    }
                }
                Err(Syntax::error(
                    &format!(
                        "Unknown record `{}` inside default value of field `{}` in record `{}`",
                        inner_name, field_name, rec_name
                    ),
                    &expr.span,
                ))
            }
            SST::Base(Base::NominalRecordDefaults(inner_name, fs)) => {
                let fields_cost = match self.scopes.type_defs.get(inner_name) {
                    Some(TypeDef::Record(rdef)) => {
                        if rdef.is_opaque || rdef.sealed {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct opaque record `{}` inside default value of field `{}` in record `{}`",
                                    inner_name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        if rdef.contract.is_some() {
                            return Err(Syntax::error(
                                &format!(
                                    "Cannot construct record `{}` with a `where` contract inside default value of field `{}` in record `{}`",
                                    inner_name, field_name, rec_name
                                ),
                                &expr.span,
                            ));
                        }
                        super::cost::record_fields_cost_capped(
                            &rdef.fields,
                            (*pte_budget).saturating_add(1),
                        )
                    }
                    _ => {
                        return Err(Syntax::error(
                            &format!(
                                "Unknown record `{}` inside default value of field `{}` in record `{}`",
                                inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    }
                };
                self.charge_record_default_pte_budget(pte_budget, fields_cost, &expr.span)?;
                let (rdef_fields, rdef_defaults) = match self.scopes.type_defs.get(inner_name) {
                    Some(TypeDef::Record(rdef)) => (rdef.fields.clone(), Arc::clone(&rdef.defaults)),
                    _ => unreachable!(),
                };
                self.charge_record_default_const_budget(
                    node_budget,
                    per_record_budget,
                    inner_name.len() / 64,
                    rec_name,
                    field_name,
                    &expr.span,
                )?;
                let type_args = match resolved_pte.as_ref() {
                    Some(PortableTypeExpr::Named(_, args)) => args.as_slice(),
                    _ => &[],
                };
                let exp_rec_fields = match resolved_pte.as_ref() {
                    Some(PortableTypeExpr::Record { fields, .. }) => Some(fields.as_slice()),
                    _ => None,
                };
                let mut seen: HashSet<&str> = HashSet::new();
                let mut out_fs =
                    Vec::with_capacity(rdef_fields.len().min((*node_budget).min(*per_record_budget)));
                for (k, v) in fs {
                    seen.insert(k.as_str());
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        1usize.saturating_add(k.len() / 64),
                        rec_name,
                        field_name,
                        &v.span,
                    )?;
                    let child_pte = match rdef_fields.iter().find(|(fk, _)| fk == k) {
                        Some((_, fte)) => Some(self.subst_portable_type_expr(
                            fte,
                            type_args,
                            0,
                            pte_budget,
                            &v.span,
                        )?),
                        None => None,
                    };
                    let lowered = self.lower_record_default_to_portable_const(
                        v,
                        child_pte.as_ref(),
                        float_decimal_spans,
                        rec_name,
                        field_name,
                        depth + 1,
                        node_budget,
                        per_record_budget,
                        pte_budget,
                    )?;
                    if let Some((_, exp_ft)) =
                        exp_rec_fields.and_then(|efs| efs.iter().find(|(ek, _)| ek == k))
                    {
                        self.validate_portable_const_against_expected_pte(
                            &lowered,
                            exp_ft,
                            rec_name,
                            field_name,
                            depth + 1,
                            pte_budget,
                            &v.span,
                        )?;
                    }
                    out_fs.push((k.clone(), lowered));
                }
                for (fname, fte) in &rdef_fields {
                    if seen.contains(fname.as_str()) {
                        continue;
                    }
                    let Some(def_const) = rdef_defaults.get(fname) else {
                        return Err(Syntax::error(
                            &format!(
                                "Missing required field `{}` in nested record `{}` inside default value of field `{}` in record `{}`",
                                fname, inner_name, field_name, rec_name
                            ),
                            &expr.span,
                        ));
                    };
                    let sub_depth = def_const.max_depth_capped(MAX_RECORD_DEFAULT_DEPTH);
                    if depth.saturating_add(1).saturating_add(sub_depth) > MAX_RECORD_DEFAULT_DEPTH
                    {
                        return Err(Syntax::error(
                            &format!(
                                "Default value of field `{}` in record `{}` exceeded maximum nesting depth ({})",
                                field_name, rec_name, MAX_RECORD_DEFAULT_DEPTH
                            ),
                            &expr.span,
                        ));
                    }
                    let key_cost = 1usize.saturating_add(fname.len() / 64);
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        key_cost,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    let limit = (*node_budget)
                        .min(*per_record_budget)
                        .min(self.limits.record_default_const_budget)
                        .min(super::MAX_UNIFY_STEPS.saturating_sub(self.limits.unify_steps));
                    let sub_cost = def_const.cost_capped(limit.saturating_add(1));
                    self.charge_record_default_const_budget(
                        node_budget,
                        per_record_budget,
                        sub_cost,
                        rec_name,
                        field_name,
                        &expr.span,
                    )?;
                    if !type_args.is_empty() {
                        let inst_ft = self.subst_portable_type_expr(
                            fte,
                            type_args,
                            0,
                            pte_budget,
                            &expr.span,
                        )?;
                        self.validate_portable_const_against_expected_pte(
                            def_const,
                            &inst_ft,
                            rec_name,
                            field_name,
                            depth + 1,
                            pte_budget,
                            &expr.span,
                        )?;
                    }
                    if let Some((_, exp_ft)) =
                        exp_rec_fields.and_then(|efs| efs.iter().find(|(ek, _)| ek == fname))
                    {
                        self.validate_portable_const_against_expected_pte(
                            def_const,
                            exp_ft,
                            rec_name,
                            field_name,
                            depth + 1,
                            pte_budget,
                            &expr.span,
                        )?;
                    }
                    out_fs.push((fname.clone(), (**def_const).clone()));
                }
                Ok(PortableConst::NominalRecord(inner_name.clone(), out_fs))
            }
            _ => Err(Syntax::error(
                &format!(
                    "Non-constant expression in default value of field `{}` in record `{}`",
                    field_name, rec_name
                ),
                &expr.span,
            )),
        }
    }

    /// Validates, type-checks (against skolemized generic parameters under
    /// `EffectRow::Empty`), and lowers every Variant A constant field default
    /// declared on `td`, recording the resulting `Arc`-shared `PortableConst`
    /// map on both `type_defs` and `canonical_type_defs`.
    #[inline(never)]
    pub(super) fn validate_and_lower_record_defaults<'a>(
        &mut self,
        td: &'a TypeDecl<Spanned<SST>, UniqueSymbol>,
        qname: &str,
        pending_block_records: Option<&PendingBlockRecordDecls<'a>>,
        precheck_depth: usize,
        span: &Span,
    ) -> Result<(), Syntax> {
        let TypeDeclBody::Record { defaults, .. } = &td.body else {
            return Ok(());
        };
        if defaults.is_empty() {
            return Ok(());
        }
        if let Some(TypeDef::Record(existing)) = self.scopes.canonical_type_defs.get(qname) {
            if !existing.defaults.is_empty() {
                let shared = Arc::clone(&existing.defaults);
                if let Some(TypeDef::Record(local_rec)) = self.scopes.type_defs.get_mut(&td.name) {
                    if local_rec.qualified_name == qname && local_rec.defaults.is_empty() {
                        local_rec.defaults = shared;
                    }
                }
                return Ok(());
            }
        }
        if self.scopes.visiting_record_defaults.contains(qname) {
            return Err(Syntax::error(
                &format!(
                    "Cyclic record field default involving record `{}`",
                    td.name
                ),
                span,
            ));
        }
        if precheck_depth >= MAX_RECORD_DEFAULT_DEPTH
            || self.scopes.visiting_record_defaults.len() >= MAX_RECORD_DEFAULT_DEPTH
        {
            return Err(Syntax::error(
                &format!(
                    "Record field default dependency chain involving `{}` exceeded maximum nesting depth ({})",
                    td.name, MAX_RECORD_DEFAULT_DEPTH
                ),
                span,
            ));
        }
        self.scopes.visiting_record_defaults.insert(qname.to_string());

        let res: Result<BTreeMap<String, Arc<PortableConst>>, Syntax> = (|| {
            let mut pte_budget = 4096usize;
            let fields_cost = match self
                .scopes
                .canonical_type_defs
                .get(qname)
                .or_else(|| self.scopes.type_defs.get(&td.name))
            {
                Some(TypeDef::Record(rdef)) => Some(super::cost::record_fields_cost_capped(
                    &rdef.fields,
                    pte_budget.saturating_add(1),
                )),
                _ => None,
            };
            let field_ptes: Vec<(String, PortableTypeExpr)> = if let Some(cost) = fields_cost {
                self.charge_record_default_pte_budget(&mut pte_budget, cost, span)?;
                match self
                    .scopes
                    .canonical_type_defs
                    .get(qname)
                    .or_else(|| self.scopes.type_defs.get(&td.name))
                {
                    Some(TypeDef::Record(rdef)) => rdef.fields.clone(),
                    _ => Vec::new(),
                }
            } else {
                Vec::new()
            };
            let mut per_record_budget = super::MAX_RECORD_DEFAULT_PER_RECORD_COST;
            let mut lowered_defaults: BTreeMap<String, Arc<PortableConst>> = BTreeMap::new();
            for (field_name, default_expr) in defaults {
                let Some((_, field_pte)) = field_ptes.iter().find(|(k, _)| k == field_name) else {
                    return Err(Syntax::error(
                        &format!(
                            "Unknown defaulted field `{}` in record `{}`",
                            field_name, td.name
                        ),
                        &default_expr.span,
                    ));
                };

                let mut precheck_budget = MAX_RECORD_DEFAULT_NODES.saturating_mul(4);
                self.precheck_record_default_expr(
                    default_expr,
                    &td.name,
                    field_name,
                    pending_block_records,
                    precheck_depth + 1,
                    &mut precheck_budget,
                    &mut pte_budget,
                )?;
                self.check_expected_pte_not_contract(
                    field_pte,
                    &td.name,
                    field_name,
                    &mut pte_budget,
                    &default_expr.span,
                )?;

                let sites_snap = self.take_trait_plan_sites();
                let dec_start = self.trackers.decimal_lit_vars.len();
                let field_sites_start = self.trackers.field_access_sites.len();
                let outer_level = self.arena.level;
                self.arena.level += 1;
                let wanted_depth_before = self.traits.wanted_stack.len();
                let decl_mark = self.push_decl_scope();
                self.push_effect_scope();
                self.push_wanted_frame();

                let check_res: Result<HashSet<SpanKey>, Syntax> = (|| {
                    let mut skolem_args = Vec::with_capacity(td.params.len());
                    for idx in 0..td.params.len() {
                        skolem_args.push(self.fresh_skolem(&format!("c{}", idx)));
                    }
                    let expected_fty = self.resolve_portable_type_expr(
                        field_pte,
                        &skolem_args,
                        None,
                        &default_expr.span,
                    )?;
                    self.check_expr(default_expr, &expected_fty, &EffectRow::Empty)?;
                    let (wanted, smartmatches, tuple_indices) = self.pop_wanted_frame();
                    if !wanted.is_empty() || !smartmatches.is_empty() || !tuple_indices.is_empty() {
                        return Err(Syntax::error(
                            &format!(
                                "Default value of field `{}` in record `{}` cannot require trait constraints or deferred resolution",
                                field_name, td.name
                            ),
                            &default_expr.span,
                        ));
                    }
                    let mut float_spans = HashSet::new();
                    for &(sk, var) in &self.trackers.decimal_lit_vars[dec_start..] {
                        if matches!(self.prune_ty(&Ty::Var(var)), Ty::Float) {
                            float_spans.insert(sk);
                        }
                    }
                    Ok(float_spans)
                })();

                while self.traits.wanted_stack.len() > wanted_depth_before {
                    self.pop_wanted_frame();
                }
                let _ = self.pop_effect_scope();
                let _ = self.pop_decl_scope(decl_mark, false, None);
                self.arena.level = outer_level;
                self.trackers.decimal_lit_vars.truncate(dec_start);
                self.trackers.field_access_sites.truncate(field_sites_start);
                self.restore_trait_plan_sites(sites_snap);

                let float_spans = check_res?;
                let mut node_budget = MAX_RECORD_DEFAULT_NODES;
                self.charge_record_default_const_budget(
                    &mut node_budget,
                    &mut per_record_budget,
                    field_name.len() / 64,
                    &td.name,
                    field_name,
                    &default_expr.span,
                )?;
                let portable_const = self.lower_record_default_to_portable_const(
                    default_expr,
                    Some(field_pte),
                    &float_spans,
                    &td.name,
                    field_name,
                    0,
                    &mut node_budget,
                    &mut per_record_budget,
                    &mut pte_budget,
                )?;
                lowered_defaults.insert(field_name.clone(), Arc::new(portable_const));
            }
            Ok(lowered_defaults)
        })();

        self.scopes.visiting_record_defaults.remove(qname);
        let lowered_defaults = Arc::new(res?);

        if let Some(TypeDef::Record(cdef)) = self.scopes.canonical_type_defs.get_mut(qname) {
            cdef.defaults = Arc::clone(&lowered_defaults);
        }
        if let Some(TypeDef::Record(ldef)) = self.scopes.type_defs.get_mut(&td.name) {
            if ldef.qualified_name == qname {
                ldef.defaults = lowered_defaults;
            }
        }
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
            Some(tdef @ TypeDef::Record(def)) => {
                if def.is_opaque && def.sealed {
                    return Err(Syntax::error(
                        &format!(
                            "Cannot construct, update, or destructure sealed opaque record `{}` outside its defining module",
                            name
                        ),
                        span,
                    ));
                }
                Self::record_session_dep_lookup_on(
                    &mut self.scopes.session_dep_capture_stack,
                    name,
                    tdef,
                );
                if !def.qualified_name.is_empty() {
                    Self::record_session_canonical_dep_lookup_on(
                        &mut self.scopes.session_dep_capture_stack,
                        tdef,
                    );
                }
                def.clone()
            }
            _ => {
                if self.is_struct_variant_ctor(name) {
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
            Some((access, _)) => vec![ContractCheck {
                name: rec.name,
                qualified_name: rec.qualified_name,
                access,
                scalar_kind: None,
            }],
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
    ) -> Result<(BTreeMap<String, Ty>, Ty, Ty, Vec<ContractCheck>, bool), Syntax> {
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
            if adt.sealed {
                let kind = if adt.is_opaque { "opaque" } else { "private" };
                return Err(Syntax::error(
                    &format!(
                        "Cannot construct or pattern-match {} type `{}` outside its defining module",
                        kind, adt.name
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

    /// Looks up the canonical qualified name of an in-scope nominal `record`
    /// in O(1) with zero allocation so Maranget exhaustiveness preserves
    /// nominal record identity (including aliased imports) without copying all
    /// declared records per match.
    pub(super) fn nominal_record_qname(&self, name: &str) -> Option<&str> {
        match self.scopes.type_defs.get(name) {
            Some(TypeDef::Record(rdef)) => Some(rdef.qualified_name.as_str()),
            _ => None,
        }
    }

    /// Returns `true` when `name` refers to an ADT variant constructor (not a
    /// `record` declaration) in the active lexical scope.
    pub(super) fn is_struct_variant_ctor(&self, name: &str) -> bool {
        if matches!(self.scopes.type_defs.get(name), Some(TypeDef::Record(_))) {
            return false;
        }
        self.scopes.ctor_to_adt.get(name).is_some_and(|adt_name| {
            matches!(
                self.scopes.type_defs.get(adt_name),
                Some(TypeDef::Adt(def)) if def.constructors.contains_key(name)
            )
        })
    }

    /// Builds a zero-allocation [`crate::compiler::exhaust::ExhaustLookup`]
    /// adapter borrowing `self` for Maranget pattern lowering and ADT
    /// constructor resolution.
    pub(super) fn exhaust_lookup(&mut self) -> UnifierExhaustLookup<'_> {
        UnifierExhaustLookup {
            unifier: self,
            budget_hit: false,
        }
    }

    /// Instantiates a declared ADT constructor with fresh type parameters,
    /// returning `Some((payload_ty, adt_ty, is_nullary))` or `None` if `tag` is
    /// an unbound open nominal label. Rejects sealed `opaque type` constructors
    /// outside their defining module and pre-checks total clone/resolution cost
    /// against `resolve_type_budget` before cloning or allocating constructor
    /// payloads, debiting header cost once while letting
    /// `resolve_portable_type_expr` debit payload resolution cost once.
    pub(super) fn instantiate_adt_ctor(
        &mut self,
        tag: &str,
        span: &Span,
    ) -> Result<Option<(Ty, Ty, bool)>, Syntax> {
        let (debit_cost, param_count, qualified_name, payload_opt) = {
            let Some(adt_name) = self.scopes.ctor_to_adt.get(tag) else {
                return Ok(None);
            };
            let Some(tdef @ TypeDef::Adt(def)) = self.scopes.type_defs.get(adt_name) else {
                return Ok(None);
            };
            let Some(payload_slot) = def.constructors.get(tag) else {
                return Ok(None);
            };
            if def.sealed {
                let kind = if def.is_opaque { "opaque" } else { "private" };
                return Err(Syntax::error(
                    &format!(
                        "Cannot construct or pattern-match {} type `{}` outside its defining module",
                        kind, def.name
                    ),
                    span,
                ));
            }
            Self::record_session_dep_lookup_on(
                &mut self.scopes.session_dep_capture_stack,
                adt_name,
                tdef,
            );
            Self::record_session_ctor_dep_lookup_on(
                &mut self.scopes.session_dep_capture_stack,
                tag,
                tdef,
            );
            let budget = self.limits.resolve_type_budget;
            let cap = budget.saturating_add(1);
            let payload_ref = payload_slot.as_ref();
            let header_cost = super::cost::str_cost(&def.qualified_name)
                .saturating_sub(1)
                .saturating_add(def.param_count)
                .saturating_add(usize::from(payload_ref.is_none()));
            let payload_cost = match payload_ref {
                Some(te) => super::cost::portable_type_expr_cost_capped(
                    te,
                    cap.saturating_sub(header_cost),
                ),
                None => 0,
            };
            let total_needed = header_cost.saturating_add(payload_cost);
            if total_needed > budget {
                (total_needed, 0, String::new(), None)
            } else {
                (
                    header_cost,
                    def.param_count,
                    def.qualified_name.clone(),
                    payload_ref.cloned(),
                )
            }
        };
        if debit_cost > 0 {
            Self::debit_resolve_type_budget(
                &mut self.limits.resolve_type_budget,
                debit_cost,
                span,
            )?;
        }
        let mut param_tys = Vec::with_capacity(param_count);
        for _ in 0..param_count {
            param_tys.push(self.fresh_ty_var(VarKind::Any));
        }
        let is_nullary = payload_opt.is_none();
        let payload_ty = match payload_opt {
            Some(te) => self.resolve_portable_type_expr(&te, &param_tys, None, span)?,
            None => Ty::Unit,
        };
        Ok(Some((
            payload_ty,
            Ty::Named(qualified_name, param_tys),
            is_nullary,
        )))
    }

    /// Resolves ADT constructors or nominal record fields for pattern
    /// exhaustiveness and dead-arm checking, returning `(info, budget_exhausted)`.
    /// Sealed ADTs (opaque or private) and sealed opaque records return `(None, false)`
    /// so external callers cannot pattern-match on them or observe unimportable private
    /// constructors in exhaustiveness witnesses, while budget exhaustion returns
    /// `(None, true)` BEFORE cloning large declarations.
    pub(super) fn resolve_adt_ctors_for_exhaust_checked(
        &mut self,
        type_name: &str,
        type_args: &[Ty],
    ) -> (Option<crate::compiler::exhaust::ExhaustTypeInfo>, bool) {
        let budget = self.limits.resolve_type_budget;
        if budget == 0 {
            return (None, true);
        }
        let dummy_span = Span::point(&crate::common::Source::source(""), 0);
        enum ExhaustTarget {
            Adt(Vec<(String, Option<PortableTypeExpr>)>),
            Record(Vec<(String, PortableTypeExpr)>),
        }
        let mut budget_hit = false;
        let (extracted, canon_dep) = {
            let Some(def) = self.lookup_canonical_type_def(type_name) else {
                return (None, false);
            };
            let cost = Self::type_def_clone_cost_capped(def, budget.saturating_add(1));
            let capture = !self.scopes.session_dep_capture_stack.is_empty();
            match def {
                TypeDef::Adt(adt) => {
                    let is_sealed = adt.sealed;
                    let canon_dep = (capture
                        && adt
                            .qualified_name
                            .contains(crate::common::NOMINAL_PROVENANCE_SEP))
                    .then(|| (adt.qualified_name.clone(), super::type_def_is_sealed(def)));
                    let res = if is_sealed || adt.param_count != type_args.len() {
                        None
                    } else if cost > budget {
                        budget_hit = true;
                        None
                    } else {
                        let mut ctors = Vec::with_capacity(adt.ctor_order.len());
                        for ctor_name in &adt.ctor_order {
                            let payload_opt = adt.constructors.get(ctor_name).cloned().flatten();
                            ctors.push((ctor_name.clone(), payload_opt));
                        }
                        Some((cost, ExhaustTarget::Adt(ctors)))
                    };
                    (res, canon_dep)
                }
                TypeDef::Record(rec) => {
                    let is_sealed = rec.is_opaque && rec.sealed;
                    let canon_dep = (capture
                        && rec
                            .qualified_name
                            .contains(crate::common::NOMINAL_PROVENANCE_SEP))
                    .then(|| (rec.qualified_name.clone(), is_sealed));
                    let res = if is_sealed || rec.param_count != type_args.len() {
                        None
                    } else if cost > budget {
                        budget_hit = true;
                        None
                    } else {
                        Some((cost, ExhaustTarget::Record(rec.fields.clone())))
                    };
                    (res, canon_dep)
                }
                _ => (None, None),
            }
        };
        if let Some((qname, is_sealed)) = canon_dep {
            Self::record_session_canonical_dep_qname_on(
                &mut self.scopes.session_dep_capture_stack,
                &qname,
                is_sealed,
            );
        }
        if budget_hit {
            self.limits.resolve_type_budget = 0;
            return (None, true);
        }
        let Some((clone_cost, target)) = extracted else {
            return (None, false);
        };
        if Self::debit_resolve_type_budget(
            &mut self.limits.resolve_type_budget,
            clone_cost,
            &dummy_span,
        )
        .is_err()
        {
            return (None, true);
        }
        match target {
            ExhaustTarget::Adt(ctors) => {
                let mut out = Vec::with_capacity(ctors.len());
                for (ctor_name, payload_opt) in ctors {
                    let is_nullary = payload_opt.is_none();
                    let payload_ty = match payload_opt {
                        Some(te) => match self
                            .resolve_portable_type_expr(&te, type_args, None, &dummy_span)
                        {
                            Ok(t) => self.prune_ty(&t),
                            Err(_) => return (None, self.limits.resolve_type_budget == 0),
                        },
                        None => Ty::Unit,
                    };
                    out.push((ctor_name, payload_ty, is_nullary));
                }
                (Some(crate::compiler::exhaust::ExhaustTypeInfo::Adt(out)), false)
            }
            ExhaustTarget::Record(rec_fields) => {
                let mut fields = BTreeMap::new();
                for (fname, fte) in &rec_fields {
                    let fty = match self
                        .resolve_portable_type_expr(fte, type_args, None, &dummy_span)
                    {
                        Ok(t) => self.prune_ty(&t),
                        Err(_) => return (None, self.limits.resolve_type_budget == 0),
                    };
                    fields.insert(fname.clone(), fty);
                }
                (
                    Some(crate::compiler::exhaust::ExhaustTypeInfo::Record(fields)),
                    false,
                )
            }
        }
    }

    const MAX_NON_EXP_STEPS: usize = 8192;

    /// Syntactic Value Restriction check: returns `true` if evaluating `sst`
    /// cannot allocate mutable cells, fresh generative effects, raise algebraic
    /// effects, trigger `where` boundary contracts, or fail a refutable pattern.
    /// Metered by a bounded step budget and aware of locally declared or
    /// imported types inside `Base::Block` and `ScopedModule` for pre-inference
    /// calls.
    pub(super) fn is_non_expansive(&self, sst: &Spanned<SST>) -> bool {
        let mut budget: usize = Self::MAX_NON_EXP_STEPS;
        let mut local_env = NonExpLocalEnv::default();
        self.is_non_expansive_inner(sst, &mut local_env, 0, &mut budget)
    }

    /// Syntactic Value Restriction check for a standalone assignment pattern
    /// against the current scope's `type_defs` and `ctor_to_adt` tables, metered
    /// by `MAX_NON_EXP_STEPS`.
    pub(super) fn is_pattern_non_expansive(&self, pat: &Pattern<UniqueSymbol>) -> bool {
        let mut budget: usize = Self::MAX_NON_EXP_STEPS;
        let local_env = NonExpLocalEnv::default();
        self.pattern_is_non_expansive(pat, &local_env, 0, &mut budget)
    }

    fn apply_non_exp_type_use<'a>(
        &'a self,
        tu: &'a (Spanned<SST>, Vec<(String, String)>),
        seen_block_decls: Option<&HashSet<&'a str>>,
        seen_block_ctors: Option<&HashSet<&'a str>>,
        env: &mut NonExpLocalEnv<'a>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        let (mod_expr, items) = tu;
        if !self.is_non_expansive_inner(mod_expr, env, depth + 1, budget) {
            return false;
        }
        let exports_opt = self.lookup_module_exports(mod_expr);
        let had_prior_env = !env.decls.is_empty()
            || !env.ctors.is_empty()
            || env.has_unknown_wildcard
            || env.has_unknown_ctors;
        for (orig, alias) in items {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            if orig == "*" {
                if let Some(exports) = exports_opt {
                    for (tname, (tdef, _)) in &exports.traits.types {
                        if *budget == 0 {
                            return false;
                        }
                        *budget -= 1;
                        let is_shadow = seen_block_decls
                            .is_some_and(|s| s.contains(tname.as_str()))
                            || env.decls.contains_key(tname.as_str());
                        let entry = if is_shadow {
                            env.has_shadowed_type = true;
                            NonExpDecl::Unknown
                        } else {
                            if env.has_unknown_wildcard
                                || (had_prior_env
                                    && self.scopes.type_defs.contains_key(tname.as_str()))
                            {
                                env.has_shadowed_type = true;
                            }
                            NonExpDecl::Imported(tdef)
                        };
                        env.decls.insert(tname.as_str(), entry);
                        if let TypeDef::Adt(adt) = tdef {
                            if !adt.sealed {
                                if adt.constructors.len() > *budget {
                                    *budget = 0;
                                    return false;
                                }
                                *budget -= adt.constructors.len();
                                let is_single = adt.constructors.len() == 1;
                                for (cname, payload) in &adt.constructors {
                                    let is_ctor_shadow = seen_block_ctors
                                        .is_some_and(|s| s.contains(cname.as_str()))
                                        || env.ctors.contains_key(cname.as_str());
                                    let ctor_entry = if is_ctor_shadow {
                                        env.has_shadowed_ctor = true;
                                        NonExpCtor::Unknown
                                    } else {
                                        if env.has_unknown_wildcard
                                            || env.has_unknown_ctors
                                            || (had_prior_env
                                                && self
                                                    .scopes
                                                    .ctor_to_adt
                                                    .contains_key(cname.as_str()))
                                        {
                                            env.has_shadowed_ctor = true;
                                        }
                                        NonExpCtor::Imported {
                                            payload: payload.as_ref(),
                                            single_variant: is_single,
                                        }
                                    };
                                    env.ctors.insert(cname.as_str(), ctor_entry);
                                }
                            }
                        }
                    }
                } else {
                    env.has_shadowed_type = true;
                    env.has_shadowed_ctor = true;
                    env.decls.clear();
                    env.ctors.clear();
                    env.has_unknown_wildcard = true;
                }
            } else if let Some(exports) = exports_opt {
                if let Some((tdef, _)) = exports.traits.types.get(orig) {
                    let is_shadow = seen_block_decls.is_some_and(|s| s.contains(alias.as_str()))
                        || env.decls.contains_key(alias.as_str());
                    let entry = if is_shadow {
                        env.has_shadowed_type = true;
                        NonExpDecl::Unknown
                    } else {
                        if env.has_unknown_wildcard
                            || (had_prior_env && self.scopes.type_defs.contains_key(alias.as_str()))
                        {
                            env.has_shadowed_type = true;
                        }
                        NonExpDecl::Imported(tdef)
                    };
                    env.decls.insert(alias.as_str(), entry);
                    if let TypeDef::Adt(adt) = tdef {
                        if !adt.sealed {
                            if adt.constructors.len() > *budget {
                                *budget = 0;
                                return false;
                            }
                            *budget -= adt.constructors.len();
                            let is_single = adt.constructors.len() == 1;
                            for (cname, payload) in &adt.constructors {
                                let is_ctor_shadow = seen_block_ctors
                                    .is_some_and(|s| s.contains(cname.as_str()))
                                    || env.ctors.contains_key(cname.as_str());
                                let ctor_entry = if is_ctor_shadow {
                                    env.has_shadowed_ctor = true;
                                    NonExpCtor::Unknown
                                } else {
                                    if env.has_unknown_wildcard
                                        || env.has_unknown_ctors
                                        || (had_prior_env
                                            && self.scopes.ctor_to_adt.contains_key(cname.as_str()))
                                    {
                                        env.has_shadowed_ctor = true;
                                    }
                                    NonExpCtor::Imported {
                                        payload: payload.as_ref(),
                                        single_variant: is_single,
                                    }
                                };
                                env.ctors.insert(cname.as_str(), ctor_entry);
                            }
                        }
                    }
                }
            } else {
                if seen_block_decls.is_some_and(|s| s.contains(alias.as_str()))
                    || env.decls.contains_key(alias.as_str())
                    || env.has_unknown_wildcard
                    || (had_prior_env && self.scopes.type_defs.contains_key(alias.as_str()))
                {
                    env.has_shadowed_type = true;
                }
                env.decls.insert(alias.as_str(), NonExpDecl::Unknown);
                env.has_shadowed_ctor = true;
                env.ctors.clear();
                env.has_unknown_ctors = true;
            }
        }
        true
    }

    fn is_type_decl_predicate_non_expansive<'a>(
        &'a self,
        td: &'a TypeDecl<Spanned<SST>, UniqueSymbol>,
        local_env: &NonExpLocalEnv<'a>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        match &td.body {
            TypeDeclBody::Contract { predicate, .. } => {
                let clone_cost = local_env
                    .decls
                    .len()
                    .saturating_add(local_env.ctors.len());
                if clone_cost > *budget {
                    *budget = 0;
                    return false;
                }
                *budget -= clone_cost;
                let mut sub_env = local_env.clone();
                self.is_non_expansive_inner(predicate, &mut sub_env, depth + 1, budget)
            }
            TypeDeclBody::Record {
                contract: Some(c), ..
            } => {
                let clone_cost = local_env
                    .decls
                    .len()
                    .saturating_add(local_env.ctors.len());
                if clone_cost > *budget {
                    *budget = 0;
                    return false;
                }
                *budget -= clone_cost;
                let mut sub_env = local_env.clone();
                self.is_non_expansive_inner(&c.predicate, &mut sub_env, depth + 1, budget)
            }
            _ => true,
        }
    }

    fn is_non_expansive_inner<'a>(
        &'a self,
        sst: &'a Spanned<SST>,
        local_env: &mut NonExpLocalEnv<'a>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH || *budget == 0 {
            return false;
        }
        *budget -= 1;
        match &sst.item {
            SST::ScopedLambda(_) => true,
            SST::ScopedModule(sm) => {
                let clone_cost = local_env
                    .decls
                    .len()
                    .saturating_add(local_env.ctors.len());
                if clone_cost > *budget {
                    *budget = 0;
                    return false;
                }
                *budget -= clone_cost;
                let mut mod_env = local_env.clone();
                if !self.is_non_expansive_inner(&sm.body, &mut mod_env, depth + 1, budget) {
                    return false;
                }
                // Non-`@pub` inline modules (and nested non-`@pub` submodules
                // rebound via `rebind_module_contracts_recursive`) can expose
                // newly declared types (and constructors) into the enclosing
                // scope's `type_defs`/`ctor_to_adt`; propagate them fail-closed
                // as `Unknown` so later expressions cannot resolve stale outer
                // constructors or types.
                let prop_cost = mod_env.decls.len().saturating_add(mod_env.ctors.len());
                if prop_cost > *budget {
                    *budget = 0;
                    return false;
                }
                *budget -= prop_cost;
                for &name in mod_env.decls.keys() {
                    if !local_env.decls.contains_key(name) {
                        if local_env.ctors.contains_key(name)
                            || local_env.has_unknown_wildcard
                            || local_env.has_unknown_ctors
                            || self.scopes.ctor_to_adt.contains_key(name)
                        {
                            local_env.has_shadowed_type = true;
                        }
                        local_env.decls.insert(name, NonExpDecl::Unknown);
                    }
                }
                if mod_env.has_unknown_wildcard {
                    local_env.has_unknown_wildcard = true;
                    local_env.has_shadowed_type = true;
                    local_env.has_shadowed_ctor = true;
                    local_env.decls.clear();
                    local_env.ctors.clear();
                }
                if sm.type_exports.is_none() {
                    for &cname in mod_env.ctors.keys() {
                        if !local_env.ctors.contains_key(cname) {
                            if local_env.decls.contains_key(cname)
                                || local_env.has_unknown_wildcard
                                || self.scopes.type_defs.contains_key(cname)
                            {
                                local_env.has_shadowed_ctor = true;
                            }
                            local_env.ctors.insert(cname, NonExpCtor::Unknown);
                        }
                    }
                    if mod_env.has_unknown_ctors {
                        local_env.has_unknown_ctors = true;
                        local_env.has_shadowed_ctor = true;
                        local_env.ctors.clear();
                    }
                }
                true
            }
            SST::ScopedHandle(_) | SST::ScopedRestart(_) | SST::ScopedDefer(_) => false,
            SST::Base(base) => match base {
                Base::Lit(_)
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::EffectAlias(_, _)
                | Base::Builtin(_)
                | Base::Trait(_)
                | Base::Pub(_) => true,
                Base::TypeUse(tu) => {
                    self.apply_non_exp_type_use(tu.as_ref(), None, None, local_env, depth, budget)
                }
                Base::Effect(_, _) | Base::DeclareMut(_, _) | Base::MutAssign(_, _) => false,
                Base::Impl(decl) => decl.methods.iter().all(|(_, _, e)| {
                    let clone_cost = local_env
                        .decls
                        .len()
                        .saturating_add(local_env.ctors.len());
                    if clone_cost > *budget {
                        *budget = 0;
                        return false;
                    }
                    *budget -= clone_cost;
                    let mut sub_env = local_env.clone();
                    self.is_non_expansive_inner(e, &mut sub_env, depth + 1, budget)
                }),
                Base::TypeDecl(td) => {
                    if !self.is_type_decl_predicate_non_expansive(td, local_env, depth, budget) {
                        return false;
                    }
                    if local_env.decls.contains_key(td.name.as_str())
                        || local_env.has_unknown_wildcard
                        || self.scopes.type_defs.contains_key(td.name.as_str())
                        || self
                            .scopes
                            .canonical_type_defs
                            .contains_key(td.name.as_str())
                        || local_env.ctors.contains_key(td.name.as_str())
                        || local_env.has_unknown_ctors
                        || self.scopes.ctor_to_adt.contains_key(td.name.as_str())
                    {
                        local_env.has_shadowed_type = true;
                    }
                    local_env
                        .decls
                        .insert(td.name.as_str(), NonExpDecl::Unknown);
                    if let TypeDeclBody::Adt(variants) = &td.body {
                        if variants.len() > *budget {
                            *budget = 0;
                            return false;
                        }
                        *budget -= variants.len();
                        for v in variants {
                            if local_env.ctors.contains_key(v.name.as_str())
                                || local_env.has_unknown_wildcard
                                || local_env.has_unknown_ctors
                                || self.scopes.ctor_to_adt.contains_key(v.name.as_str())
                                || local_env.decls.contains_key(v.name.as_str())
                                || self.scopes.type_defs.contains_key(v.name.as_str())
                            {
                                local_env.has_shadowed_ctor = true;
                            }
                            local_env
                                .ctors
                                .insert(v.name.as_str(), NonExpCtor::Unknown);
                        }
                    }
                    true
                }
                Base::TypeAscribe(e, ty_expr) => {
                    !self.type_expr_may_have_contract(&ty_expr.item, local_env, 0, budget)
                        && self.is_non_expansive_inner(e, local_env, depth + 1, budget)
                }
                Base::Tuple(xs) | Base::List(xs) => xs
                    .iter()
                    .all(|x| self.is_non_expansive_inner(x, local_env, depth + 1, budget)),
                Base::Record(fs) => fs
                    .iter()
                    .all(|(_, v)| self.is_non_expansive_inner(v, local_env, depth + 1, budget)),
                Base::NominalRecord(name, fs) | Base::NominalRecordDefaults(name, fs) => {
                    !self.nominal_record_may_have_contract(name, local_env, budget)
                        && fs.iter().all(|(_, v)| {
                            self.is_non_expansive_inner(v, local_env, depth + 1, budget)
                        })
                }
                Base::RecordUpdate(base_expr, fs) => {
                    self.is_non_expansive_inner(base_expr, local_env, depth + 1, budget)
                        && fs.iter().all(|(_, v)| {
                            self.is_non_expansive_inner(v, local_env, depth + 1, budget)
                        })
                }
                Base::NominalRecordUpdate(name, base_expr, fs) => {
                    !self.nominal_record_update_may_have_contract(name, local_env, budget)
                        && self.is_non_expansive_inner(base_expr, local_env, depth + 1, budget)
                        && fs.iter().all(|(_, v)| {
                            self.is_non_expansive_inner(v, local_env, depth + 1, budget)
                        })
                }
                Base::Call(f, a) => {
                    if let SST::Base(Base::Label(_, tag)) = &f.item {
                        !self.label_ctor_may_have_contract(tag, local_env, budget)
                            && self.is_non_expansive_inner(a, local_env, depth + 1, budget)
                    } else {
                        false
                    }
                }
                Base::Block(stmts) => {
                    // `Base::Block` shares the enclosing declaration scope (including
                    // lowered `[TypeUse, Assign]` `use` blocks and nested `do ... end`),
                    // so `TypeDecl` and `TypeUse` mutations apply directly to `local_env`.
                    let had_prior_env = !local_env.decls.is_empty()
                        || !local_env.ctors.is_empty()
                        || local_env.has_unknown_wildcard
                        || local_env.has_unknown_ctors;
                    let mut seen_block_decls: HashSet<&'a str> = HashSet::new();
                    let mut seen_block_ctors: HashSet<&'a str> = HashSet::new();
                    let mut dup_block_decls: HashSet<&'a str> = HashSet::new();
                    let mut dup_block_ctors: HashSet<&'a str> = HashSet::new();
                    // Pass-1 pre-scan mirrors `infer_block_pass1`: hoist `TypeDecl`s
                    // only, failing closed to `Unknown` on any duplicate or shadowed
                    // type or constructor name so later shadowing can never hide an
                    // earlier contract, alias target, or multi-variant ADT.
                    // For a multi-statement block, `check_expr_block` infers
                    // `stmts[..last]` before checking `stmts.last()`, so a trailing
                    // `TypeDecl` is hoisted under `infer_block_inner` but not under
                    // bidirectional checking: unconditionally record its type and
                    // constructor names as `Unknown` (and flag shadowing on any
                    // same- or cross-namespace collision) so earlier statements
                    // always fail closed rather than resolving stale outer or
                    // intervening `use` bindings.
                    for (idx, s) in stmts.iter().enumerate() {
                        if let SST::Base(Base::TypeDecl(td)) = &s.item {
                            if *budget == 0 {
                                return false;
                            }
                            *budget -= 1;
                            let is_trailing_stmt = idx + 1 == stmts.len() && stmts.len() > 1;
                            if is_trailing_stmt {
                                if seen_block_decls.contains(td.name.as_str())
                                    || local_env.decls.contains_key(td.name.as_str())
                                    || local_env.has_unknown_wildcard
                                    || self.scopes.type_defs.contains_key(td.name.as_str())
                                    || self
                                        .scopes
                                        .canonical_type_defs
                                        .contains_key(td.name.as_str())
                                    || seen_block_ctors.contains(td.name.as_str())
                                    || local_env.ctors.contains_key(td.name.as_str())
                                    || local_env.has_unknown_ctors
                                    || self.scopes.ctor_to_adt.contains_key(td.name.as_str())
                                {
                                    local_env.has_shadowed_type = true;
                                }
                                seen_block_decls.insert(td.name.as_str());
                                dup_block_decls.insert(td.name.as_str());
                                local_env
                                    .decls
                                    .insert(td.name.as_str(), NonExpDecl::Unknown);
                                if let TypeDeclBody::Adt(variants) = &td.body {
                                    if variants.len() > *budget {
                                        *budget = 0;
                                        return false;
                                    }
                                    *budget -= variants.len();
                                    for v in variants {
                                        if seen_block_ctors.contains(v.name.as_str())
                                            || local_env.ctors.contains_key(v.name.as_str())
                                            || local_env.has_unknown_wildcard
                                            || local_env.has_unknown_ctors
                                            || self.scopes.ctor_to_adt.contains_key(v.name.as_str())
                                            || seen_block_decls.contains(v.name.as_str())
                                            || local_env.decls.contains_key(v.name.as_str())
                                            || self.scopes.type_defs.contains_key(v.name.as_str())
                                        {
                                            local_env.has_shadowed_ctor = true;
                                        }
                                        seen_block_ctors.insert(v.name.as_str());
                                        dup_block_ctors.insert(v.name.as_str());
                                        local_env
                                            .ctors
                                            .insert(v.name.as_str(), NonExpCtor::Unknown);
                                    }
                                }
                                continue;
                            }
                            if !seen_block_decls.insert(td.name.as_str())
                                || local_env.decls.contains_key(td.name.as_str())
                            {
                                dup_block_decls.insert(td.name.as_str());
                                local_env.has_shadowed_type = true;
                                local_env
                                    .decls
                                    .insert(td.name.as_str(), NonExpDecl::Unknown);
                            } else {
                                if local_env.has_unknown_wildcard
                                    || (had_prior_env
                                        && self.scopes.type_defs.contains_key(td.name.as_str()))
                                {
                                    local_env.has_shadowed_type = true;
                                }
                                local_env
                                    .decls
                                    .insert(td.name.as_str(), NonExpDecl::Local(td));
                            }
                            if let TypeDeclBody::Adt(variants) = &td.body {
                                if variants.len() > *budget {
                                    *budget = 0;
                                    return false;
                                }
                                *budget -= variants.len();
                                let is_single = variants.len() == 1;
                                for v in variants {
                                    if !seen_block_ctors.insert(v.name.as_str())
                                        || local_env.ctors.contains_key(v.name.as_str())
                                    {
                                        dup_block_ctors.insert(v.name.as_str());
                                        local_env.has_shadowed_ctor = true;
                                        local_env
                                            .ctors
                                            .insert(v.name.as_str(), NonExpCtor::Unknown);
                                    } else {
                                        if local_env.has_unknown_wildcard
                                            || local_env.has_unknown_ctors
                                            || (had_prior_env
                                                && self
                                                    .scopes
                                                    .ctor_to_adt
                                                    .contains_key(v.name.as_str()))
                                        {
                                            local_env.has_shadowed_ctor = true;
                                        }
                                        local_env.ctors.insert(
                                            v.name.as_str(),
                                            NonExpCtor::Local {
                                                payload: v.payload.as_ref(),
                                                single_variant: is_single,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    // Pass-2 sequential walk: apply `TypeUse` and `TypeDecl` at their
                    // exact statement positions (mirroring Pass 2), propagating type
                    // environment changes from transparent nested `Base::Block`s
                    // (including lowered `use` blocks).
                    for s in stmts {
                        match &s.item {
                            SST::Base(Base::TypeUse(tu)) => {
                                if !self.apply_non_exp_type_use(
                                    tu.as_ref(),
                                    Some(&seen_block_decls),
                                    Some(&seen_block_ctors),
                                    local_env,
                                    depth,
                                    budget,
                                ) {
                                    return false;
                                }
                            }
                            SST::Base(Base::TypeDecl(td)) => {
                                if depth + 1 > super::MAX_TY_WALK_DEPTH || *budget == 0 {
                                    return false;
                                }
                                *budget -= 1;
                                if !self.is_type_decl_predicate_non_expansive(
                                    td,
                                    local_env,
                                    depth + 1,
                                    budget,
                                ) {
                                    return false;
                                }
                                let td_ref: &TypeDecl<Spanned<SST>, UniqueSymbol> = td;
                                let keep_local = !dup_block_decls.contains(td.name.as_str())
                                    && matches!(
                                        local_env.decls.get(td.name.as_str()),
                                        Some(NonExpDecl::Local(existing)) if core::ptr::eq(*existing, td_ref)
                                    );
                                if !keep_local {
                                    local_env.has_shadowed_type = true;
                                    local_env
                                        .decls
                                        .insert(td.name.as_str(), NonExpDecl::Unknown);
                                }
                                if let TypeDeclBody::Adt(variants) = &td.body {
                                    if variants.len() > *budget {
                                        *budget = 0;
                                        return false;
                                    }
                                    *budget -= variants.len();
                                    for v in variants {
                                        let poisoned = dup_block_ctors.contains(v.name.as_str())
                                            || matches!(
                                                local_env.ctors.get(v.name.as_str()),
                                                Some(
                                                    NonExpCtor::Unknown
                                                        | NonExpCtor::Imported { .. }
                                                ) | None
                                            );
                                        if poisoned {
                                            local_env.has_shadowed_ctor = true;
                                            local_env
                                                .ctors
                                                .insert(v.name.as_str(), NonExpCtor::Unknown);
                                        }
                                    }
                                }
                            }
                            SST::Base(Base::Assign(pat, rhs)) => {
                                if pattern_has_mut_budgeted(
                                    &pat.item,
                                    &self.scopes.mutable_symbols,
                                    budget,
                                )
                                    || !self.pattern_is_non_expansive(
                                        &pat.item,
                                        local_env,
                                        depth + 1,
                                        budget,
                                    )
                                    || !self.is_non_expansive_inner(
                                        rhs,
                                        local_env,
                                        depth + 1,
                                        budget,
                                    )
                                    || (super::infer_effects::single_pattern_sym(&pat.item)
                                        .is_none()
                                        && !self.pattern_is_non_expansive(
                                            &pat.item,
                                            local_env,
                                            depth + 1,
                                            budget,
                                        ))
                                {
                                    return false;
                                }
                            }
                            _ => {
                                if !self.is_non_expansive_inner(s, local_env, depth + 1, budget) {
                                    return false;
                                }
                            }
                        }
                    }
                    true
                }
                _ => false,
            },
        }
    }

    fn type_def_has_contract_budgeted(
        &self,
        def: &TypeDef,
        local_env: &NonExpLocalEnv<'_>,
        check_opaque: bool,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        if depth >= 64 || *budget == 0 {
            return true;
        }
        *budget -= 1;
        match def {
            TypeDef::Contract { .. } => true,
            TypeDef::Record(rec) => {
                rec.contract.is_some() && !(rec.is_opaque && (!check_opaque || rec.sealed))
            }
            TypeDef::Alias { target, .. } => self.portable_type_expr_has_contract_budgeted(
                target,
                local_env,
                check_opaque,
                depth + 1,
                budget,
            ),
            TypeDef::Adt(_) => false,
        }
    }

    fn portable_type_expr_has_contract_budgeted(
        &self,
        te: &PortableTypeExpr,
        local_env: &NonExpLocalEnv<'_>,
        check_opaque: bool,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        let mut cur = te;
        let mut d = depth;
        loop {
            if d >= 64 || *budget == 0 {
                return true;
            }
            *budget -= 1;
            match cur {
                PortableTypeExpr::Constrained { ty, .. } => {
                    cur = ty;
                    d += 1;
                }
                PortableTypeExpr::Named(name, args) => {
                    for arg in args {
                        if self.portable_type_expr_has_contract_budgeted(
                            arg,
                            local_env,
                            check_opaque,
                            d + 1,
                            budget,
                        ) {
                            return true;
                        }
                    }
                    if crate::common::builtin_type_arity(name).is_some() {
                        return false;
                    }
                    if let Some(def) = self.scopes.canonical_type_defs.get(name) {
                        return self.type_def_has_contract_budgeted(
                            def,
                            local_env,
                            check_opaque,
                            d + 1,
                            budget,
                        );
                    }
                    if let Some(entry) = local_env.decls.get(name.as_str()) {
                        return match entry {
                            NonExpDecl::Local(_) if local_env.has_shadowed_type => true,
                            NonExpDecl::Local(td) => match &td.body {
                                TypeDeclBody::Contract { .. } => true,
                                TypeDeclBody::Record {
                                    contract: Some(_), ..
                                } => true,
                                TypeDeclBody::Alias(target) => self.type_expr_may_have_contract(
                                    &target.item,
                                    local_env,
                                    d + 1,
                                    budget,
                                ),
                                TypeDeclBody::Record { contract: None, .. }
                                | TypeDeclBody::Adt(_) => false,
                            },
                            NonExpDecl::Imported(_) if local_env.has_shadowed_type => true,
                            NonExpDecl::Imported(tdef) => self.type_def_has_contract_budgeted(
                                tdef,
                                local_env,
                                check_opaque,
                                d + 1,
                                budget,
                            ),
                            NonExpDecl::Unknown => true,
                        };
                    }
                    if local_env.has_unknown_wildcard {
                        return true;
                    }
                    if let Some(def) = self.scopes.type_defs.get(name) {
                        return self.type_def_has_contract_budgeted(
                            def,
                            local_env,
                            check_opaque,
                            d + 1,
                            budget,
                        );
                    }
                    // Fail closed on unresolved bare type names.
                    return true;
                }
                _ => return false,
            }
        }
    }

    fn type_expr_may_have_contract(
        &self,
        te: &TypeExpr,
        local_env: &NonExpLocalEnv<'_>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        if depth >= 32 || *budget == 0 {
            return true;
        }
        *budget -= 1;
        match te {
            TypeExpr::Constrained { ty, .. } => {
                self.type_expr_may_have_contract(&ty.item, local_env, depth + 1, budget)
            }
            TypeExpr::Named(name, _) => {
                if crate::common::builtin_type_arity(name).is_some() {
                    return false;
                }
                if let Some(entry) = local_env.decls.get(name.as_str()) {
                    return match entry {
                        NonExpDecl::Local(_) if local_env.has_shadowed_type => true,
                        NonExpDecl::Local(td) => match &td.body {
                            TypeDeclBody::Contract { .. } => true,
                            TypeDeclBody::Record {
                                contract: Some(_), ..
                            } => true,
                            TypeDeclBody::Alias(target) => self.type_expr_may_have_contract(
                                &target.item,
                                local_env,
                                depth + 1,
                                budget,
                            ),
                            TypeDeclBody::Record { contract: None, .. }
                            | TypeDeclBody::Adt(_) => false,
                        },
                        NonExpDecl::Imported(_) if local_env.has_shadowed_type => true,
                        NonExpDecl::Imported(tdef) => self.type_def_has_contract_budgeted(
                            tdef,
                            local_env,
                            true,
                            depth + 1,
                            budget,
                        ),
                        NonExpDecl::Unknown => true,
                    };
                }
                if local_env.has_unknown_wildcard {
                    return true;
                }
                if let Some(def) = self.scopes.type_defs.get(name) {
                    self.type_def_has_contract_budgeted(def, local_env, true, depth + 1, budget)
                } else {
                    // Fail closed on not-yet-resolved type names.
                    true
                }
            }
            _ => false,
        }
    }

    fn nominal_record_may_have_contract(
        &self,
        name: &str,
        local_env: &NonExpLocalEnv<'_>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return true;
        }
        *budget -= 1;
        if let Some(entry) = local_env.decls.get(name) {
            return match entry {
                NonExpDecl::Local(_) if local_env.has_shadowed_type => true,
                NonExpDecl::Local(td) => match &td.body {
                    TypeDeclBody::Record { contract, .. } => contract.is_some(),
                    _ => true,
                },
                NonExpDecl::Imported(_) if local_env.has_shadowed_type => true,
                NonExpDecl::Imported(TypeDef::Record(rec)) => rec.contract.is_some(),
                _ => true,
            };
        }
        if local_env.has_unknown_wildcard {
            return true;
        }
        if let Some(TypeDef::Record(rec)) = self.scopes.type_defs.get(name) {
            return rec.contract.is_some();
        }
        if let Some(ctor) = local_env.ctors.get(name) {
            return match ctor {
                NonExpCtor::Local { .. }
                    if local_env.has_shadowed_type || local_env.has_shadowed_ctor =>
                {
                    true
                }
                NonExpCtor::Local { payload, .. } => payload.is_some_and(|te| {
                    self.type_expr_may_have_contract(&te.item, local_env, 0, budget)
                }),
                NonExpCtor::Imported { .. }
                    if local_env.has_shadowed_type || local_env.has_shadowed_ctor =>
                {
                    true
                }
                NonExpCtor::Imported { payload, .. } => payload.is_some_and(|pte| {
                    self.portable_type_expr_has_contract_budgeted(pte, local_env, true, 0, budget)
                }),
                NonExpCtor::Unknown => true,
            };
        }
        if local_env.has_unknown_ctors {
            return true;
        }
        if let Some(adt_name) = self.scopes.ctor_to_adt.get(name) {
            if let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(adt_name) {
                if let Some(Some(pte)) = adt.constructors.get(name) {
                    return self
                        .portable_type_expr_has_contract_budgeted(pte, local_env, true, 0, budget);
                }
                if adt.constructors.contains_key(name) {
                    return false;
                }
            }
        }
        // Unknown nominal record or struct variant pre-inference: fail closed.
        true
    }

    fn nominal_record_update_may_have_contract(
        &self,
        name: &str,
        local_env: &NonExpLocalEnv<'_>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return true;
        }
        *budget -= 1;
        if let Some(entry) = local_env.decls.get(name) {
            return match entry {
                NonExpDecl::Local(_) if local_env.has_shadowed_type => true,
                NonExpDecl::Local(td) => match &td.body {
                    TypeDeclBody::Record { contract, .. } => contract.is_some(),
                    _ => true,
                },
                NonExpDecl::Imported(_) if local_env.has_shadowed_type => true,
                NonExpDecl::Imported(TypeDef::Record(rec)) => rec.contract.is_some(),
                _ => true,
            };
        }
        if local_env.has_unknown_wildcard {
            return true;
        }
        if let Some(TypeDef::Record(rec)) = self.scopes.type_defs.get(name) {
            return rec.contract.is_some();
        }
        true
    }

    fn label_ctor_may_have_contract(
        &self,
        tag: &str,
        local_env: &NonExpLocalEnv<'_>,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return true;
        }
        *budget -= 1;
        if let Some(ctor) = local_env.ctors.get(tag) {
            return match ctor {
                NonExpCtor::Local { .. }
                    if local_env.has_shadowed_type || local_env.has_shadowed_ctor =>
                {
                    true
                }
                NonExpCtor::Local { payload, .. } => payload.is_some_and(|te| {
                    self.type_expr_may_have_contract(&te.item, local_env, 0, budget)
                }),
                NonExpCtor::Imported { .. }
                    if local_env.has_shadowed_type || local_env.has_shadowed_ctor =>
                {
                    true
                }
                NonExpCtor::Imported { payload, .. } => payload.is_some_and(|pte| {
                    self.portable_type_expr_has_contract_budgeted(pte, local_env, true, 0, budget)
                }),
                NonExpCtor::Unknown => true,
            };
        }
        if local_env.has_unknown_wildcard || local_env.has_unknown_ctors {
            return true;
        }
        if let Some(adt_name) = self.scopes.ctor_to_adt.get(tag) {
            if let Some(TypeDef::Adt(adt)) = self.scopes.type_defs.get(adt_name) {
                if let Some(payload_opt) = adt.constructors.get(tag) {
                    return payload_opt.as_ref().is_some_and(|pte| {
                        self.portable_type_expr_has_contract_budgeted(
                            pte, local_env, true, 0, budget,
                        )
                    });
                }
            }
        }
        true
    }

    fn pattern_is_non_expansive(
        &self,
        pat: &Pattern<UniqueSymbol>,
        local_env: &NonExpLocalEnv<'_>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        if depth > super::MAX_TY_WALK_DEPTH || *budget == 0 {
            return false;
        }
        *budget -= 1;
        match pat {
            Pattern::Wildcard | Pattern::Symbol(_) | Pattern::Lit(crate::common::Lit::Unit) => true,
            // Non-unit literals, lists, and or-patterns are refutable and can raise `:std/match-failed`.
            Pattern::Lit(_) | Pattern::List { .. } | Pattern::Or(_) => false,
            Pattern::As(_, inner) => {
                self.pattern_is_non_expansive(&inner.item, local_env, depth + 1, budget)
            }
            Pattern::Typed(inner, ty_expr) => {
                !self.type_expr_may_have_contract(&ty_expr.item, local_env, 0, budget)
                    && self.pattern_is_non_expansive(&inner.item, local_env, depth + 1, budget)
            }
            Pattern::Tuple(elems) => elems
                .iter()
                .all(|e| self.pattern_is_non_expansive(&e.item, local_env, depth + 1, budget)),
            Pattern::Label(tag, inner) => {
                let single_variant = if let Some(ctor) = local_env.ctors.get(tag.as_str()) {
                    match ctor {
                        NonExpCtor::Local { single_variant, .. }
                        | NonExpCtor::Imported { single_variant, .. } => {
                            !local_env.has_shadowed_type
                                && !local_env.has_shadowed_ctor
                                && *single_variant
                        }
                        NonExpCtor::Unknown => false,
                    }
                } else if local_env.has_unknown_wildcard || local_env.has_unknown_ctors {
                    false
                } else {
                    self.scopes
                        .ctor_to_adt
                        .get(tag)
                        .and_then(|adt_name| self.scopes.type_defs.get(adt_name))
                        .is_some_and(|def| {
                            matches!(
                                def,
                                TypeDef::Adt(adt)
                                    if adt.constructors.len() == 1
                                        && adt.constructors.contains_key(tag)
                            )
                        })
                };
                single_variant
                    && self.pattern_is_non_expansive(&inner.item, local_env, depth + 1, budget)
            }
            Pattern::Record { name, fields, .. } => {
                let irrefutable_head = match name {
                    None => true,
                    Some(rec_name) => {
                        if let Some(entry) = local_env.decls.get(rec_name.as_str()) {
                            !local_env.has_shadowed_type
                                && (matches!(
                                    entry,
                                    NonExpDecl::Local(td)
                                        if matches!(td.body, TypeDeclBody::Record { .. })
                                ) || matches!(entry, NonExpDecl::Imported(TypeDef::Record(_))))
                        } else if local_env.has_unknown_wildcard {
                            false
                        } else if matches!(
                            self.scopes.type_defs.get(rec_name),
                            Some(TypeDef::Record(_))
                        ) {
                            true
                        } else if let Some(ctor) = local_env.ctors.get(rec_name.as_str()) {
                            match ctor {
                                NonExpCtor::Local { single_variant, .. }
                                | NonExpCtor::Imported { single_variant, .. } => {
                                    !local_env.has_shadowed_type
                                        && !local_env.has_shadowed_ctor
                                        && *single_variant
                                }
                                NonExpCtor::Unknown => false,
                            }
                        } else if local_env.has_unknown_ctors {
                            false
                        } else {
                            self.scopes
                                .ctor_to_adt
                                .get(rec_name)
                                .and_then(|adt_name| self.scopes.type_defs.get(adt_name))
                                .is_some_and(|def| {
                                    matches!(
                                        def,
                                        TypeDef::Adt(adt)
                                            if adt.constructors.len() == 1
                                                && adt.constructors.contains_key(rec_name)
                                    )
                                })
                        }
                    }
                };
                irrefutable_head
                    && fields.iter().all(|(_, p)| {
                        self.pattern_is_non_expansive(&p.item, local_env, depth + 1, budget)
                    })
            }
        }
    }
}

#[derive(Clone, Copy)]
enum NonExpDecl<'a> {
    Local(&'a TypeDecl<Spanned<SST>, UniqueSymbol>),
    Imported(&'a TypeDef),
    Unknown,
}

#[derive(Clone, Copy)]
enum NonExpCtor<'a> {
    Local {
        payload: Option<&'a Spanned<TypeExpr>>,
        single_variant: bool,
    },
    Imported {
        payload: Option<&'a PortableTypeExpr>,
        single_variant: bool,
    },
    Unknown,
}

#[derive(Clone, Default)]
struct NonExpLocalEnv<'a> {
    decls: HashMap<&'a str, NonExpDecl<'a>>,
    ctors: HashMap<&'a str, NonExpCtor<'a>>,
    has_unknown_wildcard: bool,
    has_unknown_ctors: bool,
    has_shadowed_type: bool,
    has_shadowed_ctor: bool,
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
        Pattern::Or(alts) => alts.iter().any(|a| pattern_has_mut(&a.item, muts)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

/// Static mutability profile extracted for a [`ScopedModule`] or root [`SST`]
/// by an iterative, budgeted SST walk (failing closed if complexity budgets are
/// exceeded).
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ModuleMutProfile {
    /// `true` iff any `mut` binding is allocated during module initialization
    /// (at top level, in inline submodules, or in control-flow/handler/defer
    /// blocks outside `ScopedLambda`).
    pub direct_init_mut: bool,
    /// `true` iff module initialization executes a function call, smart-match
    /// dispatch, handler/restart scope, or `raise`/`warn` outside `ScopedLambda`.
    pub init_executes_call: bool,
    /// `true` iff any `ScopedLambda` in this module allocates a `mut` binding
    /// that can escape through a nested `ScopedLambda`, an inline `ScopedModule`
    /// inside a `ScopedLambda`, or a `ScopedHandle` with continuation capture.
    pub has_escaping_mut_factory: bool,
}

impl ModuleMutProfile {
    const fn fail_closed() -> Self {
        ModuleMutProfile {
            direct_init_mut: true,
            init_executes_call: true,
            has_escaping_mut_factory: true,
        }
    }
}

const MAX_SST_WALK_STEPS: usize = 500_000;
const MAX_SST_WALK_DEPTH: usize = 256;

fn pattern_has_mut_budgeted(
    pat: &Pattern<UniqueSymbol>,
    muts: &HashSet<UniqueSymbol>,
    steps: &mut usize,
) -> bool {
    if muts.is_empty() {
        return false;
    }
    let mut stack: Vec<(&Pattern<UniqueSymbol>, usize)> = vec![(pat, 0)];
    while let Some((cur, depth)) = stack.pop() {
        if *steps == 0 || depth > MAX_SST_WALK_DEPTH {
            *steps = 0;
            return true;
        }
        *steps -= 1;
        match cur {
            Pattern::Symbol(s) => {
                if muts.contains(s) {
                    return true;
                }
            }
            Pattern::Wildcard | Pattern::Lit(_) => {}
            Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
                if stack.len() >= *steps {
                    *steps = 0;
                    return true;
                }
                stack.push((&inner.item, depth + 1));
            }
            Pattern::As(alias, inner) => {
                if muts.contains(&alias.item) {
                    return true;
                }
                if stack.len() >= *steps {
                    *steps = 0;
                    return true;
                }
                stack.push((&inner.item, depth + 1));
            }
            Pattern::Tuple(xs) | Pattern::Or(xs) => {
                if xs.len() > *steps || stack.len().saturating_add(xs.len()) > *steps {
                    *steps = 0;
                    return true;
                }
                for x in xs {
                    stack.push((&x.item, depth + 1));
                }
            }
            Pattern::List { head, rest } => {
                let extra = head.len().saturating_add(usize::from(rest.is_some()));
                if extra > *steps || stack.len().saturating_add(extra) > *steps {
                    *steps = 0;
                    return true;
                }
                for x in head {
                    stack.push((&x.item, depth + 1));
                }
                if let Some(r) = rest {
                    stack.push((&r.item, depth + 1));
                }
            }
            Pattern::Record { fields, .. } => {
                if fields.len() > *steps || stack.len().saturating_add(fields.len()) > *steps {
                    *steps = 0;
                    return true;
                }
                for (_, p) in fields {
                    stack.push((&p.item, depth + 1));
                }
            }
        }
    }
    false
}

/// Iteratively walks `sm`'s SST under [`MAX_SST_WALK_STEPS`] and
/// [`MAX_SST_WALK_DEPTH`] budgets (failing closed on budget exhaustion) to
/// classify module-initialization `mut` allocations, module-initialization
/// calls/effects, and escaping `mut` factories.
pub(super) fn analyze_scoped_module_mut(
    sm: &ScopedModule<Spanned<SST>>,
    mutable_symbols: &HashSet<UniqueSymbol>,
    is_builtin_std: bool,
) -> ModuleMutProfile {
    analyze_sst_mut_profile(&sm.body.item, &sm.scope, mutable_symbols, is_builtin_std)
}

/// Iteratively walks a module or root script `body` and `scope` under
/// [`MAX_SST_WALK_STEPS`] and [`MAX_SST_WALK_DEPTH`] budgets (failing closed
/// on budget exhaustion) to classify top-level `mut` allocations, top-level
/// calls/effects, and escaping `mut` factories.
pub(crate) fn analyze_sst_mut_profile(
    body: &SST,
    scope: &crate::construct::scope::Scope,
    mutable_symbols: &HashSet<UniqueSymbol>,
    is_builtin_std: bool,
) -> ModuleMutProfile {
    struct WalkFrame<'a> {
        node: &'a SST,
        depth: usize,
        lambda_depth: usize,
        in_lambda_module: bool,
        in_cap_handle: bool,
    }

    let mut steps = MAX_SST_WALK_STEPS;
    let debit_scope = |scope: &crate::construct::scope::Scope, steps: &mut usize| -> bool {
        let cost = scope
            .locals
            .as_slice()
            .len()
            .saturating_add(scope.nonlocals.as_slice().len());
        if cost > *steps {
            *steps = 0;
            return false;
        }
        *steps -= cost;
        true
    };

    let mut profile = ModuleMutProfile::default();
    if !debit_scope(scope, &mut steps) {
        return ModuleMutProfile::fail_closed();
    }
    if !mutable_symbols.is_empty()
        && scope
            .locals
            .as_slice()
            .iter()
            .any(|s| mutable_symbols.contains(s))
    {
        profile.direct_init_mut = true;
    }

    let mut work: Vec<WalkFrame<'_>> = vec![WalkFrame {
        node: body,
        depth: 0,
        lambda_depth: 0,
        in_lambda_module: false,
        in_cap_handle: false,
    }];

    macro_rules! ensure_push_budget {
        ($count:expr) => {{
            let c: usize = $count;
            if c > steps || work.len().saturating_add(c) > steps {
                return ModuleMutProfile::fail_closed();
            }
        }};
    }

    while let Some(frame) = work.pop() {
        if steps == 0 || frame.depth > MAX_SST_WALK_DEPTH {
            return ModuleMutProfile::fail_closed();
        }
        steps -= 1;
        let next_depth = frame.depth + 1;

        match frame.node {
            SST::ScopedLambda(sl) => {
                if !debit_scope(&sl.scope, &mut steps) {
                    return ModuleMutProfile::fail_closed();
                }
                if !mutable_symbols.is_empty()
                    && ((frame.lambda_depth >= 1
                        && sl
                            .scope
                            .nonlocals
                            .as_slice()
                            .iter()
                            .any(|s| mutable_symbols.contains(s)))
                        || (frame.in_cap_handle
                            && sl
                                .scope
                                .locals
                                .as_slice()
                                .iter()
                                .any(|s| mutable_symbols.contains(s))))
                {
                    profile.has_escaping_mut_factory = true;
                }
                ensure_push_budget!(1);
                work.push(WalkFrame {
                    node: &sl.body.item,
                    depth: next_depth,
                    lambda_depth: frame.lambda_depth + 1,
                    in_lambda_module: false,
                    in_cap_handle: frame.in_cap_handle,
                });
            }
            SST::ScopedModule(inner) => {
                if !debit_scope(&inner.scope, &mut steps) {
                    return ModuleMutProfile::fail_closed();
                }
                let scope_has_mut = !mutable_symbols.is_empty()
                    && inner
                        .scope
                        .locals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s));
                let scope_has_nonlocal_mut = !mutable_symbols.is_empty()
                    && inner
                        .scope
                        .nonlocals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s));
                if frame.lambda_depth == 0 {
                    if scope_has_mut {
                        profile.direct_init_mut = true;
                    }
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &inner.body.item,
                        depth: next_depth,
                        lambda_depth: 0,
                        in_lambda_module: false,
                        in_cap_handle: frame.in_cap_handle,
                    });
                } else {
                    if scope_has_mut || (frame.in_cap_handle && scope_has_nonlocal_mut) {
                        profile.has_escaping_mut_factory = true;
                    }
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &inner.body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: true,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
            }
            SST::ScopedHandle(sh) => {
                if !debit_scope(&sh.body_scope, &mut steps)
                    || !debit_scope(&sh.dispatch_scope, &mut steps)
                {
                    return ModuleMutProfile::fail_closed();
                }
                let scope_has_mut = !mutable_symbols.is_empty()
                    && (sh
                        .body_scope
                        .locals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s))
                        || sh
                            .dispatch_scope
                            .locals
                            .as_slice()
                            .iter()
                            .any(|s| mutable_symbols.contains(s)));
                let body_in_cap = frame.in_cap_handle || sh.cap_sym.is_some();
                if frame.lambda_depth == 0 {
                    if scope_has_mut || sh.cap_sym.is_some() {
                        profile.direct_init_mut = true;
                    }
                    profile.init_executes_call = true;
                } else {
                    if sh.cap_sym.is_some() && !is_builtin_std {
                        profile.has_escaping_mut_factory = true;
                    }
                    if (frame.in_lambda_module || body_in_cap) && scope_has_mut {
                        profile.has_escaping_mut_factory = true;
                    }
                    if body_in_cap
                        && !mutable_symbols.is_empty()
                        && (sh
                            .body_scope
                            .nonlocals
                            .as_slice()
                            .iter()
                            .any(|s| mutable_symbols.contains(s))
                            || sh
                                .dispatch_scope
                                .nonlocals
                                .as_slice()
                                .iter()
                                .any(|s| mutable_symbols.contains(s)))
                    {
                        profile.has_escaping_mut_factory = true;
                    }
                }
                let mut child_count = 1usize;
                for arm in &sh.arms {
                    child_count = child_count
                        .saturating_add(1)
                        .saturating_add(usize::from(matches!(
                            arm.matcher,
                            HandleArmMatch::Effect(_)
                        )))
                        .saturating_add(usize::from(arm.guard.is_some()));
                }
                ensure_push_budget!(child_count);
                work.push(WalkFrame {
                    node: &sh.body.item,
                    depth: next_depth,
                    lambda_depth: frame.lambda_depth,
                    in_lambda_module: frame.in_lambda_module,
                    in_cap_handle: body_in_cap,
                });
                for arm in &sh.arms {
                    if let HandleArmMatch::Effect(ref eff) = arm.matcher {
                        work.push(WalkFrame {
                            node: &eff.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                    if let Some(ref g) = arm.guard {
                        work.push(WalkFrame {
                            node: &g.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                    work.push(WalkFrame {
                        node: &arm.body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
            }
            SST::ScopedRestart(sr) => {
                if !debit_scope(&sr.body_scope, &mut steps)
                    || !debit_scope(&sr.dispatch_scope, &mut steps)
                {
                    return ModuleMutProfile::fail_closed();
                }
                let scope_has_mut = !mutable_symbols.is_empty()
                    && (sr
                        .body_scope
                        .locals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s))
                        || sr
                            .dispatch_scope
                            .locals
                            .as_slice()
                            .iter()
                            .any(|s| mutable_symbols.contains(s)));
                let scope_has_nonlocal_mut = !mutable_symbols.is_empty()
                    && (sr
                        .body_scope
                        .nonlocals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s))
                        || sr
                            .dispatch_scope
                            .nonlocals
                            .as_slice()
                            .iter()
                            .any(|s| mutable_symbols.contains(s)));
                if frame.lambda_depth == 0 {
                    if scope_has_mut {
                        profile.direct_init_mut = true;
                    }
                    profile.init_executes_call = true;
                } else if ((frame.in_lambda_module || frame.in_cap_handle) && scope_has_mut)
                    || (frame.in_cap_handle && scope_has_nonlocal_mut)
                {
                    profile.has_escaping_mut_factory = true;
                }
                ensure_push_budget!(1usize.saturating_add(sr.arms.len()));
                work.push(WalkFrame {
                    node: &sr.body.item,
                    depth: next_depth,
                    lambda_depth: frame.lambda_depth,
                    in_lambda_module: frame.in_lambda_module,
                    in_cap_handle: frame.in_cap_handle,
                });
                for arm in &sr.arms {
                    work.push(WalkFrame {
                        node: &arm.body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
            }
            SST::ScopedDefer(sd) => {
                if !debit_scope(&sd.scope, &mut steps) {
                    return ModuleMutProfile::fail_closed();
                }
                let scope_has_mut = !mutable_symbols.is_empty()
                    && sd
                        .scope
                        .locals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s));
                let scope_has_nonlocal_mut = !mutable_symbols.is_empty()
                    && sd
                        .scope
                        .nonlocals
                        .as_slice()
                        .iter()
                        .any(|s| mutable_symbols.contains(s));
                if frame.lambda_depth == 0 {
                    if scope_has_mut {
                        profile.direct_init_mut = true;
                    }
                } else if ((frame.in_lambda_module || frame.in_cap_handle) && scope_has_mut)
                    || (frame.in_cap_handle && scope_has_nonlocal_mut)
                {
                    profile.has_escaping_mut_factory = true;
                }
                ensure_push_budget!(1);
                work.push(WalkFrame {
                    node: &sd.body.item,
                    depth: next_depth,
                    lambda_depth: frame.lambda_depth,
                    in_lambda_module: frame.in_lambda_module,
                    in_cap_handle: frame.in_cap_handle,
                });
            }
            SST::Base(base) => match base {
                Base::Assign(pat, rhs) => {
                    if (frame.lambda_depth == 0 || frame.in_lambda_module || frame.in_cap_handle)
                        && pattern_has_mut_budgeted(&pat.item, mutable_symbols, &mut steps)
                    {
                        if steps == 0 {
                            return ModuleMutProfile::fail_closed();
                        }
                        if frame.lambda_depth == 0 {
                            profile.direct_init_mut = true;
                        } else {
                            profile.has_escaping_mut_factory = true;
                        }
                    }
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &rhs.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::DeclareMut(_, rhs) | Base::MutAssign(_, rhs) => {
                    if frame.lambda_depth == 0 {
                        profile.direct_init_mut = true;
                    } else if frame.in_lambda_module || frame.in_cap_handle {
                        profile.has_escaping_mut_factory = true;
                    }
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &rhs.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Call(fun, arg) => {
                    if frame.lambda_depth == 0
                        && !matches!(&fun.item, SST::Base(Base::Label(_, _)))
                    {
                        profile.init_executes_call = true;
                    }
                    ensure_push_budget!(2);
                    work.push(WalkFrame {
                        node: &fun.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    work.push(WalkFrame {
                        node: &arg.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::BinOp(op, l, r) => {
                    if frame.lambda_depth == 0
                        && matches!(op, BinOp::SmartMatch | BinOp::Equal | BinOp::NotEqual)
                    {
                        profile.init_executes_call = true;
                    }
                    ensure_push_budget!(2);
                    work.push(WalkFrame {
                        node: &l.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    work.push(WalkFrame {
                        node: &r.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Raise(e) | Base::Warn(e) => {
                    if frame.lambda_depth == 0 {
                        profile.init_executes_call = true;
                    }
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &e.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::UnaryOp(_, e)
                | Base::Field(e, _)
                | Base::TypeAscribe(e, _)
                | Base::Defer(e) => {
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &e.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Module(body, _) => {
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module || frame.lambda_depth >= 1,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    ensure_push_budget!(xs.len());
                    for x in xs {
                        work.push(WalkFrame {
                            node: &x.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    ensure_push_budget!(fs.len());
                    for (_, v) in fs {
                        work.push(WalkFrame {
                            node: &v.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    ensure_push_budget!(1usize.saturating_add(fs.len()));
                    work.push(WalkFrame {
                        node: &b.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    for (_, v) in fs {
                        work.push(WalkFrame {
                            node: &v.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::If(c, t, e) => {
                    ensure_push_budget!(3);
                    work.push(WalkFrame {
                        node: &c.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    work.push(WalkFrame {
                        node: &t.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    work.push(WalkFrame {
                        node: &e.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Match(scrut, arms) => {
                    let mut child_count = 1usize;
                    for arm in arms {
                        child_count = child_count
                            .saturating_add(1)
                            .saturating_add(usize::from(arm.guard.is_some()));
                    }
                    ensure_push_budget!(child_count);
                    work.push(WalkFrame {
                        node: &scrut.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    for arm in arms {
                        if let Some(ref g) = arm.guard {
                            work.push(WalkFrame {
                                node: &g.item,
                                depth: next_depth,
                                lambda_depth: frame.lambda_depth,
                                in_lambda_module: frame.in_lambda_module,
                                in_cap_handle: frame.in_cap_handle,
                            });
                        }
                        work.push(WalkFrame {
                            node: &arm.body.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::Handle {
                    body,
                    arms,
                    cap_binding,
                } => {
                    let body_in_cap = frame.in_cap_handle || cap_binding.is_some();
                    if frame.lambda_depth == 0 {
                        if cap_binding.is_some() {
                            profile.direct_init_mut = true;
                        }
                        profile.init_executes_call = true;
                    } else if cap_binding.is_some() && !is_builtin_std {
                        profile.has_escaping_mut_factory = true;
                    }
                    let mut child_count = 1usize;
                    for arm in arms {
                        child_count = child_count
                            .saturating_add(1)
                            .saturating_add(usize::from(matches!(
                                arm.kind,
                                HandleArmKind::Effect(_)
                            )))
                            .saturating_add(usize::from(arm.guard.is_some()));
                    }
                    ensure_push_budget!(child_count);
                    work.push(WalkFrame {
                        node: &body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: body_in_cap,
                    });
                    for arm in arms {
                        if let HandleArmKind::Effect(ref eff) = arm.kind {
                            work.push(WalkFrame {
                                node: &eff.item,
                                depth: next_depth,
                                lambda_depth: frame.lambda_depth,
                                in_lambda_module: frame.in_lambda_module,
                                in_cap_handle: frame.in_cap_handle,
                            });
                        }
                        if let Some(ref g) = arm.guard {
                            work.push(WalkFrame {
                                node: &g.item,
                                depth: next_depth,
                                lambda_depth: frame.lambda_depth,
                                in_lambda_module: frame.in_lambda_module,
                                in_cap_handle: frame.in_cap_handle,
                            });
                        }
                        work.push(WalkFrame {
                            node: &arm.body.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::Restart { body, arms } => {
                    if frame.lambda_depth == 0 {
                        profile.init_executes_call = true;
                    }
                    ensure_push_budget!(1usize.saturating_add(arms.len()));
                    work.push(WalkFrame {
                        node: &body.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                    for arm in arms {
                        work.push(WalkFrame {
                            node: &arm.body.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::TypeDecl(td) => match &td.body {
                    TypeDeclBody::Contract { predicate, .. } => {
                        ensure_push_budget!(1);
                        work.push(WalkFrame {
                            node: &predicate.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                    TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        ensure_push_budget!(1);
                        work.push(WalkFrame {
                            node: &c.predicate.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                    _ => {}
                },
                Base::Impl(decl) => {
                    ensure_push_budget!(decl.methods.len());
                    for (_, _, e) in &decl.methods {
                        work.push(WalkFrame {
                            node: &e.item,
                            depth: next_depth,
                            lambda_depth: frame.lambda_depth,
                            in_lambda_module: frame.in_lambda_module,
                            in_cap_handle: frame.in_cap_handle,
                        });
                    }
                }
                Base::TypeUse(tu) => {
                    ensure_push_budget!(1);
                    work.push(WalkFrame {
                        node: &tu.0.item,
                        depth: next_depth,
                        lambda_depth: frame.lambda_depth,
                        in_lambda_module: frame.in_lambda_module,
                        in_cap_handle: frame.in_cap_handle,
                    });
                }
                Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Lit(_)
                | Base::Builtin(_)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Trait(_)
                | Base::Use(_)
                | Base::Pub(_) => {}
            },
        }
    }

    profile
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
            Pattern::Or(alts) => alts.iter().any(|a| walk(&a.item, target, under_ann)),
            Pattern::Wildcard | Pattern::Lit(_) => false,
        }
    }
    walk(pat, target, false)
}

pub(super) fn collect_sst_refs(sst: &Spanned<SST>, refs: &mut HashSet<UniqueSymbol>) {
    let mut stack: Vec<&Spanned<SST>> = Vec::with_capacity(16);
    stack.push(sst);
    while let Some(cur) = stack.pop() {
        match &cur.item {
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
                        stack.push(predicate);
                    }
                    TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        stack.push(&c.predicate);
                    }
                    _ => {}
                },
                Base::Impl(impl_decl) => {
                    for (_, _, expr) in &impl_decl.methods {
                        stack.push(expr);
                    }
                }
                Base::Symbol(sym) => {
                    refs.insert(*sym);
                }
                Base::Tuple(xs) | Base::List(xs) | Base::Block(xs) => {
                    for x in xs {
                        stack.push(x);
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    for (_, v) in fs {
                        stack.push(v);
                    }
                }
                Base::RecordUpdate(base, fs) | Base::NominalRecordUpdate(_, base, fs) => {
                    stack.push(base);
                    for (_, v) in fs {
                        stack.push(v);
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
                | Base::MutAssign(_, r) => stack.push(r),
                Base::Call(a, b) | Base::BinOp(_, a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Base::If(c, t, e) => {
                    stack.push(c);
                    stack.push(t);
                    stack.push(e);
                }
                Base::Match(s, arms) => {
                    stack.push(s);
                    for a in arms {
                        if let Some(g) = &a.guard {
                            stack.push(g);
                        }
                        stack.push(&a.body);
                    }
                }
                Base::Restart { body, arms } => {
                    stack.push(body);
                    for a in arms {
                        stack.push(&a.body);
                    }
                }
                Base::Handle { body, arms, .. } => {
                    stack.push(body);
                    for a in arms {
                        if let crate::construct::tree::HandleArmKind::Effect(eff) = &a.kind {
                            stack.push(eff);
                        }
                        if let Some(g) = &a.guard {
                            stack.push(g);
                        }
                        stack.push(&a.body);
                    }
                }
            },
            SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => stack.push(&sl.body),
            SST::ScopedModule(sm) => stack.push(&sm.body),
            SST::ScopedHandle(sh) => {
                stack.push(&sh.body);
                for a in &sh.arms {
                    if let HandleArmMatch::Effect(eff) = &a.matcher {
                        stack.push(eff);
                    }
                    if let Some(g) = &a.guard {
                        stack.push(g);
                    }
                    stack.push(&a.body);
                }
            }
            SST::ScopedRestart(sr) => {
                stack.push(&sr.body);
                for a in &sr.arms {
                    stack.push(&a.body);
                }
            }
        }
    }
}

pub(super) struct UnifierExhaustLookup<'a> {
    unifier: &'a mut Unifier,
    pub(super) budget_hit: bool,
}

impl crate::compiler::exhaust::ExhaustLookup for UnifierExhaustLookup<'_> {
    fn is_struct_variant_ctor(&self, name: &str) -> bool {
        self.unifier.is_struct_variant_ctor(name)
    }

    fn nominal_record_qname(&self, name: &str) -> Option<&str> {
        self.unifier.nominal_record_qname(name)
    }

    fn resolve_adt_ctors(
        &mut self,
        name: &str,
        args: &[Ty],
    ) -> Option<crate::compiler::exhaust::ExhaustTypeInfo> {
        let (info, hit) = self.unifier.resolve_adt_ctors_for_exhaust_checked(name, args);
        if hit {
            self.budget_hit = true;
        }
        info
    }
}

#[cfg(test)]
mod w12a_decls_tests {
    use super::*;
    use crate::common::{Source, Span};
    use crate::compiler::hoist::HoistMeta;
    use crate::compiler::interface::PortableTypeExpr;

    #[test]
    fn w12a_instantiate_adt_ctor_predebits_budget_before_cloning_payload() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Register a polymorphic ADT whose constructor payload has a wide tuple of long singletons.
        let wide_payload = PortableTypeExpr::Tuple(
            (0..32usize)
                .map(|i| PortableTypeExpr::LitString(format!("{}{}", "p".repeat(128), i)))
                .collect(),
        );
        let mut constructors = BTreeMap::new();
        constructors.insert("Wide".to_string(), Some(wide_payload));
        let adt_def = AdtDef {
            name: "WideAdt".to_string(),
            qualified_name: "root.WideAdt".to_string(),
            param_count: 2,
            is_opaque: false,
            sealed: false,
            constructors,
            ctor_order: vec!["Wide".to_string()],
        };
        u.scopes
            .type_defs
            .insert("WideAdt".to_string(), TypeDef::Adt(adt_def.clone()));
        u.scopes
            .canonical_type_defs
            .insert("root.WideAdt".to_string(), TypeDef::Adt(adt_def));
        u.scopes
            .ctor_to_adt
            .insert("Wide".to_string(), "WideAdt".to_string());

        // 1. Within budget, `instantiate_adt_ctor` succeeds and debits pre-clone + resolution cost.
        let before = u.limits.resolve_type_budget;
        let (payload_ty, ret_ty, is_nullary) = u
            .instantiate_adt_ctor("Wide", &span)
            .expect("instantiate_adt_ctor within budget must succeed")
            .expect("Wide must resolve as ADT constructor");
        assert!(matches!(payload_ty, Ty::Tuple(_)));
        assert!(matches!(ret_ty, Ty::Named(_, _)));
        assert!(!is_nullary);
        let debited = before - u.limits.resolve_type_budget;
        assert!(
            debited >= 100,
            "instantiate_adt_ctor must pre-debit payload cost from resolve_type_budget, got {}",
            debited
        );

        // 2. When remaining `resolve_type_budget` is smaller than the payload cost,
        //    `instantiate_adt_ctor` fails closed before allocating/cloning the payload.
        let mut u_low = Unifier::new(&meta);
        u_low.scopes.type_defs = u.scopes.type_defs.clone();
        u_low.scopes.canonical_type_defs = u.scopes.canonical_type_defs.clone();
        u_low.scopes.ctor_to_adt = u.scopes.ctor_to_adt.clone();
        u_low.limits.resolve_type_budget = 10;
        let err = u_low
            .instantiate_adt_ctor("Wide", &span)
            .expect_err("instantiate_adt_ctor with insufficient budget must fail closed");
        assert!(
            err.reason().contains("expansion") || err.reason().contains("budget") || err.reason().contains("complexity"),
            "unexpected error reason: {}",
            err.reason()
        );
        assert_eq!(u_low.limits.resolve_type_budget, 0);
    }

    #[test]
    fn w12a_r10_b_l3_sealed_opaque_adt_ctor_does_not_record_session_deps() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let mut constructors = BTreeMap::new();
        constructors.insert("Hidden".to_string(), Some(PortableTypeExpr::Int));
        let adt_def = AdtDef {
            name: "Secret".to_string(),
            qualified_name: "Secret@root.m0".to_string(),
            param_count: 0,
            is_opaque: true,
            sealed: true,
            constructors,
            ctor_order: vec!["Hidden".to_string()],
        };
        u.scopes
            .type_defs
            .insert("Secret".to_string(), TypeDef::Adt(adt_def.clone()));
        u.scopes
            .canonical_type_defs
            .insert("Secret@root.m0".to_string(), TypeDef::Adt(adt_def));
        u.scopes
            .ctor_to_adt
            .insert("Hidden".to_string(), "Secret".to_string());

        u.push_session_dep_capture(Some("Checked".to_string()), None);
        let err = u
            .instantiate_adt_ctor("Hidden", &span)
            .expect_err("sealed opaque ADT constructor must fail");
        assert!(
            err.reason().contains("opaque"),
            "unexpected error reason: {}",
            err.reason()
        );
        let frame = u
            .pop_session_dep_capture()
            .expect("session dep capture frame must be present");
        let captured = frame.into_captured();
        assert!(
            captured.deps.is_empty(),
            "R10-B-L3: failed sealed opaque ADT lookup must not record deps"
        );
        assert!(
            captured.ctor_deps.is_empty(),
            "R10-B-L3: failed sealed opaque ADT lookup must not record ctor_deps"
        );
    }

    #[test]
    fn w12a_r11_b_f4_sealed_opaque_record_does_not_record_session_deps() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let rec_def = crate::compiler::unify::RecordDef {
            name: "SecretRec".to_string(),
            qualified_name: "SecretRec@root.m0".to_string(),
            param_count: 0,
            fields: vec![("v".to_string(), PortableTypeExpr::Int)],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: true,
            sealed: true,
            contract: None,
        };
        u.scopes
            .type_defs
            .insert("SecretRec".to_string(), TypeDef::Record(rec_def.clone()));
        u.scopes
            .canonical_type_defs
            .insert("SecretRec@root.m0".to_string(), TypeDef::Record(rec_def));

        u.push_session_dep_capture(Some("Checked".to_string()), None);
        let err = u
            .instantiate_record_def("SecretRec", &span)
            .expect_err("sealed opaque record lookup must fail");
        assert!(
            err.reason().contains("opaque"),
            "unexpected error reason: {}",
            err.reason()
        );
        let frame = u
            .pop_session_dep_capture()
            .expect("session dep capture frame must be present");
        let captured = frame.into_captured();
        assert!(
            captured.deps.is_empty(),
            "R11-B-F4: failed sealed opaque record lookup must not record deps"
        );
        assert!(
            captured.canonical_deps.is_empty(),
            "failed sealed opaque record lookup must not record canonical_deps"
        );
    }

    #[test]
    fn instantiate_record_def_records_canonical_dep_when_unsealed() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        let open_qname = format!("OpenRec{}root.m0", crate::common::NOMINAL_PROVENANCE_SEP);
        let rec_def = crate::compiler::unify::RecordDef {
            name: "OpenRec".to_string(),
            qualified_name: open_qname.clone(),
            param_count: 0,
            fields: vec![("a".to_string(), PortableTypeExpr::Int)],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        };
        u.scopes
            .type_defs
            .insert("OpenRec".to_string(), TypeDef::Record(rec_def.clone()));
        u.scopes
            .canonical_type_defs
            .insert(open_qname.clone(), TypeDef::Record(rec_def));

        u.push_session_dep_capture(Some("Checked".to_string()), None);
        let _ = u
            .instantiate_record_def("OpenRec", &span)
            .expect("unsealed nominal record lookup must succeed");
        let frame = u
            .pop_session_dep_capture()
            .expect("session dep capture frame must be present");
        let captured = frame.into_captured();
        assert_eq!(
            captured.deps.get("OpenRec"),
            Some(&(open_qname.clone(), false)),
            "unsealed record lookup must record local type dependency"
        );
        assert_eq!(
            captured.canonical_deps.get(&open_qname),
            Some(&false),
            "unsealed record lookup must also record canonical type dependency"
        );

        let sealed_qname = format!("SealedRec{}root.m1", crate::common::NOMINAL_PROVENANCE_SEP);
        let sealed_def = crate::compiler::unify::RecordDef {
            name: "SealedRec".to_string(),
            qualified_name: sealed_qname.clone(),
            param_count: 0,
            fields: vec![("a".to_string(), PortableTypeExpr::Int)],
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: true,
            sealed: true,
            contract: None,
        };
        u.scopes
            .type_defs
            .insert("SealedRec".to_string(), TypeDef::Record(sealed_def.clone()));
        u.scopes
            .canonical_type_defs
            .insert(sealed_qname, TypeDef::Record(sealed_def));
        u.push_session_dep_capture(Some("Checked".to_string()), None);
        let _ = u
            .instantiate_record_def("SealedRec", &span)
            .expect_err("sealed opaque record lookup must fail");
        let sealed_frame = u
            .pop_session_dep_capture()
            .expect("session dep capture frame must be present");
        let sealed_captured = sealed_frame.into_captured();
        assert!(
            sealed_captured.deps.is_empty() && sealed_captured.canonical_deps.is_empty(),
            "sealed opaque record lookup must not record local or canonical deps"
        );
    }

    fn collect_ast_type_decl_names(
        ast: &crate::construct::tree::AST,
        out: &mut BTreeSet<String>,
    ) {
        use crate::construct::tree::{Base, HandleArmKind, Sugar, AST};
        match ast {
            AST::Base(base) => match base {
                Base::TypeDecl(td) => {
                    out.insert(td.name.clone());
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs {
                        collect_ast_type_decl_names(&x.item, out);
                    }
                }
                Base::Record(fs)
                | Base::NominalRecord(_, fs)
                | Base::NominalRecordDefaults(_, fs) => {
                    for (_, v) in fs {
                        collect_ast_type_decl_names(&v.item, out);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    collect_ast_type_decl_names(&b.item, out);
                    for (_, v) in fs {
                        collect_ast_type_decl_names(&v.item, out);
                    }
                }
                Base::Field(e, _)
                | Base::Module(e, _)
                | Base::UnaryOp(_, e)
                | Base::TypeAscribe(e, _)
                | Base::Raise(e)
                | Base::Warn(e)
                | Base::Defer(e)
                | Base::Assign(_, e)
                | Base::DeclareMut(_, e)
                | Base::MutAssign(_, e) => collect_ast_type_decl_names(&e.item, out),
                Base::BinOp(_, l, r) | Base::Call(l, r) => {
                    collect_ast_type_decl_names(&l.item, out);
                    collect_ast_type_decl_names(&r.item, out);
                }
                Base::If(c, t, e) => {
                    collect_ast_type_decl_names(&c.item, out);
                    collect_ast_type_decl_names(&t.item, out);
                    collect_ast_type_decl_names(&e.item, out);
                }
                Base::Match(s, arms) => {
                    collect_ast_type_decl_names(&s.item, out);
                    for arm in arms {
                        if let Some(g) = &arm.guard {
                            collect_ast_type_decl_names(&g.item, out);
                        }
                        collect_ast_type_decl_names(&arm.body.item, out);
                    }
                }
                Base::Handle { body, arms, .. } => {
                    collect_ast_type_decl_names(&body.item, out);
                    for arm in arms {
                        if let HandleArmKind::Effect(e) = &arm.kind {
                            collect_ast_type_decl_names(&e.item, out);
                        }
                        if let Some(g) = &arm.guard {
                            collect_ast_type_decl_names(&g.item, out);
                        }
                        collect_ast_type_decl_names(&arm.body.item, out);
                    }
                }
                Base::Restart { body, arms } => {
                    collect_ast_type_decl_names(&body.item, out);
                    for arm in arms {
                        collect_ast_type_decl_names(&arm.body.item, out);
                    }
                }
                Base::Impl(decl) => {
                    for (_, _, body) in &decl.methods {
                        collect_ast_type_decl_names(&body.item, out);
                    }
                }
                Base::Wildcard
                | Base::Symbol(_)
                | Base::Label(_, _)
                | Base::Lit(_)
                | Base::Builtin(_)
                | Base::Effect(_, _)
                | Base::EffectAlias(_, _)
                | Base::Trait(_)
                | Base::Use(_)
                | Base::Pub(_)
                | Base::TypeUse(_) => {}
            },
            AST::Lambda(l) => collect_ast_type_decl_names(&l.body.item, out),
            AST::Sugar(sugar) => match sugar {
                Sugar::Group(e) | Sugar::TypeNot(e) => collect_ast_type_decl_names(&e.item, out),
                Sugar::Spread(Some(e)) => collect_ast_type_decl_names(&e.item, out),
                Sugar::Form(xs)
                | Sugar::TypeUnion(xs)
                | Sugar::PatternOr(xs)
                | Sugar::TypeIntersection(xs)
                | Sugar::TypeApp(_, xs) => {
                    for x in xs {
                        collect_ast_type_decl_names(&x.item, out);
                    }
                }
                Sugar::OpenRecord(fs) | Sugar::NominalOpenRecord(_, fs) => {
                    for (_, v) in fs {
                        collect_ast_type_decl_names(&v.item, out);
                    }
                }
                Sugar::As(a, b)
                | Sugar::Arrow(a, b)
                | Sugar::TypeConstrained(a, b)
                | Sugar::TypeHasFields(a, b)
                | Sugar::Is(a, b)
                | Sugar::Comp(a, b) => {
                    collect_ast_type_decl_names(&a.item, out);
                    collect_ast_type_decl_names(&b.item, out);
                }
                Sugar::Keyword(_) | Sugar::Spread(None) | Sugar::EffectRow(_) => {}
            },
        }
    }

    #[test]
    fn is_builtin_nominal_type_name_matches_all_prelude_and_std_declarations() {
        use crate::compiler::{Expander, Lexer, MacroModule, Parser, Reader};
        use crate::prelude::{StdMod, PRELUDE_SOURCE};

        let mut declared = BTreeSet::new();

        // Parse prelude first to capture prelude macros for stdlib expansion.
        let prelude_src = Source::builtin_std(PRELUDE_SOURCE, "<prelude>");
        let prelude_toks = Lexer::lex(prelude_src).expect("lex prelude");
        let prelude_tree = Reader::read(prelude_toks).expect("read prelude");
        let empty_macros = MacroModule::default();
        let (prelude_expanded, prelude_macros) =
            Expander::expand_with_env(prelude_tree, &empty_macros).expect("expand prelude");
        let mut prelude_syms = HashMap::new();
        let prelude_ast =
            Parser::parse_with_symbols(prelude_expanded, &mut prelude_syms).expect("parse prelude");
        collect_ast_type_decl_names(&prelude_ast.item, &mut declared);

        // Parse all 20 std.* modules and extract every TypeDecl name.
        assert_eq!(StdMod::ALL.len(), 20);
        for which in StdMod::ALL {
            let src = Source::builtin_std(which.raw_source(), which.submod_name());
            let toks = Lexer::lex(src).expect("lex std module");
            let tree = Reader::read(toks).expect("read std module");
            let (expanded, _) =
                Expander::expand_with_env(tree, &prelude_macros).expect("expand std module");
            let mut syms = HashMap::new();
            let ast = Parser::parse_with_symbols(expanded, &mut syms).expect("parse std module");
            collect_ast_type_decl_names(&ast.item, &mut declared);
        }

        let listed: BTreeSet<String> = BUILTIN_NOMINAL_TYPE_NAMES
            .iter()
            .map(|&s| String::from(s))
            .collect();
        assert_eq!(
            listed.len(),
            BUILTIN_NOMINAL_TYPE_NAMES.len(),
            "BUILTIN_NOMINAL_TYPE_NAMES must not contain duplicates"
        );
        assert_eq!(
            listed, declared,
            "is_builtin_nominal_type_name must exactly match all prelude and std.* type/record declarations"
        );

        for name in &declared {
            assert!(
                !name.starts_with("__") && !crate::common::is_reserved_builtin_type_name(name),
                "stdlib declaration `{}` should not overlap internal or reserved builtin names",
                name
            );
            assert!(
                is_builtin_nominal_type_name(name),
                "stdlib declaration `{}` must satisfy is_builtin_nominal_type_name",
                name
            );
        }
        assert!(is_builtin_nominal_type_name("__Internal"));
        for removed in [
            "Grammar-Trace",
            "Proc-Result",
            "Cli-Result",
            "Cli-Error",
            "Key-Code",
            "User-Custom",
        ] {
            assert!(
                !is_builtin_nominal_type_name(removed),
                "non-existent type `{}` must not be in is_builtin_nominal_type_name",
                removed
            );
        }
    }

    #[test]
    fn r10_m1_and_l3_bare_portable_type_expr_contract_and_shadowed_imported_patterns() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Register an outer alias whose target is a bare unqualified `Named("Pos", [])`.
        u.scopes.type_defs.insert(
            "Alias".to_string(),
            TypeDef::Alias {
                name: "Alias".to_string(),
                qualified_name: "Alias".to_string(),
                param_count: 0,
                target: PortableTypeExpr::Named("Pos".to_string(), Vec::new()),
            },
        );
        // Also register a benign outer `Pos = Int` in `scopes.type_defs` so a
        // regression that bypassed `local_env` would wrongly return `false`.
        u.scopes.type_defs.insert(
            "Pos".to_string(),
            TypeDef::Alias {
                name: "Pos".to_string(),
                qualified_name: "Pos".to_string(),
                param_count: 0,
                target: PortableTypeExpr::Int,
            },
        );

        let local_contract_decl = TypeDecl {
            name: "Pos".to_string(),
            params: Vec::new(),
            is_opaque: false,
            body: TypeDeclBody::Contract {
                base: Spanned::new(TypeExpr::Named("Int".to_string(), Vec::new()), span.clone()),
                predicate: Box::new(Spanned::new(
                    SST::Base(Base::Lit(crate::common::Lit::Unit)),
                    span.clone(),
                )),
                check_sym: UniqueSymbol(1),
                check_field_name: "__check_Pos".to_string(),
            },
        };
        let local_plain_decl = TypeDecl {
            name: "Pos".to_string(),
            params: Vec::new(),
            is_opaque: false,
            body: TypeDeclBody::Alias(Spanned::new(
                TypeExpr::Named("Int".to_string(), Vec::new()),
                span.clone(),
            )),
        };

        let bare_alias = PortableTypeExpr::Named("Alias".to_string(), Vec::new());
        let bare_pos = PortableTypeExpr::Named("Pos".to_string(), Vec::new());
        let bare_missing = PortableTypeExpr::Named("Missing".to_string(), Vec::new());

        // 1. Bare `PortableTypeExpr::Named("Pos", [])` resolves against block-local contract `Pos`.
        let mut contract_env = NonExpLocalEnv::default();
        contract_env
            .decls
            .insert("Pos", NonExpDecl::Local(&local_contract_decl));
        let mut budget = 1024;
        assert!(
            u.portable_type_expr_has_contract_budgeted(
                &bare_pos,
                &contract_env,
                true,
                0,
                &mut budget
            ),
            "R10-M1: bare Named(\"Pos\") must detect local contract in NonExpLocalEnv"
        );
        let mut budget = 1024;
        assert!(
            u.portable_type_expr_has_contract_budgeted(
                &bare_alias,
                &contract_env,
                true,
                0,
                &mut budget
            ),
            "R10-M1: outer Alias -> bare Named(\"Pos\") must detect local contract in NonExpLocalEnv"
        );

        // 2. Positive control: local plain `Pos = Int` is non-contracted.
        let mut plain_env = NonExpLocalEnv::default();
        plain_env
            .decls
            .insert("Pos", NonExpDecl::Local(&local_plain_decl));
        let mut budget = 1024;
        assert!(
            !u.portable_type_expr_has_contract_budgeted(
                &bare_pos,
                &plain_env,
                true,
                0,
                &mut budget
            ),
            "R10-M1: bare Named(\"Pos\") with local plain alias must report no contract"
        );
        let mut budget = 1024;
        assert!(
            !u.portable_type_expr_has_contract_budgeted(
                &bare_alias,
                &plain_env,
                true,
                0,
                &mut budget
            ),
            "R10-M1: outer Alias -> bare Named(\"Pos\") with local plain alias must report no contract"
        );

        // 3. Unresolved bare `PortableTypeExpr::Named("Missing", [])` fails closed.
        let mut budget = 1024;
        assert!(
            u.portable_type_expr_has_contract_budgeted(
                &bare_missing,
                &plain_env,
                true,
                0,
                &mut budget
            ),
            "R10-M1: unresolved bare Named(\"Missing\") must fail closed to contracted"
        );

        // 4. R10-L3: `pattern_is_non_expansive` must gate imported ctors and records
        //    when `has_shadowed_type` or `has_shadowed_ctor` is set.
        let imported_rec_def = TypeDef::Record(crate::compiler::unify::RecordDef {
            name: "Rec".to_string(),
            qualified_name: "Rec@root.m0".to_string(),
            param_count: 0,
            fields: Vec::new(),
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        let label_pat = Pattern::Label(
            "Mk".to_string(),
            Box::new(Spanned::new(Pattern::Wildcard, span.clone())),
        );
        let rec_pat = Pattern::Record {
            name: Some("Rec".to_string()),
            fields: Vec::new(),
            open: false,
        };

        let mut env = NonExpLocalEnv::default();
        env.ctors.insert(
            "Mk",
            NonExpCtor::Imported {
                payload: None,
                single_variant: true,
            },
        );
        env.decls
            .insert("Rec", NonExpDecl::Imported(&imported_rec_def));

        let mut budget = 1024;
        assert!(u.pattern_is_non_expansive(&label_pat, &env, 0, &mut budget));
        let mut budget = 1024;
        assert!(u.pattern_is_non_expansive(&rec_pat, &env, 0, &mut budget));

        env.has_shadowed_type = true;
        let mut budget = 1024;
        assert!(
            !u.pattern_is_non_expansive(&label_pat, &env, 0, &mut budget),
            "R10-L3: imported label pattern must fail closed when has_shadowed_type is true"
        );
        let mut budget = 1024;
        assert!(
            !u.pattern_is_non_expansive(&rec_pat, &env, 0, &mut budget),
            "R10-L3: imported record pattern must fail closed when has_shadowed_type is true"
        );

        env.has_shadowed_type = false;
        env.has_shadowed_ctor = true;
        let mut budget = 1024;
        assert!(
            !u.pattern_is_non_expansive(&label_pat, &env, 0, &mut budget),
            "R10-L3: imported label pattern must fail closed when has_shadowed_ctor is true"
        );
    }

    #[test]
    fn audit_r3_a_low_1_precharges_alias_target_and_record_fields_before_clone() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let meta = HoistMeta::default();
        let mut u = Unifier::new(&meta);

        // Build a large alias target (cost > 50).
        let big_target = PortableTypeExpr::Tuple((0..60).map(|_| PortableTypeExpr::Int).collect());
        u.scopes.canonical_type_defs.insert(
            "BigAlias".to_string(),
            TypeDef::Alias {
                name: "BigAlias".to_string(),
                qualified_name: "BigAlias".to_string(),
                param_count: 0,
                target: big_target,
            },
        );
        // Build a wide record (fields cost > 80).
        let wide_fields: Vec<(String, PortableTypeExpr)> = (0..50)
            .map(|i| (format!("f{}", i), PortableTypeExpr::Int))
            .collect();
        let wide_rec = TypeDef::Record(crate::compiler::unify::RecordDef {
            name: "WideRec".to_string(),
            qualified_name: "WideRec".to_string(),
            param_count: 0,
            fields: wide_fields,
            defaults: Arc::new(BTreeMap::new()),
            is_opaque: false,
            sealed: false,
            contract: None,
        });
        u.scopes
            .canonical_type_defs
            .insert("WideRec".to_string(), wide_rec.clone());
        u.scopes.type_defs.insert("WideRec".to_string(), wide_rec);

        // 1. `peel_alias_portable_type_expr` must fail closed before cloning `BigAlias.target`.
        let alias_ref = PortableTypeExpr::Named("BigAlias".to_string(), Vec::new());
        let mut tiny_budget = 10usize;
        let steps_before = u.limits.unify_steps;
        let err = u
            .peel_alias_portable_type_expr(&alias_ref, false, 0, &mut tiny_budget, &span)
            .expect_err("peel_alias_portable_type_expr must reject alias target exceeding budget");
        assert!(err.reason().contains("complexity limit"));
        assert!(u.limits.unify_steps > steps_before);

        // 2. `portable_type_expr_has_contract_anywhere` must fail closed before cloning `BigAlias.target`.
        let mut tiny_budget2 = 10usize;
        let err2 = u
            .portable_type_expr_has_contract_anywhere(&alias_ref, 0, &mut tiny_budget2, &span)
            .expect_err("portable_type_expr_has_contract_anywhere must reject alias target exceeding budget");
        assert!(err2.reason().contains("complexity limit"));

        // 3. `validate_portable_const_against_expected_pte` must fail closed before cloning `WideRec.fields`.
        let val = PortableConst::NominalRecord("WideRec".to_string(), Vec::new());
        let rec_ref = PortableTypeExpr::Named("WideRec".to_string(), Vec::new());
        let mut tiny_budget3 = 20usize;
        let err3 = u
            .validate_portable_const_against_expected_pte(
                &val,
                &rec_ref,
                "Outer",
                "x",
                0,
                &mut tiny_budget3,
                &span,
            )
            .expect_err("validate_portable_const_against_expected_pte must reject WideRec.fields exceeding budget");
        assert!(err3.reason().contains("complexity limit"));
    }
}
