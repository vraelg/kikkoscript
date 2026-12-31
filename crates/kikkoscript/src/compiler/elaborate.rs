//! Static dictionary-passing elaboration for single-parameter traits
//! (`trait` / `impl`).
//!
//! Runs immediately after [`Unifier`](crate::compiler::Unifier) produces a
//! [`TraitPlan`] and rewrites all trait declarations, `impl` blocks, trait
//! method references, and constrained polymorphic calls into plain immutable
//! KikkoScript records of functions and curried dictionary arguments.
//!
//! After this pass, zero `Base::Trait` or `Base::Impl` nodes remain in the
//! [`SST`], and bytecode compilation + VM execution require zero trait-specific
//! opcodes or mutable runtime dispatch tables.

use crate::{
    common::{
        Builtin,
        Lit,
        Span, Spanned,
    },
    compat::*,
    compiler::{
        interface::PortableConst,
        unify::{ContractKind, DictAccess, DictExpr, TraitPlan},
    },
    construct::{
        scope::Scope,
        symbol::UniqueSymbol,
        tree::{
            Base, HandleArmMatch, MatchArm, Pattern, RestartArm, ScopedHandle, ScopedHandleArm,
            ScopedLambda, ScopedModule, ScopedRestart, TypeDeclBody, SST,
        },
    },
};

/// Rewrites trait declarations, `impl` declarations, constrained bindings,
/// trait call sites, struct-variant ADT constructions/patterns, and lazy record
/// field projections in `sst` according to `plan`, then recomputes exact lexical
/// [`Scope`] local/capture tables across all scopes.
pub fn elaborate_traits(
    sst: Spanned<SST>,
    mut root_scope: Scope,
    plan: &mut TraitPlan,
    next_sym: &mut usize,
) -> (Spanned<SST>, Scope) {
    let mut rewritten = rewrite_sst(sst, plan, next_sym);
    if !plan.contract_defs.is_empty() {
        let mut later_contracts = HashSet::new();
        wrap_forward_exported_contracts(
            &mut rewritten,
            &plan.contract_defs,
            &mut later_contracts,
            next_sym,
        );
    }
    if plan.has_record_patterns {
        optimize_lazy_record_patterns(&mut rewritten, plan, next_sym);
    }
    recompute_root_scope(&mut rewritten, &mut root_scope);
    (rewritten, root_scope)
}

/// Wraps any forwarded enclosing-module boundary contract checker exported by a
/// nested `ScopedModule` before the enclosing `type` contract statement has
/// executed into a lazy 1-argument closure (`v -> check_sym v`) so the nested
/// module captures the shared upvalue cell without eagerly reading an
/// uninitialized local slot.
fn wrap_forward_exported_contracts(
    sst: &mut Spanned<SST>,
    contract_defs: &HashMap<UniqueSymbol, ContractKind>,
    later_contracts: &mut HashSet<UniqueSymbol>,
    next_sym: &mut usize,
) {
    let span = sst.span.clone();
    match &mut sst.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                let mut block_contracts: Vec<(usize, UniqueSymbol, bool)> = Vec::new();
                for (idx, stmt) in stmts.iter().enumerate() {
                    let found_sym = match &stmt.item {
                        SST::Base(Base::Assign(pat, _)) => match pat.item {
                            Pattern::Symbol(sym) if contract_defs.contains_key(&sym) => Some(sym),
                            _ => None,
                        },
                        SST::Base(Base::Block(inner)) => inner.iter().find_map(|s| {
                            if let SST::Base(Base::Assign(pat, _)) = &s.item {
                                if let Pattern::Symbol(sym) = pat.item {
                                    if contract_defs.contains_key(&sym) {
                                        return Some(sym);
                                    }
                                }
                            }
                            None
                        }),
                        _ => None,
                    };
                    if let Some(sym) = found_sym {
                        block_contracts.push((idx, sym, false));
                    }
                }
                if block_contracts.is_empty() {
                    for stmt in stmts {
                        wrap_forward_exported_contracts(
                            stmt,
                            contract_defs,
                            later_contracts,
                            next_sym,
                        );
                    }
                } else {
                    for &mut (_, sym, ref mut inserted) in &mut block_contracts {
                        *inserted = later_contracts.insert(sym);
                    }
                    let mut next_bc = 0usize;
                    for (i, stmt) in stmts.iter_mut().enumerate() {
                        wrap_forward_exported_contracts(
                            stmt,
                            contract_defs,
                            later_contracts,
                            next_sym,
                        );
                        if let Some(&(idx, sym, inserted)) = block_contracts.get(next_bc) {
                            if idx == i {
                                if inserted {
                                    later_contracts.remove(&sym);
                                }
                                next_bc += 1;
                            }
                        }
                    }
                }
            }
            Base::Assign(pat, rhs) => {
                let self_sym = match pat.item {
                    Pattern::Symbol(sym) if contract_defs.contains_key(&sym) => Some(sym),
                    _ => None,
                };
                let inserted = self_sym.is_some_and(|sym| later_contracts.insert(sym));
                wrap_forward_exported_contracts(rhs, contract_defs, later_contracts, next_sym);
                if inserted {
                    if let Some(sym) = self_sym {
                        later_contracts.remove(&sym);
                    }
                }
            }
            Base::DeclareMut(_, rhs) | Base::MutAssign(_, rhs) => {
                wrap_forward_exported_contracts(rhs, contract_defs, later_contracts, next_sym);
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    wrap_forward_exported_contracts(x, contract_defs, later_contracts, next_sym);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    wrap_forward_exported_contracts(v, contract_defs, later_contracts, next_sym);
                }
            }
            Base::RecordUpdate(base_e, fs) | Base::NominalRecordUpdate(_, base_e, fs) => {
                wrap_forward_exported_contracts(base_e, contract_defs, later_contracts, next_sym);
                for (_, v) in fs {
                    wrap_forward_exported_contracts(v, contract_defs, later_contracts, next_sym);
                }
            }
            Base::Field(e, _)
            | Base::Module(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e) => {
                wrap_forward_exported_contracts(e, contract_defs, later_contracts, next_sym);
            }
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                wrap_forward_exported_contracts(a, contract_defs, later_contracts, next_sym);
                wrap_forward_exported_contracts(b, contract_defs, later_contracts, next_sym);
            }
            Base::If(c, t, e) => {
                wrap_forward_exported_contracts(c, contract_defs, later_contracts, next_sym);
                wrap_forward_exported_contracts(t, contract_defs, later_contracts, next_sym);
                wrap_forward_exported_contracts(e, contract_defs, later_contracts, next_sym);
            }
            Base::Match(s, arms) => {
                wrap_forward_exported_contracts(s, contract_defs, later_contracts, next_sym);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        wrap_forward_exported_contracts(
                            g,
                            contract_defs,
                            later_contracts,
                            next_sym,
                        );
                    }
                    wrap_forward_exported_contracts(
                        &mut a.body,
                        contract_defs,
                        later_contracts,
                        next_sym,
                    );
                }
            }
            Base::Restart { body, arms } => {
                wrap_forward_exported_contracts(body, contract_defs, later_contracts, next_sym);
                for a in arms {
                    wrap_forward_exported_contracts(
                        &mut a.body,
                        contract_defs,
                        later_contracts,
                        next_sym,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                wrap_forward_exported_contracts(body, contract_defs, later_contracts, next_sym);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &mut a.kind {
                        wrap_forward_exported_contracts(
                            e,
                            contract_defs,
                            later_contracts,
                            next_sym,
                        );
                    }
                    if let Some(g) = &mut a.guard {
                        wrap_forward_exported_contracts(
                            g,
                            contract_defs,
                            later_contracts,
                            next_sym,
                        );
                    }
                    wrap_forward_exported_contracts(
                        &mut a.body,
                        contract_defs,
                        later_contracts,
                        next_sym,
                    );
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
            | Base::Impl(_)
            | Base::TypeDecl(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            wrap_forward_exported_contracts(&mut sl.body, contract_defs, later_contracts, next_sym);
        }
        SST::ScopedHandle(sh) => {
            wrap_forward_exported_contracts(&mut sh.body, contract_defs, later_contracts, next_sym);
            for a in &mut sh.arms {
                if let HandleArmMatch::Effect(e) = &mut a.matcher {
                    wrap_forward_exported_contracts(e, contract_defs, later_contracts, next_sym);
                }
                if let Some(g) = &mut a.guard {
                    wrap_forward_exported_contracts(g, contract_defs, later_contracts, next_sym);
                }
                wrap_forward_exported_contracts(
                    &mut a.body,
                    contract_defs,
                    later_contracts,
                    next_sym,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            wrap_forward_exported_contracts(&mut sr.body, contract_defs, later_contracts, next_sym);
            for a in &mut sr.arms {
                wrap_forward_exported_contracts(
                    &mut a.body,
                    contract_defs,
                    later_contracts,
                    next_sym,
                );
            }
        }
        SST::ScopedModule(sm) => {
            wrap_forward_exported_contracts(&mut sm.body, contract_defs, later_contracts, next_sym);
            if later_contracts.is_empty() {
                return;
            }
            let mut wrappers: Vec<Spanned<SST>> = Vec::new();
            for (_, sym) in &mut sm.exports {
                if later_contracts.contains(sym) {
                    let orig = *sym;
                    let fwd_sym = alloc_sym(next_sym);
                    let arg_sym = alloc_sym(next_sym);
                    *sym = fwd_sym;
                    let call = Spanned::new(
                        SST::Base(Base::call(
                            Spanned::new(SST::Base(Base::Symbol(orig)), span.clone()),
                            Spanned::new(SST::Base(Base::Symbol(arg_sym)), span.clone()),
                        )),
                        span.clone(),
                    );
                    let thunk = Spanned::new(
                        SST::ScopedLambda(Box::new(ScopedLambda::new(
                            Spanned::new(Pattern::Symbol(arg_sym), span.clone()),
                            call,
                            Scope::new(),
                        ))),
                        span.clone(),
                    );
                    wrappers.push(Spanned::new(
                        SST::Base(Base::assign(
                            Spanned::new(Pattern::Symbol(fwd_sym), span.clone()),
                            thunk,
                        )),
                        span.clone(),
                    ));
                }
            }
            if !wrappers.is_empty() {
                match &mut sm.body.item {
                    SST::Base(Base::Block(stmts)) => {
                        stmts.extend(wrappers);
                    }
                    _ => {
                        let prev_body = core::mem::replace(
                            sm.body.as_mut(),
                            Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                        );
                        let mut stmts = Vec::with_capacity(1 + wrappers.len());
                        stmts.push(prev_body);
                        stmts.extend(wrappers);
                        *sm.body = Spanned::new(SST::Base(Base::Block(stmts)), span);
                    }
                }
            }
        }
    }
}

/// Lowers struct-variant ADT record patterns (`Parse-Node { alias, rule }`,
/// `Circle { radius }`) into `Pattern::Label(ctor, Pattern::Record { name: None, fields })`
/// while recursively lowering nested subpatterns.
fn rewrite_pattern(
    pat: Spanned<Pattern<UniqueSymbol>>,
    plan: &TraitPlan,
) -> Spanned<Pattern<UniqueSymbol>> {
    use crate::construct::tree::PatternParts;
    let span = pat.span;
    match pat.item.into_parts() {
        PatternParts::Record { name, fields, open } => {
            let rewritten_fields: Vec<(String, Spanned<Pattern<UniqueSymbol>>)> = fields
                .into_iter()
                .map(|(k, sub)| (k, rewrite_pattern(sub, plan)))
                .collect();
            if let Some(ctor_name) = name {
                if plan.struct_variant_ctors.contains(&span.key()) {
                    let inner_rec = Spanned::new(
                        Pattern::Record {
                            name: None,
                            fields: rewritten_fields,
                            open,
                        },
                        span.clone(),
                    );
                    return Spanned::new(
                        Pattern::Label(ctor_name, Box::new(inner_rec)),
                        span,
                    );
                }
                return Spanned::new(
                    Pattern::Record {
                        name: Some(ctor_name),
                        fields: rewritten_fields,
                        open,
                    },
                    span,
                );
            }
            Spanned::new(
                Pattern::Record {
                    name: None,
                    fields: rewritten_fields,
                    open,
                },
                span,
            )
        }
        PatternParts::Label(tag, inner) => Spanned::new(
            Pattern::Label(tag, Box::new(rewrite_pattern(*inner, plan))),
            span,
        ),
        PatternParts::Typed(inner, ty) => Spanned::new(
            Pattern::Typed(Box::new(rewrite_pattern(*inner, plan)), ty),
            span,
        ),
        PatternParts::As(alias, inner) => Spanned::new(
            Pattern::As(alias, Box::new(rewrite_pattern(*inner, plan))),
            span,
        ),
        PatternParts::Tuple(xs) => Spanned::new(
            Pattern::Tuple(xs.into_iter().map(|p| rewrite_pattern(p, plan)).collect()),
            span,
        ),
        PatternParts::List { head, rest } => Spanned::new(
            Pattern::List {
                head: head.into_iter().map(|p| rewrite_pattern(p, plan)).collect(),
                rest: rest.map(|r| Box::new(rewrite_pattern(*r, plan))),
            },
            span,
        ),
        PatternParts::Or(alts) => Spanned::new(
            Pattern::Or(alts.into_iter().map(|a| rewrite_pattern(a, plan)).collect()),
            span,
        ),
        PatternParts::Wildcard => Spanned::new(Pattern::Wildcard, span),
        PatternParts::Symbol(s) => Spanned::new(Pattern::Symbol(s), span),
        PatternParts::Lit(l) => Spanned::new(Pattern::Lit(l), span),
    }
}

fn alloc_sym(next_sym: &mut usize) -> UniqueSymbol {
    let s = UniqueSymbol(*next_sym);
    *next_sym += 1;
    s
}

fn build_access_sst(access: &DictAccess, span: &Span) -> Spanned<SST> {
    match access {
        DictAccess::Local(sym) => Spanned::new(SST::Base(Base::Symbol(*sym)), span.clone()),
        DictAccess::ModulePath(root, path) => {
            let mut acc = Spanned::new(SST::Base(Base::Symbol(*root)), span.clone());
            for seg in path {
                acc = Spanned::new(SST::Base(Base::field(acc, seg.clone())), span.clone());
            }
            acc
        }
    }
}

fn build_eq_fn_sst(
    resolved: &DictExpr,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: &Span,
) -> Spanned<SST> {
    let a_sym = alloc_sym(next_sym);
    let b_sym = alloc_sym(next_sym);
    let cmp = build_inline_eq_sst(
        resolved,
        Spanned::new(SST::Base(Base::Symbol(a_sym)), span.clone()),
        Spanned::new(SST::Base(Base::Symbol(b_sym)), span.clone()),
        plan,
        next_sym,
        span,
    );
    let inner_lam = Spanned::new(
        SST::ScopedLambda(Box::new(ScopedLambda::new(
            Spanned::new(Pattern::Symbol(b_sym), span.clone()),
            cmp,
            Scope::new(),
        ))),
        span.clone(),
    );
    Spanned::new(
        SST::ScopedLambda(Box::new(ScopedLambda::new(
            Spanned::new(Pattern::Symbol(a_sym), span.clone()),
            inner_lam,
            Scope::new(),
        ))),
        span.clone(),
    )
}

fn build_inline_eq_sst(
    expr: &DictExpr,
    l: Spanned<SST>,
    r: Spanned<SST>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: &Span,
) -> Spanned<SST> {
    let resolved = plan.resolve_dict(expr);
    match resolved {
        DictExpr::CanonicalEq => Spanned::new(
            SST::Base(Base::binop(crate::construct::tree::BinOp::Equal, l, r)),
            span.clone(),
        ),
        DictExpr::SelfImplMethod(local_sym) => {
            let eq_fn = Spanned::new(SST::Base(Base::Symbol(local_sym)), span.clone());
            let partial = Spanned::new(SST::Base(Base::call(eq_fn, l)), span.clone());
            Spanned::new(SST::Base(Base::call(partial, r)), span.clone())
        }
        DictExpr::TupleEq(elem_dicts) => {
            if elem_dicts.is_empty() {
                let l_sym = alloc_sym(next_sym);
                let r_sym = alloc_sym(next_sym);
                return Spanned::new(
                    SST::Base(Base::Block(vec![
                        Spanned::new(
                            SST::Base(Base::assign(
                                Spanned::new(Pattern::Symbol(l_sym), span.clone()),
                                l,
                            )),
                            span.clone(),
                        ),
                        Spanned::new(
                            SST::Base(Base::assign(
                                Spanned::new(Pattern::Symbol(r_sym), span.clone()),
                                r,
                            )),
                            span.clone(),
                        ),
                        Spanned::new(SST::Base(Base::Lit(Lit::Boolean(true))), span.clone()),
                    ])),
                    span.clone(),
                );
            }
            let mut l_syms = Vec::with_capacity(elem_dicts.len());
            let mut r_syms = Vec::with_capacity(elem_dicts.len());
            for _ in 0..elem_dicts.len() {
                l_syms.push(alloc_sym(next_sym));
                r_syms.push(alloc_sym(next_sym));
            }
            let l_pat = Spanned::new(
                Pattern::Tuple(
                    l_syms
                        .iter()
                        .map(|&s| Spanned::new(Pattern::Symbol(s), span.clone()))
                        .collect(),
                ),
                span.clone(),
            );
            let r_pat = Spanned::new(
                Pattern::Tuple(
                    r_syms
                        .iter()
                        .map(|&s| Spanned::new(Pattern::Symbol(s), span.clone()))
                        .collect(),
                ),
                span.clone(),
            );
            let mut acc: Option<Spanned<SST>> = None;
            for i in (0..elem_dicts.len()).rev() {
                let cmp = build_inline_eq_sst(
                    &elem_dicts[i],
                    Spanned::new(SST::Base(Base::Symbol(l_syms[i])), span.clone()),
                    Spanned::new(SST::Base(Base::Symbol(r_syms[i])), span.clone()),
                    plan,
                    next_sym,
                    span,
                );
                acc = Some(match acc {
                    None => cmp,
                    Some(rest) => Spanned::new(
                        SST::Base(Base::if_expr(
                            cmp,
                            rest,
                            Spanned::new(SST::Base(Base::Lit(Lit::Boolean(false))), span.clone()),
                        )),
                        span.clone(),
                    ),
                });
            }
            Spanned::new(
                SST::Base(Base::Block(vec![
                    Spanned::new(SST::Base(Base::assign(l_pat, l)), span.clone()),
                    Spanned::new(SST::Base(Base::assign(r_pat, r)), span.clone()),
                    acc.unwrap(),
                ])),
                span.clone(),
            )
        }
        DictExpr::RecordEq(field_dicts) => {
            let l_sym = alloc_sym(next_sym);
            let r_sym = alloc_sym(next_sym);
            let stmt_l = Spanned::new(
                SST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(l_sym), span.clone()),
                    l,
                )),
                span.clone(),
            );
            let stmt_r = Spanned::new(
                SST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(r_sym), span.clone()),
                    r,
                )),
                span.clone(),
            );
            if field_dicts.is_empty() {
                return Spanned::new(
                    SST::Base(Base::Block(vec![
                        stmt_l,
                        stmt_r,
                        Spanned::new(SST::Base(Base::Lit(Lit::Boolean(true))), span.clone()),
                    ])),
                    span.clone(),
                );
            }
            let mut acc: Option<Spanned<SST>> = None;
            for (fname, fdict) in field_dicts.iter().rev() {
                let lf = Spanned::new(
                    SST::Base(Base::field(
                        Spanned::new(SST::Base(Base::Symbol(l_sym)), span.clone()),
                        fname.clone(),
                    )),
                    span.clone(),
                );
                let rf = Spanned::new(
                    SST::Base(Base::field(
                        Spanned::new(SST::Base(Base::Symbol(r_sym)), span.clone()),
                        fname.clone(),
                    )),
                    span.clone(),
                );
                let cmp = build_inline_eq_sst(fdict, lf, rf, plan, next_sym, span);
                acc = Some(match acc {
                    None => cmp,
                    Some(rest) => Spanned::new(
                        SST::Base(Base::if_expr(
                            cmp,
                            rest,
                            Spanned::new(SST::Base(Base::Lit(Lit::Boolean(false))), span.clone()),
                        )),
                        span.clone(),
                    ),
                });
            }
            Spanned::new(
                SST::Base(Base::Block(vec![stmt_l, stmt_r, acc.unwrap()])),
                span.clone(),
            )
        }
        other => {
            let dict_sst = build_dict_sst(&other, plan, next_sym, span);
            let eq_fn =
                Spanned::new(SST::Base(Base::field(dict_sst, "eq".to_string())), span.clone());
            let partial = Spanned::new(SST::Base(Base::call(eq_fn, l)), span.clone());
            Spanned::new(SST::Base(Base::call(partial, r)), span.clone())
        }
    }
}

fn build_dict_sst(
    expr: &DictExpr,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: &Span,
) -> Spanned<SST> {
    let resolved = plan.resolve_dict(expr);
    match resolved {
        DictExpr::ImplRef(access) => build_access_sst(&access, span),
        DictExpr::ImplApp(access, sub_args) => {
            let mut acc = build_access_sst(&access, span);
            for arg in &sub_args {
                let arg_sst = build_dict_sst(arg, plan, next_sym, span);
                acc = Spanned::new(SST::Base(Base::call(acc, arg_sst)), span.clone());
            }
            acc
        }
        DictExpr::LocalParam(sym) | DictExpr::SelfImplMethod(sym) => {
            Spanned::new(SST::Base(Base::Symbol(sym)), span.clone())
        }
        DictExpr::CanonicalEq | DictExpr::TupleEq(_) | DictExpr::RecordEq(_) => {
            let eq_fn = build_eq_fn_sst(&resolved, plan, next_sym, span);
            Spanned::new(
                SST::Base(Base::Record(vec![("eq".to_string(), eq_fn)])),
                span.clone(),
            )
        }
        DictExpr::Deferred(_) => Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
    }
}

fn wrap_with_dict_params(
    mut body: Spanned<SST>,
    param_syms: &[UniqueSymbol],
    span: &Span,
) -> Spanned<SST> {
    for &p_sym in param_syms.iter().rev() {
        let arg = Spanned::new(Pattern::Symbol(p_sym), span.clone());
        body = Spanned::new(
            SST::ScopedLambda(Box::new(ScopedLambda::new(arg, body, Scope::new()))),
            span.clone(),
        );
    }
    body
}

fn unwrap_single_symbol(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) => unwrap_single_symbol(&inner.item),
        _ => None,
    }
}

pub(crate) fn collect_pattern_syms(pat: &Pattern<UniqueSymbol>, out: &mut Vec<UniqueSymbol>) {
    match pat {
        Pattern::Symbol(sym) => out.push(*sym),
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pattern_syms(&inner.item, out);
        }
        Pattern::As(alias, inner) => {
            out.push(alias.item);
            collect_pattern_syms(&inner.item, out);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_syms(&x.item, out);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_syms(&x.item, out);
            }
            if let Some(r) = rest {
                collect_pattern_syms(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_syms(&p.item, out);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_syms(&first.item, out);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

/// Builds an in-place validation statement for `val_sym` that re-validates
/// any replacement supplied via `:use-value` restart so handlers can never
/// smuggle an unvalidated value past a boundary `where` contract (and fails
/// closed with a non-restartable `:std/contract-failed` if the replacement
/// still violates the predicate, preventing unbounded retry loops):
/// ```kk
/// val_sym = if (check val_sym) then
///   val_sym
/// else
///   restart do
///     raise (:std/contract-failed, { contract = "<name>", value = val_sym })
///   end with do
///     | :use-value __fixed ->
///       if (check __fixed) then
///         __fixed
///       else
///         raise (:std/contract-failed, {
///           contract = "<name>",
///           value = __fixed,
///           message = "Contract `:use-value` replacement failed `<name>`",
///         })
///   end
/// ```
fn build_contract_check_stmt(
    val_sym: UniqueSymbol,
    check_idx: usize,
    all_checks: &[crate::compiler::unify::ContractCheck],
    next_sym: &mut usize,
    span: &Span,
) -> Spanned<SST> {
    let check = &all_checks[check_idx];
    let recheck_prefix = &all_checks[..=check_idx];
    let contract_name = check.name.as_str();
    let check_fn = build_access_sst(&check.access, span);
    let cond = Spanned::new(
        SST::Base(Base::call(
            check_fn,
            Spanned::new(SST::Base(Base::Symbol(val_sym)), span.clone()),
        )),
        span.clone(),
    );
    let then_branch = Spanned::new(SST::Base(Base::Symbol(val_sym)), span.clone());

    let payload_rec = Spanned::new(
        SST::Base(Base::Record(vec![
            (
                "contract".to_string(),
                Spanned::new(
                    SST::Base(Base::Lit(Lit::String(contract_name.to_string()))),
                    span.clone(),
                ),
            ),
            (
                "value".to_string(),
                Spanned::new(SST::Base(Base::Symbol(val_sym)), span.clone()),
            ),
        ])),
        span.clone(),
    );
    let cond_val = Spanned::new(
        SST::Base(Base::Tuple(vec![
            Spanned::new(
                SST::Base(Base::Lit(Lit::Keyword("std/contract-failed".to_string()))),
                span.clone(),
            ),
            payload_rec,
        ])),
        span.clone(),
    );
    let raise_body = Spanned::new(SST::Base(Base::Raise(Box::new(cond_val))), span.clone());

    // Only emit a `:use-value` restart when EVERY contract in the entire
    // `all_checks` chain (before, at, and after `check_idx`) shares the exact
    // same runtime-verifiable ground scalar kind (`Int`, `Float`, `Rat`, `Bool`,
    // `String`, `Keyword`, `Bytes`, `()`). If any contract in the chain has
    // `scalar_kind == None` or a differing scalar kind, emit a direct
    // non-restartable `raise` for every check in the chain so `:use-value`
    // cannot smuggle an unverified closure, record, unsealed opaque value, or
    // out-of-domain scalar.
    let restart_scalar_kind = all_checks
        .first()
        .and_then(|c| c.scalar_kind)
        .filter(|&k| all_checks.iter().all(|req| req.scalar_kind == Some(k)));
    let else_branch = if let Some(scalar_kind) = restart_scalar_kind {
        let name_sym = alloc_sym(next_sym);
        let arg_sym = alloc_sym(next_sym);
        let fixed_sym = alloc_sym(next_sym);

        // Re-verify the entire contract prefix `recheck_prefix` (base contracts
        // through this contract) so `:use-value` cannot bypass an earlier base
        // `where` predicate in a nested contract chain like `type Pos-Even = Even where ...`.
        let mut verified_fixed = Spanned::new(SST::Base(Base::Symbol(fixed_sym)), span.clone());
        for req in recheck_prefix.iter().rev() {
            let recheck_cond = Spanned::new(
                SST::Base(Base::call(
                    build_access_sst(&req.access, span),
                    Spanned::new(SST::Base(Base::Symbol(fixed_sym)), span.clone()),
                )),
                span.clone(),
            );
            let reject_rec = Spanned::new(
                SST::Base(Base::Record(vec![
                    (
                        "contract".to_string(),
                        Spanned::new(
                            SST::Base(Base::Lit(Lit::String(req.name.clone()))),
                            span.clone(),
                        ),
                    ),
                    (
                        "value".to_string(),
                        Spanned::new(SST::Base(Base::Symbol(fixed_sym)), span.clone()),
                    ),
                    (
                        "message".to_string(),
                        Spanned::new(
                            SST::Base(Base::Lit(Lit::String(format!(
                                "Contract `:use-value` replacement failed `{}`",
                                req.name
                            )))),
                            span.clone(),
                        ),
                    ),
                ])),
                span.clone(),
            );
            let reject_cond_val = Spanned::new(
                SST::Base(Base::Tuple(vec![
                    Spanned::new(
                        SST::Base(Base::Lit(Lit::Keyword("std/contract-failed".to_string()))),
                        span.clone(),
                    ),
                    reject_rec,
                ])),
                span.clone(),
            );
            verified_fixed = Spanned::new(
                SST::Base(Base::if_expr(
                    recheck_cond,
                    verified_fixed,
                    Spanned::new(SST::Base(Base::Raise(Box::new(reject_cond_val))), span.clone()),
                )),
                span.clone(),
            );
        }

        // Guard the replacement's ground runtime type BEFORE running any contract
        // predicate on `__fixed` so wrong-type payloads fail closed cleanly.
        let type_cond = Spanned::new(
            SST::Base(Base::call(
                Spanned::new(
                    SST::Base(Base::Builtin(scalar_kind.predicate_builtin())),
                    span.clone(),
                ),
                Spanned::new(SST::Base(Base::Symbol(fixed_sym)), span.clone()),
            )),
            span.clone(),
        );
        let type_reject_rec = Spanned::new(
            SST::Base(Base::Record(vec![
                (
                    "contract".to_string(),
                    Spanned::new(
                        SST::Base(Base::Lit(Lit::String(contract_name.to_string()))),
                        span.clone(),
                    ),
                ),
                (
                    "value".to_string(),
                    Spanned::new(SST::Base(Base::Symbol(fixed_sym)), span.clone()),
                ),
                (
                    "message".to_string(),
                    Spanned::new(
                        SST::Base(Base::Lit(Lit::String(format!(
                            "Contract `:use-value` replacement has wrong runtime type for `{}`",
                            contract_name
                        )))),
                        span.clone(),
                    ),
                ),
            ])),
            span.clone(),
        );
        let type_reject_val = Spanned::new(
            SST::Base(Base::Tuple(vec![
                Spanned::new(
                    SST::Base(Base::Lit(Lit::Keyword("std/contract-failed".to_string()))),
                    span.clone(),
                ),
                type_reject_rec,
            ])),
            span.clone(),
        );
        verified_fixed = Spanned::new(
            SST::Base(Base::if_expr(
                type_cond,
                verified_fixed,
                Spanned::new(SST::Base(Base::Raise(Box::new(type_reject_val))), span.clone()),
            )),
            span.clone(),
        );

        Spanned::new(
            SST::ScopedRestart(Box::new(ScopedRestart {
                body: Box::new(raise_body),
                body_scope: Scope::new(),
                arms: vec![RestartArm {
                    name: "use-value".to_string(),
                    pattern: Spanned::new(Pattern::Symbol(fixed_sym), span.clone()),
                    body: verified_fixed,
                }],
                dispatch_scope: Scope::new(),
                name_sym,
                arg_sym,
            })),
            span.clone(),
        )
    } else {
        raise_body
    };

    let if_node = Spanned::new(
        SST::Base(Base::if_expr(cond, then_branch, else_branch)),
        span.clone(),
    );
    Spanned::new(
        SST::Base(Base::assign(
            Spanned::new(Pattern::Symbol(val_sym), span.clone()),
            if_node,
        )),
        span.clone(),
    )
}

/// Wraps an expression `expr` with an ordered chain of boundary contract checks.
fn wrap_contract_checks(
    expr: Spanned<SST>,
    checks: &[crate::compiler::unify::ContractCheck],
    next_sym: &mut usize,
    span: &Span,
) -> Spanned<SST> {
    if checks.is_empty() {
        return expr;
    }
    let val_sym = alloc_sym(next_sym);
    let mut stmts = Vec::with_capacity(checks.len() + 2);
    stmts.push(Spanned::new(
        SST::Base(Base::assign(
            Spanned::new(Pattern::Symbol(val_sym), span.clone()),
            expr,
        )),
        span.clone(),
    ));
    for idx in 0..checks.len() {
        stmts.push(build_contract_check_stmt(
            val_sym,
            idx,
            checks,
            next_sym,
            span,
        ));
    }
    stmts.push(Spanned::new(SST::Base(Base::Symbol(val_sym)), span.clone()));
    Spanned::new(SST::Base(Base::Block(stmts)), span.clone())
}

#[inline(never)]
fn rewrite_trait(
    decl: crate::construct::tree::TraitDecl<UniqueSymbol>,
    span: Span,
) -> Spanned<SST> {
    // Bind the trait marker and method placeholder symbols to `()`
    // so module export records include them cleanly for `use`.
    let mut stmts = Vec::with_capacity(decl.methods.len() + 2);
    stmts.push(Spanned::new(
        SST::Base(Base::assign(
            Spanned::new(Pattern::Symbol(decl.sym.item), decl.sym.span.clone()),
            Spanned::new(SST::Base(Base::Lit(Lit::Unit)), decl.sym.span),
        )),
        span.clone(),
    ));
    for m in decl.methods {
        stmts.push(Spanned::new(
            SST::Base(Base::assign(
                Spanned::new(Pattern::Symbol(m.sym.item), m.sym.span.clone()),
                Spanned::new(SST::Base(Base::Lit(Lit::Unit)), m.sym.span),
            )),
            span.clone(),
        ));
    }
    stmts.push(Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()));
    Spanned::new(SST::Base(Base::Block(stmts)), span)
}

#[inline(never)]
fn rewrite_impl(
    decl: crate::construct::tree::ImplDecl<Spanned<SST>, UniqueSymbol>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let info = plan.impl_info.get(&decl.dict_sym);
    let mut method_sym_map: HashMap<&str, UniqueSymbol> = HashMap::new();
    if let Some(info) = info {
        for (m_name, m_sym) in &info.method_syms {
            method_sym_map.insert(m_name.as_str(), *m_sym);
        }
    }

    let mut block_stmts = Vec::with_capacity(decl.methods.len() + 1);
    let mut record_fields = Vec::with_capacity(decl.methods.len());
    for (m_name, m_span, m_expr) in decl.methods {
        let rewritten_expr = rewrite_sst(m_expr, plan, next_sym);
        let m_local = method_sym_map
            .get(m_name.as_str())
            .copied()
            .unwrap_or_else(|| alloc_sym(next_sym));
        block_stmts.push(Spanned::new(
            SST::Base(Base::assign(
                Spanned::new(Pattern::Symbol(m_local), m_span.clone()),
                rewritten_expr,
            )),
            m_span.clone(),
        ));
        record_fields.push((
            m_name,
            Spanned::new(SST::Base(Base::Symbol(m_local)), m_span),
        ));
    }
    block_stmts.push(Spanned::new(
        SST::Base(Base::Record(record_fields)),
        span.clone(),
    ));
    let dict_body = Spanned::new(SST::Base(Base::Block(block_stmts)), span.clone());
    let dict_rhs = match info {
        Some(info) if !info.param_syms.is_empty() => {
            wrap_with_dict_params(dict_body, &info.param_syms, &span)
        }
        _ => dict_body,
    };
    Spanned::new(
        SST::Base(Base::assign(
            Spanned::new(Pattern::Symbol(decl.dict_sym), span.clone()),
            dict_rhs,
        )),
        span,
    )
}

#[inline(never)]
fn rewrite_type_decl(
    td: crate::construct::tree::TypeDecl<Spanned<SST>, UniqueSymbol>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    match td.body {
        TypeDeclBody::Contract {
            predicate,
            check_sym,
            ..
        } => {
            let pred_rewritten = rewrite_sst(*predicate, plan, next_sym);
            let check_rhs = if plan.contract_defs.get(&check_sym) == Some(&ContractKind::Regex) {
                let rx_sym = alloc_sym(next_sym);
                let s_sym = alloc_sym(next_sym);
                let match_call = Spanned::new(
                    SST::Base(Base::call(
                        Spanned::new(
                            SST::Base(Base::call(
                                Spanned::new(
                                    SST::Base(Base::Builtin(Builtin::RegexMatch)),
                                    span.clone(),
                                ),
                                Spanned::new(SST::Base(Base::Symbol(rx_sym)), span.clone()),
                            )),
                            span.clone(),
                        ),
                        Spanned::new(SST::Base(Base::Symbol(s_sym)), span.clone()),
                    )),
                    span.clone(),
                );
                let match_expr = Spanned::new(
                    SST::Base(Base::match_expr(
                        match_call,
                        vec![
                            MatchArm {
                                pattern: Spanned::new(
                                    Pattern::Label(
                                        "Some".to_string(),
                                        Box::new(Spanned::new(Pattern::Wildcard, span.clone())),
                                    ),
                                    span.clone(),
                                ),
                                guard: None,
                                body: Spanned::new(
                                    SST::Base(Base::Lit(Lit::Boolean(true))),
                                    span.clone(),
                                ),
                            },
                            MatchArm {
                                pattern: Spanned::new(Pattern::Wildcard, span.clone()),
                                guard: None,
                                body: Spanned::new(
                                    SST::Base(Base::Lit(Lit::Boolean(false))),
                                    span.clone(),
                                ),
                            },
                        ],
                    )),
                    span.clone(),
                );
                let checker_fn = Spanned::new(
                    SST::ScopedLambda(Box::new(ScopedLambda::new(
                        Spanned::new(Pattern::Symbol(s_sym), span.clone()),
                        match_expr,
                        Scope::new(),
                    ))),
                    span.clone(),
                );
                Spanned::new(
                    SST::Base(Base::Block(vec![
                        Spanned::new(
                            SST::Base(Base::assign(
                                Spanned::new(Pattern::Symbol(rx_sym), span.clone()),
                                pred_rewritten,
                            )),
                            span.clone(),
                        ),
                        checker_fn,
                    ])),
                    span.clone(),
                )
            } else {
                pred_rewritten
            };
            Spanned::new(
                SST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(check_sym), span.clone()),
                    check_rhs,
                )),
                span,
            )
        }
        TypeDeclBody::Record {
            fields,
            defaults: _,
            contract: Some(c),
        } => {
            let pred_rewritten = rewrite_sst(*c.predicate, plan, next_sym);
            let assign_stmt = Spanned::new(
                SST::Base(Base::assign(
                    Spanned::new(Pattern::Symbol(c.check_sym), span.clone()),
                    pred_rewritten,
                )),
                span.clone(),
            );
            let marker = Spanned::new(
                SST::Base(Base::TypeDecl(Box::new(crate::construct::tree::TypeDecl {
                    name: td.name,
                    params: td.params,
                    is_opaque: td.is_opaque,
                    body: TypeDeclBody::Record {
                        fields,
                        defaults: Vec::new(),
                        contract: None,
                    },
                }))),
                span.clone(),
            );
            Spanned::new(SST::Base(Base::Block(vec![marker, assign_stmt])), span)
        }
        other => Spanned::new(
            SST::Base(Base::TypeDecl(Box::new(crate::construct::tree::TypeDecl {
                name: td.name,
                params: td.params,
                is_opaque: td.is_opaque,
                body: other,
            }))),
            span,
        ),
    }
}

#[inline(never)]
fn rewrite_assign(
    pat: Spanned<Pattern<UniqueSymbol>>,
    rhs: Spanned<SST>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let pat_key = pat.span.key();
    let pat = rewrite_pattern(pat, plan);
    let mut rhs_rewritten = rewrite_sst(rhs, plan, next_sym);
    if let Some(checks) = plan.contract_assign_sites.get(&pat_key) {
        rhs_rewritten = wrap_contract_checks(rhs_rewritten, checks, next_sym, &span);
    }
    if let Some(sym) = unwrap_single_symbol(&pat.item) {
        if let Some(param_syms) = plan.fn_dict_params.get(&sym) {
            if !param_syms.is_empty() {
                if sst_references_sym(&rhs_rewritten, sym) {
                    let self_sym = alloc_sym(next_sym);
                    substitute_sym(&mut rhs_rewritten, sym, self_sym);
                    let rhs_span = rhs_rewritten.span.clone();
                    let inner_block = Spanned::new(
                        SST::Base(Base::Block(vec![
                            Spanned::new(
                                SST::Base(Base::assign(
                                    Spanned::new(Pattern::Symbol(self_sym), rhs_span.clone()),
                                    rhs_rewritten,
                                )),
                                rhs_span.clone(),
                            ),
                            Spanned::new(SST::Base(Base::Symbol(self_sym)), rhs_span),
                        ])),
                        span.clone(),
                    );
                    rhs_rewritten = wrap_with_dict_params(inner_block, param_syms, &span);
                } else {
                    rhs_rewritten = wrap_with_dict_params(rhs_rewritten, param_syms, &span);
                }
            }
        }
    }
    let single_sym_covered_by_assign =
        plan.contract_assign_sites.contains_key(&pat_key) && unwrap_single_symbol(&pat.item).is_some();
    if !single_sym_covered_by_assign {
        if let Some(site_checks) = plan
            .contract_compound_assign_sites
            .get(&pat_key)
            .filter(|v| !v.is_empty())
        {
            let mut tmp_pat = pat;
            let mut groups: Vec<Vec<(UniqueSymbol, UniqueSymbol)>> = Vec::new();
            let mut commit_entries: Vec<(UniqueSymbol, UniqueSymbol)> = Vec::new();
            rewrite_compound_pat_per_occ_temps(
                &mut tmp_pat.item,
                next_sym,
                &mut groups,
                &mut commit_entries,
            );
            let mut tmp_checks = Vec::new();
            let mut occ_to_commit_tmp: HashMap<UniqueSymbol, UniqueSymbol> = HashMap::new();
            for group in &groups {
                let mut merged: Vec<crate::compiler::unify::ContractCheck> = Vec::new();
                for (sym, _) in group {
                    if let Some((_, checks)) = site_checks.iter().find(|(s, _)| s == sym) {
                        merge_contract_checks(&mut merged, checks);
                    }
                }
                if !merged.is_empty() {
                    if let Some(&(_, primary_tmp)) = group.first() {
                        for idx in 0..merged.len() {
                            tmp_checks.push(build_contract_check_stmt(
                                primary_tmp,
                                idx,
                                &merged,
                                next_sym,
                                &span,
                            ));
                        }
                        for &(_, occ_tmp) in group {
                            occ_to_commit_tmp.insert(occ_tmp, primary_tmp);
                        }
                    }
                }
            }
            let mut stmts = Vec::with_capacity(1 + tmp_checks.len() + commit_entries.len() + 1);
            stmts.push(Spanned::new(
                SST::Base(Base::assign(tmp_pat, rhs_rewritten)),
                span.clone(),
            ));
            stmts.extend(tmp_checks);
            for (target_sym, occ_tmp) in commit_entries {
                let src_tmp = occ_to_commit_tmp
                    .get(&occ_tmp)
                    .copied()
                    .unwrap_or(occ_tmp);
                stmts.push(Spanned::new(
                    SST::Base(Base::assign(
                        Spanned::new(Pattern::Symbol(target_sym), span.clone()),
                        Spanned::new(SST::Base(Base::Symbol(src_tmp)), span.clone()),
                    )),
                    span.clone(),
                ));
            }
            stmts.push(Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()));
            return Spanned::new(SST::Base(Base::Block(stmts)), span);
        }
    }
    Spanned::new(SST::Base(Base::assign(pat, rhs_rewritten)), span)
}

fn merge_contract_checks(
    dst: &mut Vec<crate::compiler::unify::ContractCheck>,
    src: &[crate::compiler::unify::ContractCheck],
) {
    crate::compiler::unify::merge_contract_check_chains(dst, src, false);
}

/// Rewrites `pat` in place so each bound symbol occurrence receives its own
/// fresh temporary `UniqueSymbol`, collecting maximal whole-value `as`-alias
/// equivalence groups as `(orig_sym, occ_tmp)` pairs and left-to-right commit
/// entries. Distinct per-occurrence temps prevent programmatic duplicate-target
/// patterns from aliasing one temp slot.
fn rewrite_compound_pat_per_occ_temps(
    pat: &mut Pattern<UniqueSymbol>,
    next_sym: &mut usize,
    groups: &mut Vec<Vec<(UniqueSymbol, UniqueSymbol)>>,
    commits: &mut Vec<(UniqueSymbol, UniqueSymbol)>,
) {
    let mut cur_group = Vec::new();
    rewrite_compound_pat_per_occ_temps_inner(pat, next_sym, &mut cur_group, groups, commits);
    if !cur_group.is_empty() {
        groups.push(cur_group);
    }
}

fn rewrite_compound_pat_per_occ_temps_inner(
    pat: &mut Pattern<UniqueSymbol>,
    next_sym: &mut usize,
    cur_group: &mut Vec<(UniqueSymbol, UniqueSymbol)>,
    groups: &mut Vec<Vec<(UniqueSymbol, UniqueSymbol)>>,
    commits: &mut Vec<(UniqueSymbol, UniqueSymbol)>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            let orig = *sym;
            let tmp = alloc_sym(next_sym);
            *sym = tmp;
            cur_group.push((orig, tmp));
            commits.push((orig, tmp));
        }
        Pattern::As(alias, inner) => {
            let orig = alias.item;
            let tmp = alloc_sym(next_sym);
            alias.item = tmp;
            cur_group.push((orig, tmp));
            commits.push((orig, tmp));
            rewrite_compound_pat_per_occ_temps_inner(
                &mut inner.item,
                next_sym,
                cur_group,
                groups,
                commits,
            );
        }
        Pattern::Typed(inner, _) => {
            rewrite_compound_pat_per_occ_temps_inner(
                &mut inner.item,
                next_sym,
                cur_group,
                groups,
                commits,
            );
        }
        Pattern::Label(_, inner) => {
            if !cur_group.is_empty() {
                groups.push(core::mem::take(cur_group));
            }
            rewrite_compound_pat_per_occ_temps(&mut inner.item, next_sym, groups, commits);
        }
        Pattern::Tuple(elems) => {
            if !cur_group.is_empty() {
                groups.push(core::mem::take(cur_group));
            }
            for e in elems {
                rewrite_compound_pat_per_occ_temps(&mut e.item, next_sym, groups, commits);
            }
        }
        Pattern::List { head, rest } => {
            if !cur_group.is_empty() {
                groups.push(core::mem::take(cur_group));
            }
            for e in head {
                rewrite_compound_pat_per_occ_temps(&mut e.item, next_sym, groups, commits);
            }
            if let Some(r) = rest {
                rewrite_compound_pat_per_occ_temps(&mut r.item, next_sym, groups, commits);
            }
        }
        Pattern::Record { fields, .. } => {
            if !cur_group.is_empty() {
                groups.push(core::mem::take(cur_group));
            }
            for (_, p) in fields {
                rewrite_compound_pat_per_occ_temps(&mut p.item, next_sym, groups, commits);
            }
        }
        Pattern::Or(alts) => {
            if !cur_group.is_empty() {
                groups.push(core::mem::take(cur_group));
            }
            if let Some((first, rest)) = alts.split_first_mut() {
                let start = commits.len();
                rewrite_compound_pat_per_occ_temps(&mut first.item, next_sym, groups, commits);
                let mut local_map: HashMap<UniqueSymbol, UniqueSymbol> = HashMap::new();
                for &(orig, tmp) in &commits[start..] {
                    local_map.entry(orig).or_insert(tmp);
                }
                for alt in rest {
                    replace_pattern_syms(&mut alt.item, &local_map);
                }
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

/// Collects maximal whole-value `as`-alias equivalence groups in `pat` in
/// deterministic left-to-right order so boundary contracts run once per
/// equivalence group and all peer aliases receive the single validated value.
fn collect_pattern_alias_groups(
    pat: &Pattern<UniqueSymbol>,
    out: &mut Vec<Vec<UniqueSymbol>>,
) {
    let mut cur_group = Vec::new();
    collect_pattern_alias_groups_inner(pat, &mut cur_group, out);
    if !cur_group.is_empty() {
        out.push(cur_group);
    }
}

fn collect_pattern_alias_groups_inner(
    pat: &Pattern<UniqueSymbol>,
    cur_group: &mut Vec<UniqueSymbol>,
    out: &mut Vec<Vec<UniqueSymbol>>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if !cur_group.contains(sym) {
                cur_group.push(*sym);
            }
        }
        Pattern::As(alias, inner) => {
            if !cur_group.contains(&alias.item) {
                cur_group.push(alias.item);
            }
            collect_pattern_alias_groups_inner(&inner.item, cur_group, out);
        }
        Pattern::Typed(inner, _) => {
            collect_pattern_alias_groups_inner(&inner.item, cur_group, out);
        }
        Pattern::Label(_, inner) => {
            if !cur_group.is_empty() {
                out.push(core::mem::take(cur_group));
            }
            collect_pattern_alias_groups(&inner.item, out);
        }
        Pattern::Tuple(elems) => {
            if !cur_group.is_empty() {
                out.push(core::mem::take(cur_group));
            }
            for e in elems {
                collect_pattern_alias_groups(&e.item, out);
            }
        }
        Pattern::List { head, rest } => {
            if !cur_group.is_empty() {
                out.push(core::mem::take(cur_group));
            }
            for e in head {
                collect_pattern_alias_groups(&e.item, out);
            }
            if let Some(r) = rest {
                collect_pattern_alias_groups(&r.item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            if !cur_group.is_empty() {
                out.push(core::mem::take(cur_group));
            }
            for (_, p) in fields {
                collect_pattern_alias_groups(&p.item, out);
            }
        }
        Pattern::Or(alts) => {
            if !cur_group.is_empty() {
                out.push(core::mem::take(cur_group));
            }
            if let Some(first) = alts.first() {
                collect_pattern_alias_groups(&first.item, out);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn replace_pattern_syms(
    pat: &mut Pattern<UniqueSymbol>,
    map: &HashMap<UniqueSymbol, UniqueSymbol>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if let Some(&tmp) = map.get(sym) {
                *sym = tmp;
            }
        }
        Pattern::As(alias, inner) => {
            if let Some(&tmp) = map.get(&alias.item) {
                alias.item = tmp;
            }
            replace_pattern_syms(&mut inner.item, map);
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            replace_pattern_syms(&mut inner.item, map);
        }
        Pattern::Tuple(elems) | Pattern::Or(elems) => {
            for e in elems {
                replace_pattern_syms(&mut e.item, map);
            }
        }
        Pattern::List { head, rest } => {
            for e in head {
                replace_pattern_syms(&mut e.item, map);
            }
            if let Some(r) = rest {
                replace_pattern_syms(&mut r.item, map);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                replace_pattern_syms(&mut p.item, map);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

#[inline(never)]
fn rewrite_label(
    sym: UniqueSymbol,
    name: String,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    if let Some((ctor_name, checks)) = plan.contract_ctor_fn_sites.get(&span.key()) {
        let arg_sym = alloc_sym(next_sym);
        let checked_arg = wrap_contract_checks(
            Spanned::new(SST::Base(Base::Symbol(arg_sym)), span.clone()),
            checks,
            next_sym,
            &span,
        );
        let ctor_call = Spanned::new(
            SST::Base(Base::call(
                Spanned::new(
                    SST::Base(Base::Label(sym, ctor_name.clone())),
                    span.clone(),
                ),
                checked_arg,
            )),
            span.clone(),
        );
        Spanned::new(
            SST::ScopedLambda(Box::new(ScopedLambda::new(
                Spanned::new(Pattern::Symbol(arg_sym), span.clone()),
                ctor_call,
                Scope::new(),
            ))),
            span,
        )
    } else {
        Spanned::new(SST::Base(Base::Label(sym, name)), span)
    }
}

/// Rewrites pattern-bound symbols that carry runtime `where`-contract checks
/// into fresh raw temporary symbols and builds the sequence of validation +
/// alias-rebinding statements to prepend before executing the arm/lambda body
/// (or match arm guard).
fn lower_pattern_contract_checks(
    patterns: &mut [&mut Spanned<Pattern<UniqueSymbol>>],
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: &Span,
) -> Vec<Spanned<SST>> {
    let mut groups = Vec::new();
    for pat in patterns.iter() {
        collect_pattern_alias_groups(&pat.item, &mut groups);
    }
    let mut sym_to_raw: HashMap<UniqueSymbol, UniqueSymbol> = HashMap::new();
    let mut pre_checks = Vec::new();
    for group in &groups {
        let mut merged: Vec<crate::compiler::unify::ContractCheck> = Vec::new();
        for sym in group {
            if let Some(checks) = plan.contract_param_checks.get(sym) {
                merge_contract_checks(&mut merged, checks);
            }
        }
        if !merged.is_empty() {
            let mut raw_primary = None;
            for &peer in group {
                let raw = *sym_to_raw.entry(peer).or_insert_with(|| alloc_sym(next_sym));
                if raw_primary.is_none() {
                    raw_primary = Some(raw);
                }
            }
            if let Some(raw_sym) = raw_primary {
                for idx in 0..merged.len() {
                    pre_checks.push(build_contract_check_stmt(
                        raw_sym,
                        idx,
                        &merged,
                        next_sym,
                        span,
                    ));
                }
                for &peer in group {
                    pre_checks.push(Spanned::new(
                        SST::Base(Base::assign(
                            Spanned::new(Pattern::Symbol(peer), span.clone()),
                            Spanned::new(SST::Base(Base::Symbol(raw_sym)), span.clone()),
                        )),
                        span.clone(),
                    ));
                }
            }
        }
    }
    if !sym_to_raw.is_empty() {
        for pat in patterns.iter_mut() {
            replace_pattern_syms(&mut pat.item, &sym_to_raw);
        }
    }
    pre_checks
}

#[inline(never)]
fn rewrite_lambda(
    sl: ScopedLambda<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let mut body_rewritten = rewrite_sst(*sl.body, plan, next_sym);
    if let Some(checks) = plan.contract_return_sites.get(&span.key()) {
        body_rewritten = wrap_contract_checks(body_rewritten, checks, next_sym, &span);
    }
    let mut arg = rewrite_pattern(sl.arg, plan);
    let mut extra_args: Vec<Spanned<Pattern<UniqueSymbol>>> = sl
        .extra_args
        .into_iter()
        .map(|p| rewrite_pattern(p, plan))
        .collect();
    let mut pat_refs: Vec<&mut Spanned<Pattern<UniqueSymbol>>> =
        Vec::with_capacity(1 + extra_args.len());
    pat_refs.push(&mut arg);
    for extra in &mut extra_args {
        pat_refs.push(extra);
    }
    let pre_checks = lower_pattern_contract_checks(&mut pat_refs, plan, next_sym, &span);
    let final_body = if pre_checks.is_empty() {
        body_rewritten
    } else {
        let mut stmts = Vec::with_capacity(pre_checks.len() + 1);
        stmts.extend(pre_checks);
        stmts.push(body_rewritten);
        Spanned::new(SST::Base(Base::Block(stmts)), span.clone())
    };
    Spanned::new(
        SST::ScopedLambda(Box::new(ScopedLambda {
            arg,
            extra_args,
            body: Box::new(final_body),
            scope: sl.scope,
        })),
        span,
    )
}

#[inline(never)]
fn rewrite_symbol(
    sym: UniqueSymbol,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let site_key = (span.key(), sym);
    if let Some((method_name, dict_expr)) = plan.method_sites.get(&site_key) {
        let resolved = plan.resolve_dict(dict_expr);
        if let DictExpr::SelfImplMethod(local_sym) = resolved {
            return Spanned::new(SST::Base(Base::Symbol(local_sym)), span);
        }
        if method_name == "eq"
            && matches!(
                resolved,
                DictExpr::CanonicalEq | DictExpr::TupleEq(_) | DictExpr::RecordEq(_)
            )
        {
            return build_eq_fn_sst(&resolved, plan, next_sym, &span);
        }
        let dict_sst = build_dict_sst(&resolved, plan, next_sym, &span);
        return Spanned::new(
            SST::Base(Base::field(dict_sst, method_name.clone())),
            span,
        );
    }
    if let Some(dict_args) = plan.call_sites.get(&site_key) {
        let mut acc = Spanned::new(SST::Base(Base::Symbol(sym)), span.clone());
        for d in dict_args {
            let d_sst = build_dict_sst(d, plan, next_sym, &span);
            acc = Spanned::new(SST::Base(Base::call(acc, d_sst)), span.clone());
        }
        return acc;
    }
    Spanned::new(SST::Base(Base::Symbol(sym)), span)
}

#[inline(never)]
fn rewrite_field(
    rec: Spanned<SST>,
    field: String,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let field_key = span.key();
    if let Some((method_name, dict_expr)) = plan.field_method_sites.get(&field_key) {
        let resolved = plan.resolve_dict(dict_expr);
        if let DictExpr::SelfImplMethod(local_sym) = resolved {
            return Spanned::new(SST::Base(Base::Symbol(local_sym)), span);
        }
        if method_name == "eq"
            && matches!(
                resolved,
                DictExpr::CanonicalEq | DictExpr::TupleEq(_) | DictExpr::RecordEq(_)
            )
        {
            return build_eq_fn_sst(&resolved, plan, next_sym, &span);
        }
        let dict_sst = build_dict_sst(&resolved, plan, next_sym, &span);
        return Spanned::new(
            SST::Base(Base::field(dict_sst, method_name.clone())),
            span,
        );
    }
    let rec_rewritten = rewrite_sst(rec, plan, next_sym);
    let mut acc = Spanned::new(SST::Base(Base::field(rec_rewritten, field)), span.clone());
    if let Some(dict_args) = plan.field_call_sites.get(&field_key) {
        for d in dict_args {
            let d_sst = build_dict_sst(d, plan, next_sym, &span);
            acc = Spanned::new(SST::Base(Base::call(acc, d_sst)), span.clone());
        }
    }
    acc
}

#[inline(never)]
fn rewrite_vec(
    xs: Vec<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
) -> Vec<Spanned<SST>> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        out.push(rewrite_sst(x, plan, next_sym));
    }
    out
}

#[inline(never)]
fn rewrite_field_pairs(
    fs: Vec<(String, Spanned<SST>)>,
    plan: &TraitPlan,
    next_sym: &mut usize,
) -> Vec<(String, Spanned<SST>)> {
    let mut out = Vec::with_capacity(fs.len());
    for (k, v) in fs {
        out.push((k, rewrite_sst(v, plan, next_sym)));
    }
    out
}

fn lower_portable_const_to_sst(val: &PortableConst, span: &Span) -> Spanned<SST> {
    let item = match val {
        PortableConst::Unit => SST::Base(Base::Lit(Lit::Unit)),
        PortableConst::Bool(b) => SST::Base(Base::Lit(Lit::Boolean(*b))),
        PortableConst::Int(n) => SST::Base(Base::Lit(Lit::Integer(*n))),
        PortableConst::FloatBits(bits) => SST::Base(Base::Lit(Lit::Float(f64::from_bits(*bits)))),
        PortableConst::Rat(r) => SST::Base(Base::Lit(Lit::rat(*r))),
        PortableConst::String(s) => SST::Base(Base::Lit(Lit::String(s.clone()))),
        PortableConst::Keyword(k) => SST::Base(Base::Lit(Lit::Keyword(k.clone()))),
        PortableConst::BytesEmpty => SST::Base(Base::call(
            Spanned::new(SST::Base(Base::Builtin(Builtin::BytesEmpty)), span.clone()),
            Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
        )),
        PortableConst::Tuple(xs) => SST::Base(Base::Tuple(
            xs.iter()
                .map(|x| lower_portable_const_to_sst(x, span))
                .collect(),
        )),
        PortableConst::List(xs) => SST::Base(Base::List(
            xs.iter()
                .map(|x| lower_portable_const_to_sst(x, span))
                .collect(),
        )),
        PortableConst::Map(kvs) => {
            if kvs.is_empty() {
                SST::Base(Base::call(
                    Spanned::new(SST::Base(Base::Builtin(Builtin::MapEmpty)), span.clone()),
                    Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                ))
            } else {
                let pairs = kvs
                    .iter()
                    .map(|(k, v)| {
                        Spanned::new(
                            SST::Base(Base::Tuple(vec![
                                lower_portable_const_to_sst(k, span),
                                lower_portable_const_to_sst(v, span),
                            ])),
                            span.clone(),
                        )
                    })
                    .collect();
                SST::Base(Base::call(
                    Spanned::new(SST::Base(Base::Builtin(Builtin::MapFrom)), span.clone()),
                    Spanned::new(SST::Base(Base::List(pairs)), span.clone()),
                ))
            }
        }
        PortableConst::Set(xs) => {
            if xs.is_empty() {
                SST::Base(Base::call(
                    Spanned::new(SST::Base(Base::Builtin(Builtin::SetEmpty)), span.clone()),
                    Spanned::new(SST::Base(Base::Lit(Lit::Unit)), span.clone()),
                ))
            } else {
                let elems = xs
                    .iter()
                    .map(|x| lower_portable_const_to_sst(x, span))
                    .collect();
                SST::Base(Base::call(
                    Spanned::new(SST::Base(Base::Builtin(Builtin::SetFrom)), span.clone()),
                    Spanned::new(SST::Base(Base::List(elems)), span.clone()),
                ))
            }
        }
        PortableConst::Label(tag) => SST::Base(Base::Label(
            crate::compiler::compile::PORTABLE_CONST_LABEL_SYM,
            tag.clone(),
        )),
        PortableConst::CtorApp(tag, arg) => SST::Base(Base::call(
            Spanned::new(
                SST::Base(Base::Label(
                    crate::compiler::compile::PORTABLE_CONST_LABEL_SYM,
                    tag.clone(),
                )),
                span.clone(),
            ),
            lower_portable_const_to_sst(arg, span),
        )),
        PortableConst::StructVariant(tag, fs) => {
            let lowered_fs = fs
                .iter()
                .map(|(k, v)| (k.clone(), lower_portable_const_to_sst(v, span)))
                .collect();
            SST::Base(Base::call(
                Spanned::new(
                    SST::Base(Base::Label(
                        crate::compiler::compile::PORTABLE_CONST_LABEL_SYM,
                        tag.clone(),
                    )),
                    span.clone(),
                ),
                Spanned::new(SST::Base(Base::Record(lowered_fs)), span.clone()),
            ))
        }
        PortableConst::NominalRecord(_, fs) => {
            let lowered_fs = fs
                .iter()
                .map(|(k, v)| (k.clone(), lower_portable_const_to_sst(v, span)))
                .collect();
            SST::Base(Base::Record(lowered_fs))
        }
    };
    Spanned::new(item, span.clone())
}

#[inline(never)]
fn rewrite_nominal_record_defaults(
    name: String,
    fs: Vec<(String, Spanned<SST>)>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let mut fs_rewritten = rewrite_field_pairs(fs, plan, next_sym);
    let Some(defaults) = plan.record_default_sites.get(&span.key()) else {
        return Spanned::new(
            SST::Base(Base::NominalRecordDefaults(name, fs_rewritten)),
            span,
        );
    };
    fs_rewritten.reserve(defaults.len());
    for (fname, val) in defaults {
        fs_rewritten.push((fname.clone(), lower_portable_const_to_sst(val, &span)));
    }
    let node = Spanned::new(SST::Base(Base::NominalRecord(name, fs_rewritten)), span.clone());
    if let Some(checks) = plan.contract_ascribe_sites.get(&span.key()) {
        wrap_contract_checks(node, checks, next_sym, &span)
    } else {
        node
    }
}

#[inline(never)]
fn rewrite_nominal_record(
    name: String,
    fs: Vec<(String, Spanned<SST>)>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let fs_rewritten = rewrite_field_pairs(fs, plan, next_sym);
    if plan.struct_variant_ctors.contains(&span.key()) {
        let mut payload = Spanned::new(SST::Base(Base::Record(fs_rewritten)), span.clone());
        if let Some(checks) = plan.contract_ascribe_sites.get(&span.key()) {
            payload = wrap_contract_checks(payload, checks, next_sym, &span);
        }
        let ctor = Spanned::new(
            SST::Base(Base::Label(UniqueSymbol(0), name)),
            span.clone(),
        );
        return Spanned::new(SST::Base(Base::call(ctor, payload)), span);
    }
    let node = Spanned::new(SST::Base(Base::NominalRecord(name, fs_rewritten)), span.clone());
    if let Some(checks) = plan.contract_ascribe_sites.get(&span.key()) {
        wrap_contract_checks(node, checks, next_sym, &span)
    } else {
        node
    }
}

#[inline(never)]
fn rewrite_nominal_record_update(
    name: String,
    base: Spanned<SST>,
    fs: Vec<(String, Spanned<SST>)>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let b_rewritten = rewrite_sst(base, plan, next_sym);
    let fs_rewritten = rewrite_field_pairs(fs, plan, next_sym);
    let node = Spanned::new(
        SST::Base(Base::NominalRecordUpdate(name, Box::new(b_rewritten), fs_rewritten)),
        span.clone(),
    );
    if let Some(checks) = plan.contract_ascribe_sites.get(&span.key()) {
        wrap_contract_checks(node, checks, next_sym, &span)
    } else {
        node
    }
}

#[inline(never)]
fn rewrite_call(
    f: Spanned<SST>,
    a: Spanned<SST>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let f_rewritten = rewrite_sst(f, plan, next_sym);
    let mut a_rewritten = rewrite_sst(a, plan, next_sym);
    if let Some(checks) = plan.contract_ctor_arg_sites.get(&span.key()) {
        a_rewritten = wrap_contract_checks(a_rewritten, checks, next_sym, &span);
    }
    Spanned::new(SST::Base(Base::call(f_rewritten, a_rewritten)), span)
}

#[inline(never)]
fn rewrite_binop(
    op: crate::construct::tree::BinOp,
    l: Spanned<SST>,
    r: Spanned<SST>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let lr = rewrite_sst(l, plan, next_sym);
    let rr = rewrite_sst(r, plan, next_sym);
    if op == crate::construct::tree::BinOp::SmartMatch {
        if let Some(dict_expr) = plan.smartmatch_sites.get(&span.key()) {
            let resolved = plan.resolve_dict(dict_expr);
            let accepts_fn = if let DictExpr::SelfImplMethod(local_sym) = resolved {
                Spanned::new(SST::Base(Base::Symbol(local_sym)), span.clone())
            } else {
                let dict_sst = build_dict_sst(&resolved, plan, next_sym, &span);
                Spanned::new(SST::Base(Base::field(dict_sst, "accepts".to_string())), span.clone())
            };
            let partial = Spanned::new(SST::Base(Base::call(accepts_fn, rr)), span.clone());
            return Spanned::new(SST::Base(Base::call(partial, lr)), span);
        }
        if let Some(dict_expr) = plan.eq_sites.get(&span.key()) {
            let resolved = plan.resolve_dict(dict_expr);
            if !matches!(resolved, DictExpr::CanonicalEq) {
                return build_inline_eq_sst(&resolved, lr, rr, plan, next_sym, &span);
            }
        }
    }
    if matches!(
        op,
        crate::construct::tree::BinOp::Equal | crate::construct::tree::BinOp::NotEqual
    ) {
        if let Some(dict_expr) = plan.eq_sites.get(&span.key()) {
            let resolved = plan.resolve_dict(dict_expr);
            if !matches!(resolved, DictExpr::CanonicalEq) {
                let eq_res = build_inline_eq_sst(&resolved, lr, rr, plan, next_sym, &span);
                return if op == crate::construct::tree::BinOp::NotEqual {
                    Spanned::new(
                        SST::Base(Base::if_expr(
                            eq_res,
                            Spanned::new(SST::Base(Base::Lit(Lit::Boolean(false))), span.clone()),
                            Spanned::new(SST::Base(Base::Lit(Lit::Boolean(true))), span.clone()),
                        )),
                        span,
                    )
                } else {
                    eq_res
                };
            }
        }
    }
    Spanned::new(SST::Base(Base::binop(op, lr, rr)), span)
}

#[inline(never)]
fn rewrite_if(
    c: Spanned<SST>,
    t: Spanned<SST>,
    e: Spanned<SST>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let cr = rewrite_sst(c, plan, next_sym);
    let tr = rewrite_sst(t, plan, next_sym);
    let er = rewrite_sst(e, plan, next_sym);
    Spanned::new(SST::Base(Base::if_expr(cr, tr, er)), span)
}

#[inline(never)]
fn rewrite_match(
    s: Spanned<SST>,
    arms: Vec<MatchArm<Spanned<SST>, UniqueSymbol>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let sr = rewrite_sst(s, plan, next_sym);
    let mut out = Vec::with_capacity(arms.len());
    for a in arms {
        let mut pattern = rewrite_pattern(a.pattern, plan);
        let arm_span = pattern.span.clone();
        let pre_checks =
            lower_pattern_contract_checks(&mut [&mut pattern], plan, next_sym, &arm_span);
        let mut guard = a.guard.map(|g| rewrite_sst(g, plan, next_sym));
        let mut body = rewrite_sst(a.body, plan, next_sym);
        if !pre_checks.is_empty() {
            if let Some(g) = guard.take() {
                let g_span = g.span.clone();
                let mut stmts = Vec::with_capacity(pre_checks.len() + 1);
                stmts.extend(pre_checks);
                stmts.push(g);
                guard = Some(Spanned::new(SST::Base(Base::Block(stmts)), g_span));
            } else {
                let b_span = body.span.clone();
                let mut stmts = Vec::with_capacity(pre_checks.len() + 1);
                stmts.extend(pre_checks);
                stmts.push(body);
                body = Spanned::new(SST::Base(Base::Block(stmts)), b_span);
            }
        }
        out.push(MatchArm {
            pattern,
            guard,
            body,
        });
    }
    Spanned::new(SST::Base(Base::match_expr(sr, out)), span)
}

#[inline(never)]
fn rewrite_type_ascribe(
    e: Spanned<SST>,
    ty: Spanned<crate::construct::tree::TypeExpr>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let mut inner = rewrite_sst(e, plan, next_sym);
    if let Some(checks) = plan.contract_ascribe_sites.get(&span.key()) {
        inner = wrap_contract_checks(inner, checks, next_sym, &span);
    }
    Spanned::new(
        SST::Base(Base::TypeAscribe(Box::new(inner), Box::new(ty))),
        span,
    )
}

#[inline(never)]
fn rewrite_restart(
    body: Spanned<SST>,
    arms: Vec<RestartArm<Spanned<SST>, UniqueSymbol>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let br = rewrite_sst(body, plan, next_sym);
    let mut out = Vec::with_capacity(arms.len());
    for a in arms {
        out.push(RestartArm {
            name: a.name,
            pattern: rewrite_pattern(a.pattern, plan),
            body: rewrite_sst(a.body, plan, next_sym),
        });
    }
    Spanned::new(
        SST::Base(Base::Restart {
            body: Box::new(br),
            arms: out,
        }),
        span,
    )
}

#[inline(never)]
fn rewrite_handle(
    body: Spanned<SST>,
    arms: Vec<crate::construct::tree::HandleArm<Spanned<SST>, UniqueSymbol>>,
    cap_binding: Option<Spanned<UniqueSymbol>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let br = rewrite_sst(body, plan, next_sym);
    let mut out = Vec::with_capacity(arms.len());
    for a in arms {
        out.push(crate::construct::tree::HandleArm {
            kind: match a.kind {
                crate::construct::tree::HandleArmKind::Effect(e) => {
                    crate::construct::tree::HandleArmKind::Effect(rewrite_sst(e, plan, next_sym))
                }
                other => other,
            },
            pattern: rewrite_pattern(a.pattern, plan),
            guard: a.guard.map(|g| rewrite_sst(g, plan, next_sym)),
            body: rewrite_sst(a.body, plan, next_sym),
        });
    }
    Spanned::new(
        SST::Base(Base::Handle {
            body: Box::new(br),
            arms: out,
            cap_binding: cap_binding.map(Box::new),
        }),
        span,
    )
}

#[inline(never)]
fn rewrite_scoped_handle(
    sh: ScopedHandle<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let br = rewrite_sst(*sh.body, plan, next_sym);
    let mut out = Vec::with_capacity(sh.arms.len());
    for a in sh.arms {
        out.push(ScopedHandleArm {
            matcher: match a.matcher {
                HandleArmMatch::Effect(e) => {
                    HandleArmMatch::Effect(rewrite_sst(e, plan, next_sym))
                }
                other => other,
            },
            pattern: rewrite_pattern(a.pattern, plan),
            guard: a.guard.map(|g| rewrite_sst(g, plan, next_sym)),
            body: rewrite_sst(a.body, plan, next_sym),
        });
    }
    Spanned::new(
        SST::ScopedHandle(Box::new(ScopedHandle {
            body: Box::new(br),
            body_scope: sh.body_scope,
            arms: out,
            dispatch_scope: sh.dispatch_scope,
            raised_eff_sym: sh.raised_eff_sym,
            payload_sym: sh.payload_sym,
            cap_sym: sh.cap_sym,
            decline_sym: sh.decline_sym,
        })),
        span,
    )
}

#[inline(never)]
fn rewrite_scoped_restart(
    sr: ScopedRestart<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    let br = rewrite_sst(*sr.body, plan, next_sym);
    let mut out = Vec::with_capacity(sr.arms.len());
    for a in sr.arms {
        out.push(RestartArm {
            name: a.name,
            pattern: rewrite_pattern(a.pattern, plan),
            body: rewrite_sst(a.body, plan, next_sym),
        });
    }
    Spanned::new(
        SST::ScopedRestart(Box::new(ScopedRestart {
            body: Box::new(br),
            body_scope: sr.body_scope,
            arms: out,
            dispatch_scope: sr.dispatch_scope,
            name_sym: sr.name_sym,
            arg_sym: sr.arg_sym,
        })),
        span,
    )
}

#[inline(never)]
fn rewrite_sst(sst: Spanned<SST>, plan: &TraitPlan, next_sym: &mut usize) -> Spanned<SST> {
    use crate::construct::tree::SstParts;
    let span = sst.span;
    match sst.item.into_parts() {
        SstParts::Base(base) => rewrite_sst_base(base, plan, next_sym, span),
        SstParts::ScopedLambda(sl) => rewrite_lambda(*sl, plan, next_sym, span),
        SstParts::ScopedDefer(sd) => rewrite_scoped_defer(*sd, plan, next_sym, span),
        SstParts::ScopedModule(sm) => rewrite_scoped_module(*sm, plan, next_sym, span),
        SstParts::ScopedHandle(sh) => rewrite_scoped_handle(*sh, plan, next_sym, span),
        SstParts::ScopedRestart(sr) => rewrite_scoped_restart(*sr, plan, next_sym, span),
    }
}

#[inline(never)]
fn rewrite_scoped_defer(
    sd: ScopedLambda<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    Spanned::new(
        SST::ScopedDefer(Box::new(ScopedLambda {
            arg: sd.arg,
            extra_args: sd.extra_args,
            body: Box::new(rewrite_sst(*sd.body, plan, next_sym)),
            scope: sd.scope,
        })),
        span,
    )
}

#[inline(never)]
fn rewrite_scoped_module(
    sm: ScopedModule<Spanned<SST>>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    Spanned::new(
        SST::ScopedModule(Box::new(ScopedModule {
            body: Box::new(rewrite_sst(*sm.body, plan, next_sym)),
            scope: sm.scope,
            exports: sm.exports,
            type_exports: sm.type_exports,
        })),
        span,
    )
}

#[inline(never)]
fn rewrite_sst_base(
    base: Base<Spanned<SST>, UniqueSymbol>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    match base {
        Base::Assign(pat, rhs) => rewrite_assign(*pat, *rhs, plan, next_sym, span),
        Base::Symbol(sym) => rewrite_symbol(sym, plan, next_sym, span),
        Base::Field(rec, field) => rewrite_field(*rec, field, plan, next_sym, span),
        Base::Block(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for stmt in xs {
                let is_contracted_record = matches!(
                    &stmt.item,
                    SST::Base(Base::TypeDecl(td))
                        if matches!(
                            &td.body,
                            TypeDeclBody::Record {
                                contract: Some(_),
                                ..
                            }
                        )
                );
                let mut rewritten = rewrite_sst(stmt, plan, next_sym);
                if is_contracted_record {
                    if let SST::Base(Base::Block(ref mut inner)) = rewritten.item {
                        out.extend(core::mem::take(inner));
                        continue;
                    }
                }
                out.push(rewritten);
            }
            Spanned::new(SST::Base(Base::Block(out)), span)
        }
        Base::Tuple(xs) => Spanned::new(
            SST::Base(Base::Tuple(rewrite_vec(xs, plan, next_sym))),
            span,
        ),
        Base::List(xs) => Spanned::new(
            SST::Base(Base::List(rewrite_vec(xs, plan, next_sym))),
            span,
        ),
        Base::Record(fs) => Spanned::new(
            SST::Base(Base::Record(rewrite_field_pairs(fs, plan, next_sym))),
            span,
        ),
        Base::Call(f, a) => rewrite_call(*f, *a, plan, next_sym, span),
        Base::BinOp(op, l, r) => rewrite_binop(op, *l, *r, plan, next_sym, span),
        Base::If(c, t, e) => rewrite_if(*c, *t, *e, plan, next_sym, span),
        Base::Match(s, arms) => rewrite_match(*s, arms, plan, next_sym, span),
        Base::Label(sym, name) => rewrite_label(sym, name, plan, next_sym, span),
        other @ (Base::Wildcard
        | Base::Lit(_)
        | Base::Effect(_, _)
        | Base::EffectAlias(_, _)
        | Base::Builtin(_)
        | Base::Use(_)
        | Base::Pub(_)) => Spanned::new(SST::Base(other), span),
        other => rewrite_sst_base_other(other, plan, next_sym, span),
    }
}

#[inline(never)]
fn rewrite_sst_base_other(
    base: Base<Spanned<SST>, UniqueSymbol>,
    plan: &TraitPlan,
    next_sym: &mut usize,
    span: Span,
) -> Spanned<SST> {
    match base {
        Base::Trait(decl) => rewrite_trait(*decl, span),
        Base::Impl(decl) => rewrite_impl(*decl, plan, next_sym, span),
        Base::TypeDecl(td) => rewrite_type_decl(*td, plan, next_sym, span),
        Base::NominalRecord(name, fs) => rewrite_nominal_record(name, fs, plan, next_sym, span),
        Base::NominalRecordDefaults(name, fs) => {
            rewrite_nominal_record_defaults(name, fs, plan, next_sym, span)
        }
        Base::RecordUpdate(b, fs) => Spanned::new(
            SST::Base(Base::RecordUpdate(
                Box::new(rewrite_sst(*b, plan, next_sym)),
                rewrite_field_pairs(fs, plan, next_sym),
            )),
            span,
        ),
        Base::NominalRecordUpdate(name, b, fs) => {
            rewrite_nominal_record_update(name, *b, fs, plan, next_sym, span)
        }
        Base::UnaryOp(op, e) => Spanned::new(
            SST::Base(Base::unary_op(op, rewrite_sst(*e, plan, next_sym))),
            span,
        ),
        Base::TypeAscribe(e, ty) => rewrite_type_ascribe(*e, *ty, plan, next_sym, span),
        Base::Raise(e) => Spanned::new(
            SST::Base(Base::Raise(Box::new(rewrite_sst(*e, plan, next_sym)))),
            span,
        ),
        Base::Warn(e) => Spanned::new(
            SST::Base(Base::Warn(Box::new(rewrite_sst(*e, plan, next_sym)))),
            span,
        ),
        Base::Defer(e) => Spanned::new(
            SST::Base(Base::Defer(Box::new(rewrite_sst(*e, plan, next_sym)))),
            span,
        ),
        Base::Module(e, private_by_default) => Spanned::new(
            SST::Base(Base::Module(
                Box::new(rewrite_sst(*e, plan, next_sym)),
                private_by_default,
            )),
            span,
        ),
        Base::TypeUse(tu) => {
            let (module_expr, imports) = *tu;
            Spanned::new(
                SST::Base(Base::TypeUse(Box::new((
                    rewrite_sst(module_expr, plan, next_sym),
                    imports,
                )))),
                span,
            )
        }
        Base::DeclareMut(p, e) => Spanned::new(
            SST::Base(Base::declare_mut(
                rewrite_pattern(*p, plan),
                rewrite_sst(*e, plan, next_sym),
            )),
            span,
        ),
        Base::MutAssign(p, e) => Spanned::new(
            SST::Base(Base::mut_assign(
                rewrite_pattern(*p, plan),
                rewrite_sst(*e, plan, next_sym),
            )),
            span,
        ),
        Base::Restart { body, arms } => rewrite_restart(*body, arms, plan, next_sym, span),
        Base::Handle {
            body,
            arms,
            cap_binding,
        } => rewrite_handle(
            *body,
            arms,
            cap_binding.map(|b| *b),
            plan,
            next_sym,
            span,
        ),
        _ => unreachable!("handled in rewrite_sst_base"),
    }
}

fn sst_references_sym(sst: &Spanned<SST>, target: UniqueSymbol) -> bool {
    match &sst.item {
        SST::Base(base) => match base {
            Base::Symbol(s) => *s == target,
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => false,
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => sst_references_sym(predicate, target),
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => sst_references_sym(&c.predicate, target),
                _ => false,
            },
            Base::Impl(d) => d.methods.iter().any(|(_, _, e)| sst_references_sym(e, target)),
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                xs.iter().any(|x| sst_references_sym(x, target))
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                fs.iter().any(|(_, v)| sst_references_sym(v, target))
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                sst_references_sym(b, target)
                    || fs.iter().any(|(_, v)| sst_references_sym(v, target))
            }
            Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Module(e, _)
            | Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e) => sst_references_sym(e, target),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                sst_references_sym(a, target) || sst_references_sym(b, target)
            }
            Base::If(c, t, e) => {
                sst_references_sym(c, target)
                    || sst_references_sym(t, target)
                    || sst_references_sym(e, target)
            }
            Base::Match(s, arms) => {
                sst_references_sym(s, target)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| sst_references_sym(g, target))
                            || sst_references_sym(&a.body, target)
                    })
            }
            Base::Restart { body, arms } => {
                sst_references_sym(body, target)
                    || arms.iter().any(|a| sst_references_sym(&a.body, target))
            }
            Base::Handle { body, arms, .. } => {
                sst_references_sym(body, target)
                    || arms.iter().any(|a| {
                        matches!(&a.kind, crate::construct::tree::HandleArmKind::Effect(e) if sst_references_sym(e, target))
                            || a.guard.as_ref().is_some_and(|g| sst_references_sym(g, target))
                            || sst_references_sym(&a.body, target)
                    })
            }
        },
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => sst_references_sym(&sl.body, target),
        SST::ScopedModule(sm) => sst_references_sym(&sm.body, target),
        SST::ScopedHandle(sh) => {
            sst_references_sym(&sh.body, target)
                || sh.arms.iter().any(|a| {
                    matches!(&a.matcher, HandleArmMatch::Effect(e) if sst_references_sym(e, target))
                        || a.guard.as_ref().is_some_and(|g| sst_references_sym(g, target))
                        || sst_references_sym(&a.body, target)
                })
        }
        SST::ScopedRestart(sr) => {
            sst_references_sym(&sr.body, target)
                || sr.arms.iter().any(|a| sst_references_sym(&a.body, target))
        }
    }
}

fn substitute_sym(sst: &mut Spanned<SST>, from: UniqueSymbol, to: UniqueSymbol) {
    match &mut sst.item {
        SST::Base(base) => match base {
            Base::Symbol(s) => {
                if *s == from {
                    *s = to;
                }
            }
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
            Base::TypeDecl(td) => match &mut td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    substitute_sym(predicate, from, to);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    substitute_sym(&mut c.predicate, from, to);
                }
                _ => {}
            },
            Base::Impl(d) => {
                for (_, _, e) in &mut d.methods {
                    substitute_sym(e, from, to);
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    substitute_sym(x, from, to);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    substitute_sym(v, from, to);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                substitute_sym(b, from, to);
                for (_, v) in fs {
                    substitute_sym(v, from, to);
                }
            }
            Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Module(e, _)
            | Base::Assign(_, e)
            | Base::DeclareMut(_, e)
            | Base::MutAssign(_, e) => substitute_sym(e, from, to),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                substitute_sym(a, from, to);
                substitute_sym(b, from, to);
            }
            Base::If(c, t, e) => {
                substitute_sym(c, from, to);
                substitute_sym(t, from, to);
                substitute_sym(e, from, to);
            }
            Base::Match(s, arms) => {
                substitute_sym(s, from, to);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        substitute_sym(g, from, to);
                    }
                    substitute_sym(&mut a.body, from, to);
                }
            }
            Base::Restart { body, arms } => {
                substitute_sym(body, from, to);
                for a in arms {
                    substitute_sym(&mut a.body, from, to);
                }
            }
            Base::Handle { body, arms, .. } => {
                substitute_sym(body, from, to);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(e) = &mut a.kind {
                        substitute_sym(e, from, to);
                    }
                    if let Some(g) = &mut a.guard {
                        substitute_sym(g, from, to);
                    }
                    substitute_sym(&mut a.body, from, to);
                }
            }
        },
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => substitute_sym(&mut sl.body, from, to),
        SST::ScopedModule(sm) => substitute_sym(&mut sm.body, from, to),
        SST::ScopedHandle(sh) => {
            substitute_sym(&mut sh.body, from, to);
            for a in &mut sh.arms {
                if let HandleArmMatch::Effect(e) = &mut a.matcher {
                    substitute_sym(e, from, to);
                }
                if let Some(g) = &mut a.guard {
                    substitute_sym(g, from, to);
                }
                substitute_sym(&mut a.body, from, to);
            }
        }
        SST::ScopedRestart(sr) => {
            substitute_sym(&mut sr.body, from, to);
            for a in &mut sr.arms {
                substitute_sym(&mut a.body, from, to);
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Exact Bottom-Up Lexical Scope Recomputation
// -----------------------------------------------------------------------------

fn recompute_root_scope(sst: &mut Spanned<SST>, root_scope: &mut Scope) {
    let enclosing = HashSet::new();
    let mut new_scope = Scope::new();
    collect_scope_locals(sst, &enclosing, &mut new_scope);

    let mut child_enclosing = HashSet::new();
    for sym in new_scope.locals.items() {
        child_enclosing.insert(sym);
    }

    let mut refs = Vec::new();
    recompute_expr_refs(sst, &enclosing, &child_enclosing, &mut refs);
    for r in refs {
        if !new_scope.is_local(r) {
            new_scope.nonlocals.push(r);
        }
    }
    *root_scope = new_scope;
}

fn collect_pattern_locals(
    pat: &Pattern<UniqueSymbol>,
    enclosing: &HashSet<UniqueSymbol>,
    allow_enclosing_mut: bool,
    scope: &mut Scope,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if !(allow_enclosing_mut && enclosing.contains(sym)) {
                scope.locals.push(*sym);
            }
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pattern_locals(&inner.item, enclosing, allow_enclosing_mut, scope);
        }
        Pattern::As(alias, inner) => {
            if !(allow_enclosing_mut && enclosing.contains(&alias.item)) {
                scope.locals.push(alias.item);
            }
            collect_pattern_locals(&inner.item, enclosing, allow_enclosing_mut, scope);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_locals(&x.item, enclosing, allow_enclosing_mut, scope);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_locals(&x.item, enclosing, allow_enclosing_mut, scope);
            }
            if let Some(r) = rest {
                collect_pattern_locals(&r.item, enclosing, allow_enclosing_mut, scope);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_locals(&p.item, enclosing, allow_enclosing_mut, scope);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_locals(&first.item, enclosing, allow_enclosing_mut, scope);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn collect_pattern_enclosing_refs(
    pat: &Pattern<UniqueSymbol>,
    enclosing: &HashSet<UniqueSymbol>,
    refs: &mut Vec<UniqueSymbol>,
) {
    match pat {
        Pattern::Symbol(sym) => {
            if enclosing.contains(sym) {
                refs.push(*sym);
            }
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => {
            collect_pattern_enclosing_refs(&inner.item, enclosing, refs);
        }
        Pattern::As(alias, inner) => {
            if enclosing.contains(&alias.item) {
                refs.push(alias.item);
            }
            collect_pattern_enclosing_refs(&inner.item, enclosing, refs);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_enclosing_refs(&x.item, enclosing, refs);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_enclosing_refs(&x.item, enclosing, refs);
            }
            if let Some(r) = rest {
                collect_pattern_enclosing_refs(&r.item, enclosing, refs);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_enclosing_refs(&p.item, enclosing, refs);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_enclosing_refs(&first.item, enclosing, refs);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

/// Pass A: collects every symbol bound in the current lexical frame without
/// crossing into nested scoped constructs.
fn collect_scope_locals(
    sst: &Spanned<SST>,
    enclosing: &HashSet<UniqueSymbol>,
    scope: &mut Scope,
) {
    match &sst.item {
        SST::ScopedLambda(_)
        | SST::ScopedDefer(_)
        | SST::ScopedModule(_)
        | SST::ScopedHandle(_)
        | SST::ScopedRestart(_) => {}
        SST::Base(base) => match base {
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract {
                    predicate,
                    check_sym,
                    ..
                } => {
                    scope.locals.push(*check_sym);
                    collect_scope_locals(predicate, enclosing, scope);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    scope.locals.push(c.check_sym);
                    collect_scope_locals(&c.predicate, enclosing, scope);
                }
                _ => {}
            },
            Base::Effect(sym, _) => {
                scope.locals.push(*sym);
            }
            Base::EffectAlias(_, _) => {}
            Base::Trait(decl) => {
                scope.locals.push(decl.sym.item);
                for m in &decl.methods {
                    scope.locals.push(m.sym.item);
                }
            }
            Base::Impl(decl) => {
                scope.locals.push(decl.dict_sym);
                for (_, _, e) in &decl.methods {
                    collect_scope_locals(e, enclosing, scope);
                }
            }
            Base::Assign(pat, rhs) => {
                collect_scope_locals(rhs, enclosing, scope);
                collect_pattern_locals(&pat.item, enclosing, true, scope);
            }
            Base::DeclareMut(pat, rhs) | Base::MutAssign(pat, rhs) => {
                collect_scope_locals(rhs, enclosing, scope);
                collect_pattern_locals(&pat.item, enclosing, true, scope);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_scope_locals(x, enclosing, scope);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    collect_scope_locals(v, enclosing, scope);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_scope_locals(b, enclosing, scope);
                for (_, v) in fs {
                    collect_scope_locals(v, enclosing, scope);
                }
            }
            Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Module(e, _) => collect_scope_locals(e, enclosing, scope),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                collect_scope_locals(a, enclosing, scope);
                collect_scope_locals(b, enclosing, scope);
            }
            Base::If(c, t, e) => {
                collect_scope_locals(c, enclosing, scope);
                collect_scope_locals(t, enclosing, scope);
                collect_scope_locals(e, enclosing, scope);
            }
            Base::Match(s, arms) => {
                collect_scope_locals(s, enclosing, scope);
                for a in arms {
                    collect_pattern_locals(&a.pattern.item, enclosing, false, scope);
                    if let Some(g) = &a.guard {
                        collect_scope_locals(g, enclosing, scope);
                    }
                    collect_scope_locals(&a.body, enclosing, scope);
                }
            }
            Base::Restart { body, arms } => {
                collect_scope_locals(body, enclosing, scope);
                for a in arms {
                    collect_pattern_locals(&a.pattern.item, enclosing, false, scope);
                    collect_scope_locals(&a.body, enclosing, scope);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_scope_locals(body, enclosing, scope);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &a.kind {
                        collect_scope_locals(eff, enclosing, scope);
                    }
                    collect_pattern_locals(&a.pattern.item, enclosing, false, scope);
                    if let Some(g) = &a.guard {
                        collect_scope_locals(g, enclosing, scope);
                    }
                    collect_scope_locals(&a.body, enclosing, scope);
                }
            }
        },
    }
}

/// Pass B: recursively recomputes nested scopes and appends every symbol
/// referenced in the current frame (including nested captures) to `refs`.
fn recompute_expr_refs(
    sst: &mut Spanned<SST>,
    enclosing: &HashSet<UniqueSymbol>,
    child_enclosing: &HashSet<UniqueSymbol>,
    refs: &mut Vec<UniqueSymbol>,
) {
    match &mut sst.item {
        SST::ScopedLambda(sl) | SST::ScopedDefer(sl) => {
            let mut scope = Scope::new();
            collect_pattern_locals(&sl.arg.item, child_enclosing, false, &mut scope);
            for extra in &sl.extra_args {
                collect_pattern_locals(&extra.item, child_enclosing, false, &mut scope);
            }
            collect_scope_locals(&sl.body, child_enclosing, &mut scope);

            let mut next_enclosing = child_enclosing.clone();
            for sym in scope.locals.items() {
                next_enclosing.insert(sym);
            }

            let mut inner_refs = Vec::new();
            recompute_expr_refs(&mut sl.body, child_enclosing, &next_enclosing, &mut inner_refs);
            for r in inner_refs {
                if !scope.is_local(r) {
                    scope.nonlocals.push(r);
                }
            }
            for nl in scope.nonlocals.items() {
                refs.push(nl);
            }
            sl.scope = scope;
        }

        SST::ScopedModule(sm) => {
            let mut scope = Scope::new();
            collect_scope_locals(&sm.body, child_enclosing, &mut scope);
            for (_, sym) in &sm.exports {
                if !child_enclosing.contains(sym) {
                    scope.locals.push(*sym);
                }
            }

            let mut next_enclosing = child_enclosing.clone();
            for sym in scope.locals.items() {
                next_enclosing.insert(sym);
            }

            let mut inner_refs = Vec::new();
            recompute_expr_refs(&mut sm.body, child_enclosing, &next_enclosing, &mut inner_refs);
            for (_, sym) in &sm.exports {
                inner_refs.push(*sym);
            }
            for r in inner_refs {
                if !scope.is_local(r) {
                    scope.nonlocals.push(r);
                }
            }
            for nl in scope.nonlocals.items() {
                refs.push(nl);
            }
            sm.scope = scope;
        }

        SST::ScopedHandle(sh) => {
            // 1. Body thunk scope
            let mut body_scope = Scope::new();
            collect_scope_locals(&sh.body, child_enclosing, &mut body_scope);
            let mut body_enclosing = child_enclosing.clone();
            for sym in body_scope.locals.items() {
                body_enclosing.insert(sym);
            }
            let mut body_refs = Vec::new();
            recompute_expr_refs(&mut sh.body, child_enclosing, &body_enclosing, &mut body_refs);
            for r in body_refs {
                if !body_scope.is_local(r) {
                    body_scope.nonlocals.push(r);
                }
            }
            for nl in body_scope.nonlocals.items() {
                refs.push(nl);
            }
            sh.body_scope = body_scope;

            // 2. Dispatch closure scope
            let mut dispatch_scope = Scope::new();
            dispatch_scope.locals.push(sh.raised_eff_sym);
            dispatch_scope.locals.push(sh.payload_sym);
            if let Some(cap_sym) = sh.cap_sym {
                dispatch_scope.locals.push(cap_sym);
            }
            dispatch_scope.locals.push(sh.decline_sym);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_scope_locals(eff, child_enclosing, &mut dispatch_scope);
                }
                collect_pattern_locals(&arm.pattern.item, child_enclosing, false, &mut dispatch_scope);
                if let Some(g) = &arm.guard {
                    collect_scope_locals(g, child_enclosing, &mut dispatch_scope);
                }
                collect_scope_locals(&arm.body, child_enclosing, &mut dispatch_scope);
            }
            let mut dispatch_enclosing = child_enclosing.clone();
            for sym in dispatch_scope.locals.items() {
                dispatch_enclosing.insert(sym);
            }
            let mut dispatch_refs = Vec::new();
            for arm in &mut sh.arms {
                if let HandleArmMatch::Effect(eff) = &mut arm.matcher {
                    recompute_expr_refs(eff, child_enclosing, &dispatch_enclosing, &mut dispatch_refs);
                }
                if let Some(g) = &mut arm.guard {
                    recompute_expr_refs(g, child_enclosing, &dispatch_enclosing, &mut dispatch_refs);
                }
                recompute_expr_refs(
                    &mut arm.body,
                    child_enclosing,
                    &dispatch_enclosing,
                    &mut dispatch_refs,
                );
            }
            for r in dispatch_refs {
                if !dispatch_scope.is_local(r) {
                    dispatch_scope.nonlocals.push(r);
                }
            }
            for nl in dispatch_scope.nonlocals.items() {
                refs.push(nl);
            }
            sh.dispatch_scope = dispatch_scope;
        }

        SST::ScopedRestart(sr) => {
            // 1. Body thunk scope
            let mut body_scope = Scope::new();
            collect_scope_locals(&sr.body, child_enclosing, &mut body_scope);
            let mut body_enclosing = child_enclosing.clone();
            for sym in body_scope.locals.items() {
                body_enclosing.insert(sym);
            }
            let mut body_refs = Vec::new();
            recompute_expr_refs(&mut sr.body, child_enclosing, &body_enclosing, &mut body_refs);
            for r in body_refs {
                if !body_scope.is_local(r) {
                    body_scope.nonlocals.push(r);
                }
            }
            for nl in body_scope.nonlocals.items() {
                refs.push(nl);
            }
            sr.body_scope = body_scope;

            // 2. Dispatch closure scope
            let mut dispatch_scope = Scope::new();
            dispatch_scope.locals.push(sr.name_sym);
            dispatch_scope.locals.push(sr.arg_sym);
            for arm in &sr.arms {
                collect_pattern_locals(&arm.pattern.item, child_enclosing, false, &mut dispatch_scope);
                collect_scope_locals(&arm.body, child_enclosing, &mut dispatch_scope);
            }
            let mut dispatch_enclosing = child_enclosing.clone();
            for sym in dispatch_scope.locals.items() {
                dispatch_enclosing.insert(sym);
            }
            let mut dispatch_refs = Vec::new();
            for arm in &mut sr.arms {
                recompute_expr_refs(
                    &mut arm.body,
                    child_enclosing,
                    &dispatch_enclosing,
                    &mut dispatch_refs,
                );
            }
            for r in dispatch_refs {
                if !dispatch_scope.is_local(r) {
                    dispatch_scope.nonlocals.push(r);
                }
            }
            for nl in dispatch_scope.nonlocals.items() {
                refs.push(nl);
            }
            sr.dispatch_scope = dispatch_scope;
        }

        SST::Base(base) => match base {
            Base::Symbol(sym) => refs.push(*sym),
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
            Base::TypeDecl(td) => match &mut td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    recompute_expr_refs(predicate, enclosing, child_enclosing, refs);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    recompute_expr_refs(&mut c.predicate, enclosing, child_enclosing, refs);
                }
                _ => {}
            },
            Base::Impl(d) => {
                for (_, _, e) in &mut d.methods {
                    recompute_expr_refs(e, enclosing, child_enclosing, refs);
                }
            }
            Base::Assign(pat, rhs)
            | Base::DeclareMut(pat, rhs)
            | Base::MutAssign(pat, rhs) => {
                recompute_expr_refs(rhs, enclosing, child_enclosing, refs);
                collect_pattern_enclosing_refs(&pat.item, enclosing, refs);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    recompute_expr_refs(x, enclosing, child_enclosing, refs);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    recompute_expr_refs(v, enclosing, child_enclosing, refs);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                recompute_expr_refs(b, enclosing, child_enclosing, refs);
                for (_, v) in fs {
                    recompute_expr_refs(v, enclosing, child_enclosing, refs);
                }
            }
            Base::Field(e, _)
            | Base::UnaryOp(_, e)
            | Base::TypeAscribe(e, _)
            | Base::Raise(e)
            | Base::Warn(e)
            | Base::Defer(e)
            | Base::Module(e, _) => recompute_expr_refs(e, enclosing, child_enclosing, refs),
            Base::Call(a, b) | Base::BinOp(_, a, b) => {
                recompute_expr_refs(a, enclosing, child_enclosing, refs);
                recompute_expr_refs(b, enclosing, child_enclosing, refs);
            }
            Base::If(c, t, e) => {
                recompute_expr_refs(c, enclosing, child_enclosing, refs);
                recompute_expr_refs(t, enclosing, child_enclosing, refs);
                recompute_expr_refs(e, enclosing, child_enclosing, refs);
            }
            Base::Match(s, arms) => {
                recompute_expr_refs(s, enclosing, child_enclosing, refs);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        recompute_expr_refs(g, enclosing, child_enclosing, refs);
                    }
                    recompute_expr_refs(&mut a.body, enclosing, child_enclosing, refs);
                }
            }
            Base::Restart { body, arms } => {
                recompute_expr_refs(body, enclosing, child_enclosing, refs);
                for a in arms {
                    recompute_expr_refs(&mut a.body, enclosing, child_enclosing, refs);
                }
            }
            Base::Handle { body, arms, .. } => {
                recompute_expr_refs(body, enclosing, child_enclosing, refs);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &mut a.kind {
                        recompute_expr_refs(eff, enclosing, child_enclosing, refs);
                    }
                    if let Some(g) = &mut a.guard {
                        recompute_expr_refs(g, enclosing, child_enclosing, refs);
                    }
                    recompute_expr_refs(&mut a.body, enclosing, child_enclosing, refs);
                }
            }
        },
    }
}

#[derive(Default, Clone, Copy)]
struct SymUseStats {
    reads: usize,
    in_closure: bool,
    mutated: bool,
    slot_collision: bool,
    use_span_key: Option<crate::common::SpanKey>,
}

/// Lowers dead or single-use, non-captured immutable record-pattern bindings
/// (e.g. `Parse-Node { alias, rule }` or `Point { x, y }`) into lazy
/// `__rec.field` projections with O(1) `FieldAt` slots so short-circuiting
/// branches (`rule == target and ...`) never touch unused fields.
fn optimize_lazy_record_patterns(
    sst: &mut Spanned<SST>,
    plan: &mut TraitPlan,
    next_sym: &mut usize,
) {
    match &mut sst.item {
        SST::ScopedLambda(sl) => {
            optimize_record_pat_in_place(&mut sl.arg, true, true, None, &mut sl.body, plan, next_sym);
            for extra in &mut sl.extra_args {
                optimize_record_pat_in_place(extra, true, true, None, &mut sl.body, plan, next_sym);
            }
            optimize_lazy_record_patterns(&mut sl.body, plan, next_sym);
        }
        SST::ScopedDefer(sd) => {
            optimize_lazy_record_patterns(&mut sd.body, plan, next_sym);
        }
        SST::ScopedModule(sm) => {
            optimize_lazy_record_patterns(&mut sm.body, plan, next_sym);
        }
        SST::ScopedHandle(sh) => {
            optimize_lazy_record_patterns(&mut sh.body, plan, next_sym);
            for a in &mut sh.arms {
                if let HandleArmMatch::Effect(eff) = &mut a.matcher {
                    optimize_lazy_record_patterns(eff, plan, next_sym);
                }
                if let Some(g) = &mut a.guard {
                    optimize_lazy_record_patterns(g, plan, next_sym);
                }
                optimize_lazy_record_patterns(&mut a.body, plan, next_sym);
            }
        }
        SST::ScopedRestart(sr) => {
            optimize_lazy_record_patterns(&mut sr.body, plan, next_sym);
            for a in &mut sr.arms {
                optimize_lazy_record_patterns(&mut a.body, plan, next_sym);
            }
        }
        SST::Base(base) => match base {
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    optimize_lazy_record_patterns(x, plan, next_sym);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    optimize_lazy_record_patterns(v, plan, next_sym);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                optimize_lazy_record_patterns(b, plan, next_sym);
                for (_, v) in fs {
                    optimize_lazy_record_patterns(v, plan, next_sym);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::Module(r, _)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => {
                optimize_lazy_record_patterns(r, plan, next_sym);
            }
            Base::TypeUse(tu) => {
                optimize_lazy_record_patterns(&mut tu.0, plan, next_sym);
            }
            Base::Call(f, a) | Base::BinOp(_, f, a) => {
                optimize_lazy_record_patterns(f, plan, next_sym);
                optimize_lazy_record_patterns(a, plan, next_sym);
            }
            Base::If(c, t, e) => {
                optimize_lazy_record_patterns(c, plan, next_sym);
                optimize_lazy_record_patterns(t, plan, next_sym);
                optimize_lazy_record_patterns(e, plan, next_sym);
            }
            Base::Match(scrut, arms) => {
                optimize_lazy_record_patterns(scrut, plan, next_sym);
                for arm in arms {
                    optimize_record_pat_in_place(
                        &mut arm.pattern,
                        false,
                        false,
                        arm.guard.as_mut(),
                        &mut arm.body,
                        plan,
                        next_sym,
                    );
                    if let Some(g) = &mut arm.guard {
                        optimize_lazy_record_patterns(g, plan, next_sym);
                    }
                    optimize_lazy_record_patterns(&mut arm.body, plan, next_sym);
                }
            }
            Base::Restart { body, arms } => {
                optimize_lazy_record_patterns(body, plan, next_sym);
                for a in arms {
                    optimize_lazy_record_patterns(&mut a.body, plan, next_sym);
                }
            }
            Base::Handle { body, arms, .. } => {
                optimize_lazy_record_patterns(body, plan, next_sym);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &mut a.kind {
                        optimize_lazy_record_patterns(eff, plan, next_sym);
                    }
                    if let Some(g) = &mut a.guard {
                        optimize_lazy_record_patterns(g, plan, next_sym);
                    }
                    optimize_lazy_record_patterns(&mut a.body, plan, next_sym);
                }
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeDecl(_)
            | Base::Trait(_)
            | Base::Impl(_) => {}
        },
    }
}

fn optimize_record_pat_in_place(
    pat: &mut Spanned<Pattern<UniqueSymbol>>,
    is_irrefutable_context: bool,
    allow_this_record: bool,
    mut guard: Option<&mut Spanned<SST>>,
    body: &mut Spanned<SST>,
    plan: &mut TraitPlan,
    next_sym: &mut usize,
) {
    let pat_span = pat.span.clone();
    match &mut pat.item {
        Pattern::Label(_, inner) => {
            // Struct-variant ADT patterns lowered from `Ctor { ... }` are tagged
            // in `struct_variant_ctors`: once `TryLabel`/`UnLabel` succeeds,
            // every payload field of THIS variant's immediate record is statically
            // guaranteed to exist. Deeper nested record subpatterns inherit only
            // `is_irrefutable_context` so Castagna union discrimination inside a
            // struct variant (e.g. `Wrap { item = Rec-A { a } }`) stays sound.
            let inner_allow =
                is_irrefutable_context || plan.struct_variant_ctors.contains(&pat_span.key());
            optimize_record_pat_in_place(
                inner,
                is_irrefutable_context,
                inner_allow,
                guard,
                body,
                plan,
                next_sym,
            );
        }
        Pattern::Typed(inner, _) | Pattern::As(_, inner) => {
            optimize_record_pat_in_place(
                inner,
                is_irrefutable_context,
                allow_this_record,
                guard,
                body,
                plan,
                next_sym,
            );
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                optimize_record_pat_in_place(
                    x,
                    is_irrefutable_context,
                    is_irrefutable_context,
                    guard.as_deref_mut(),
                    body,
                    plan,
                    next_sym,
                );
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                optimize_record_pat_in_place(
                    x,
                    is_irrefutable_context,
                    is_irrefutable_context,
                    guard.as_deref_mut(),
                    body,
                    plan,
                    next_sym,
                );
            }
            if let Some(r) = rest {
                optimize_record_pat_in_place(
                    r,
                    is_irrefutable_context,
                    is_irrefutable_context,
                    guard,
                    body,
                    plan,
                    next_sym,
                );
            }
        }
        Pattern::Record { fields, .. } if allow_this_record && !fields.is_empty() => {
            // First recurse into nested subpatterns (resetting `allow_this_record`
            // back to `is_irrefutable_context` so nested record-union patterns stay
            // fallible inside `match` arms).
            for (_, sub) in fields.iter_mut() {
                optimize_record_pat_in_place(
                    sub,
                    is_irrefutable_context,
                    is_irrefutable_context,
                    guard.as_deref_mut(),
                    body,
                    plan,
                    next_sym,
                );
            }
            // Collect candidate simple `Pattern::Symbol(sym)` fields without entry contracts.
            let mut stats: HashMap<UniqueSymbol, SymUseStats> = HashMap::new();
            for (_, sub) in fields.iter() {
                if let Pattern::Symbol(sym) = sub.item {
                    if !plan.contract_param_checks.contains_key(&sym) {
                        stats.insert(sym, SymUseStats::default());
                    }
                }
            }
            if stats.is_empty() {
                return;
            }
            if let Some(g) = guard.as_deref() {
                analyze_sym_uses(g, false, &plan.field_slots, &mut stats);
            }
            analyze_sym_uses(body, false, &plan.field_slots, &mut stats);

            let mut lazy_map: HashMap<UniqueSymbol, (String, Option<u16>)> = HashMap::new();
            let mut seen_use_spans: HashSet<crate::common::SpanKey> = HashSet::new();
            let mut dropped_any = false;
            let orig_fields = core::mem::take(fields);
            let mut remaining = Vec::with_capacity(orig_fields.len());
            for (fname, sub) in orig_fields {
                if let Pattern::Symbol(sym) = sub.item {
                    if let Some(&st) = stats.get(&sym) {
                        if !st.mutated && !st.in_closure {
                            if st.reads == 0 {
                                dropped_any = true;
                                continue;
                            }
                            if st.reads == 1
                                && !st.slot_collision
                                && st.use_span_key.is_some_and(|k| seen_use_spans.insert(k))
                            {
                                let slot = plan.field_slots.get(&sub.span.key()).copied();
                                lazy_map.insert(sym, (fname, slot));
                                continue;
                            }
                        }
                    }
                }
                remaining.push((fname, sub));
            }
            if !dropped_any && lazy_map.is_empty() {
                *fields = remaining;
                return;
            }
            if lazy_map.is_empty() {
                if remaining.is_empty() {
                    pat.item = Pattern::Wildcard;
                } else {
                    *fields = remaining;
                }
                return;
            }

            let rec_sym = alloc_sym(next_sym);
            if let Some(g) = guard {
                substitute_lazy_fields(g, rec_sym, &lazy_map, &mut plan.field_slots);
            }
            substitute_lazy_fields(body, rec_sym, &lazy_map, &mut plan.field_slots);

            if remaining.is_empty() {
                pat.item = Pattern::Symbol(rec_sym);
            } else {
                let inner = Spanned::new(
                    Pattern::Record {
                        name: None,
                        fields: remaining,
                        open: true,
                    },
                    pat_span.clone(),
                );
                pat.item = Pattern::As(Spanned::new(rec_sym, pat_span), Box::new(inner));
            }
        }
        Pattern::Record { fields, .. } => {
            // Even when this record itself is fallible (e.g. Castagna union),
            // recurse into subpatterns so nested struct variants still optimize.
            for (_, sub) in fields.iter_mut() {
                optimize_record_pat_in_place(
                    sub,
                    is_irrefutable_context,
                    is_irrefutable_context,
                    guard.as_deref_mut(),
                    body,
                    plan,
                    next_sym,
                );
            }
        }
        Pattern::Or(_) => {
            // Do not hoist lazy record fields across or-pattern alternatives:
            // different branches may bind the shared variable from different
            // fields or non-record structures.
        }
        _ => {}
    }
}

fn mark_pat_mutated(pat: &Pattern<UniqueSymbol>, stats: &mut HashMap<UniqueSymbol, SymUseStats>) {
    match pat {
        Pattern::Symbol(sym) => {
            if let Some(st) = stats.get_mut(sym) {
                st.mutated = true;
            }
        }
        Pattern::Label(_, inner) | Pattern::Typed(inner, _) => mark_pat_mutated(&inner.item, stats),
        Pattern::As(alias, inner) => {
            if let Some(st) = stats.get_mut(&alias.item) {
                st.mutated = true;
            }
            mark_pat_mutated(&inner.item, stats);
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                mark_pat_mutated(&x.item, stats);
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                mark_pat_mutated(&x.item, stats);
            }
            if let Some(r) = rest {
                mark_pat_mutated(&r.item, stats);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                mark_pat_mutated(&p.item, stats);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                mark_pat_mutated(&first.item, stats);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn analyze_sym_uses(
    sst: &Spanned<SST>,
    in_closure: bool,
    field_slots: &HashMap<crate::common::SpanKey, u16>,
    stats: &mut HashMap<UniqueSymbol, SymUseStats>,
) {
    match &sst.item {
        SST::ScopedLambda(sl) => analyze_sym_uses(&sl.body, true, field_slots, stats),
        SST::ScopedDefer(sd) => analyze_sym_uses(&sd.body, true, field_slots, stats),
        SST::ScopedModule(sm) => analyze_sym_uses(&sm.body, true, field_slots, stats),
        SST::ScopedHandle(sh) => {
            analyze_sym_uses(&sh.body, true, field_slots, stats);
            for a in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &a.matcher {
                    analyze_sym_uses(eff, in_closure, field_slots, stats);
                }
                if let Some(g) = &a.guard {
                    analyze_sym_uses(g, true, field_slots, stats);
                }
                analyze_sym_uses(&a.body, true, field_slots, stats);
            }
        }
        SST::ScopedRestart(sr) => {
            analyze_sym_uses(&sr.body, true, field_slots, stats);
            for a in &sr.arms {
                analyze_sym_uses(&a.body, true, field_slots, stats);
            }
        }
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                if let Some(st) = stats.get_mut(sym) {
                    st.reads += 1;
                    if in_closure {
                        st.in_closure = true;
                    }
                    let sk = sst.span.key();
                    if field_slots.contains_key(&sk) {
                        st.slot_collision = true;
                    }
                    st.use_span_key = Some(sk);
                }
            }
            Base::Assign(p, rhs) | Base::MutAssign(p, rhs) | Base::DeclareMut(p, rhs) => {
                mark_pat_mutated(&p.item, stats);
                analyze_sym_uses(rhs, in_closure, field_slots, stats);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    analyze_sym_uses(x, in_closure, field_slots, stats);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    analyze_sym_uses(v, in_closure, field_slots, stats);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                analyze_sym_uses(b, in_closure, field_slots, stats);
                for (_, v) in fs {
                    analyze_sym_uses(v, in_closure, field_slots, stats);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r) => analyze_sym_uses(r, in_closure, field_slots, stats),
            Base::Defer(r) | Base::Module(r, _) => analyze_sym_uses(r, true, field_slots, stats),
            Base::TypeUse(tu) => analyze_sym_uses(&tu.0, in_closure, field_slots, stats),
            Base::Call(f, a) | Base::BinOp(_, f, a) => {
                analyze_sym_uses(f, in_closure, field_slots, stats);
                analyze_sym_uses(a, in_closure, field_slots, stats);
            }
            Base::If(c, t, e) => {
                analyze_sym_uses(c, in_closure, field_slots, stats);
                analyze_sym_uses(t, in_closure, field_slots, stats);
                analyze_sym_uses(e, in_closure, field_slots, stats);
            }
            Base::Match(s, arms) => {
                analyze_sym_uses(s, in_closure, field_slots, stats);
                for a in arms {
                    if let Some(g) = &a.guard {
                        analyze_sym_uses(g, in_closure, field_slots, stats);
                    }
                    analyze_sym_uses(&a.body, in_closure, field_slots, stats);
                }
            }
            Base::Restart { body, arms } => {
                analyze_sym_uses(body, true, field_slots, stats);
                for a in arms {
                    analyze_sym_uses(&a.body, true, field_slots, stats);
                }
            }
            Base::Handle { body, arms, .. } => {
                analyze_sym_uses(body, true, field_slots, stats);
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &a.kind {
                        analyze_sym_uses(eff, in_closure, field_slots, stats);
                    }
                    if let Some(g) = &a.guard {
                        analyze_sym_uses(g, true, field_slots, stats);
                    }
                    analyze_sym_uses(&a.body, true, field_slots, stats);
                }
            }
            Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeDecl(_)
            | Base::Trait(_)
            | Base::Impl(_) => {}
        },
    }
}

fn substitute_lazy_fields(
    sst: &mut Spanned<SST>,
    rec_sym: UniqueSymbol,
    lazy_map: &HashMap<UniqueSymbol, (String, Option<u16>)>,
    field_slots: &mut HashMap<crate::common::SpanKey, u16>,
) {
    match &mut sst.item {
        SST::ScopedLambda(_)
        | SST::ScopedDefer(_)
        | SST::ScopedModule(_) => {
            // Lazy symbols were verified never to appear inside nested closures.
        }
        SST::ScopedHandle(sh) => {
            for a in &mut sh.arms {
                if let HandleArmMatch::Effect(eff) = &mut a.matcher {
                    substitute_lazy_fields(eff, rec_sym, lazy_map, field_slots);
                }
            }
        }
        SST::ScopedRestart(_) => {}
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                if let Some((fname, slot_opt)) = lazy_map.get(sym) {
                    let use_span = sst.span.clone();
                    if let Some(slot) = slot_opt {
                        field_slots.entry(use_span.key()).or_insert(*slot);
                    }
                    let rec_expr = Spanned::new(SST::Base(Base::Symbol(rec_sym)), use_span.clone());
                    sst.item = SST::Base(Base::field(rec_expr, fname.clone()));
                }
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    substitute_lazy_fields(x, rec_sym, lazy_map, field_slots);
                }
            }
            Base::Record(fs)
            | Base::NominalRecord(_, fs)
            | Base::NominalRecordDefaults(_, fs) => {
                for (_, v) in fs {
                    substitute_lazy_fields(v, rec_sym, lazy_map, field_slots);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                substitute_lazy_fields(b, rec_sym, lazy_map, field_slots);
                for (_, v) in fs {
                    substitute_lazy_fields(v, rec_sym, lazy_map, field_slots);
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::TypeAscribe(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Assign(_, r)
            | Base::DeclareMut(_, r)
            | Base::MutAssign(_, r) => {
                substitute_lazy_fields(r, rec_sym, lazy_map, field_slots);
            }
            Base::TypeUse(tu) => {
                substitute_lazy_fields(&mut tu.0, rec_sym, lazy_map, field_slots);
            }
            Base::Call(f, a) | Base::BinOp(_, f, a) => {
                substitute_lazy_fields(f, rec_sym, lazy_map, field_slots);
                substitute_lazy_fields(a, rec_sym, lazy_map, field_slots);
            }
            Base::If(c, t, e) => {
                substitute_lazy_fields(c, rec_sym, lazy_map, field_slots);
                substitute_lazy_fields(t, rec_sym, lazy_map, field_slots);
                substitute_lazy_fields(e, rec_sym, lazy_map, field_slots);
            }
            Base::Match(s, arms) => {
                substitute_lazy_fields(s, rec_sym, lazy_map, field_slots);
                for a in arms {
                    if let Some(g) = &mut a.guard {
                        substitute_lazy_fields(g, rec_sym, lazy_map, field_slots);
                    }
                    substitute_lazy_fields(&mut a.body, rec_sym, lazy_map, field_slots);
                }
            }
            Base::Handle { arms, .. } => {
                for a in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &mut a.kind {
                        substitute_lazy_fields(eff, rec_sym, lazy_map, field_slots);
                    }
                }
            }
            Base::Defer(_)
            | Base::Module(_, _)
            | Base::Restart { .. }
            | Base::Wildcard
            | Base::Lit(_)
            | Base::Label(_, _)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeDecl(_)
            | Base::Trait(_)
            | Base::Impl(_) => {}
        },
    }
}

#[cfg(test)]
mod r2_elaborate_tests {
    use super::*;
    use crate::common::Source;
    use crate::compiler::unify::{ContractCheck, ContractKind, DictAccess, TraitPlan};

    fn sst_contains_restart(sst: &SST) -> bool {
        match sst {
            SST::ScopedRestart(_) => true,
            SST::ScopedLambda(sl) => sst_contains_restart(&sl.body.item),
            SST::ScopedModule(sm) => sst_contains_restart(&sm.body.item),
            SST::ScopedDefer(sd) => sst_contains_restart(&sd.body.item),
            SST::ScopedHandle(sh) => {
                sst_contains_restart(&sh.body.item)
                    || sh.arms.iter().any(|a| sst_contains_restart(&a.body.item))
            }
            SST::Base(base) => match base {
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    xs.iter().any(|x| sst_contains_restart(&x.item))
                }
                Base::Assign(_, rhs) | Base::DeclareMut(_, rhs) | Base::MutAssign(_, rhs) => {
                    sst_contains_restart(&rhs.item)
                }
                Base::If(c, t, e) => {
                    sst_contains_restart(&c.item)
                        || sst_contains_restart(&t.item)
                        || sst_contains_restart(&e.item)
                }
                Base::Call(a, b) | Base::BinOp(_, a, b) => {
                    sst_contains_restart(&a.item) || sst_contains_restart(&b.item)
                }
                _ => false,
            },
        }
    }

    #[test]
    fn r2_b_c2_mixed_order_contract_chain_emits_no_restart_at_any_index() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let checks = vec![
            ContractCheck {
                name: "Small".to_string(),
                qualified_name: "Small\x1froot".to_string(),
                access: DictAccess::Local(UniqueSymbol(10)),
                scalar_kind: Some(crate::compiler::unify::ContractScalarKind::Int),
            },
            ContractCheck {
                name: "Big".to_string(),
                qualified_name: "Big\x1froot".to_string(),
                access: DictAccess::Local(UniqueSymbol(11)),
                scalar_kind: None,
            },
        ];
        let mut next_sym = 100usize;
        let wrapped = wrap_contract_checks(
            Spanned::new(SST::Base(Base::Lit(Lit::Integer(1))), span.clone()),
            &checks,
            &mut next_sym,
            &span,
        );
        assert!(
            !sst_contains_restart(&wrapped.item),
            "mixed [Some(Int), None] chain must not emit :use-value restart at index 0 or 1"
        );
    }

    #[test]
    fn r2_b_c1_compound_assign_isolates_duplicate_target_occurrences() {
        let src = Source::source("");
        let span = Span::point(&src, 0);
        let sym_x = UniqueSymbol(1);
        let sym_y = UniqueSymbol(2);
        let chk_sym = UniqueSymbol(3);
        let pat = Spanned::new(
            Pattern::Tuple(vec![
                Spanned::new(
                    Pattern::As(
                        Spanned::new(sym_y, span.clone()),
                        Box::new(Spanned::new(Pattern::Symbol(sym_x), span.clone())),
                    ),
                    span.clone(),
                ),
                Spanned::new(Pattern::Symbol(sym_y), span.clone()),
            ]),
            span.clone(),
        );
        let rhs = Spanned::new(
            SST::Base(Base::Tuple(vec![
                Spanned::new(SST::Base(Base::Lit(Lit::Integer(1))), span.clone()),
                Spanned::new(SST::Base(Base::Lit(Lit::Integer(2))), span.clone()),
            ])),
            span.clone(),
        );
        let mut plan = TraitPlan::default();
        plan.contract_defs.insert(chk_sym, ContractKind::Fn);
        plan.contract_compound_assign_sites.insert(
            pat.span.key(),
            vec![(
                sym_x,
                vec![ContractCheck {
                    name: "Pos".to_string(),
                    qualified_name: "Pos\x1froot".to_string(),
                    access: DictAccess::Local(chk_sym),
                    scalar_kind: Some(crate::compiler::unify::ContractScalarKind::Int),
                }],
            )],
        );
        let mut next_sym = 100usize;
        let rewritten = rewrite_assign(pat, rhs, &plan, &mut next_sym, span);
        let SST::Base(Base::Block(ref stmts)) = rewritten.item else {
            panic!("expected compound assign block");
        };
        let SST::Base(Base::Assign(tmp_pat, _)) = &stmts[0].item else {
            panic!("expected initial destructuring assign into temp pattern");
        };
        let mut tmp_syms = Vec::new();
        collect_pattern_syms(&tmp_pat.item, &mut tmp_syms);
        assert_eq!(tmp_syms.len(), 3, "expected 3 distinct temp slots");
        assert_ne!(tmp_syms[0], tmp_syms[1]);
        assert_ne!(tmp_syms[0], tmp_syms[2]);
        assert_ne!(tmp_syms[1], tmp_syms[2]);
    }
}
