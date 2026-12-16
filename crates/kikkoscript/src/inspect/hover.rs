use crate::{
    common::{span::Span, ty::Scheme, Source, Spanned},
    compat::*,
    compiler::Unifier,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, TypeExpr, SST},
    },
};

use super::{
    docs::{builtin_condition_hover, format_sig_hover, format_user_scheme},
    is_user_span, span_to_text_range,
    symbols::{compact_source_snippet, find_ident_subrange, resolve_module_sym, DefIndex},
    DefinitionLink, HoverEntry,
};


fn push_symbol_hover(
    sym: UniqueSymbol,
    span: &Span,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
) {
    if !is_user_span(span, user_source) {
        return;
    }
    let name = names.get(&sym).map(String::as_str).unwrap_or("_");
    let doc = index.sym_docs.get(&sym).map(String::as_str);
    // Prefer occurrence-narrowed monomorphic type from `TypedSideTable`
    // (e.g. `x` narrowed from `Int | String` to `Int` inside `if is-int x`),
    // while keeping full polymorphic `Scheme` formatting for generic bindings.
    let detail = if let Some(scheme) = schemes.get(&sym) {
        if scheme.ty_vars.is_empty() && scheme.trait_bounds.is_empty() {
            if let Some(narrowed) = index.side_table.expr_types.get(&span.key()) {
                format_user_scheme(&Scheme::mono(narrowed.clone()))
            } else {
                format_user_scheme(scheme)
            }
        } else {
            format_user_scheme(scheme)
        }
    } else if let Some(ty) = index.side_table.expr_types.get(&span.key()) {
        format_user_scheme(&Scheme::mono(ty.clone()))
    } else {
        return;
    };
    hovers.push(HoverEntry {
        range: span_to_text_range(span),
        contents: format_sig_hover(name, &detail, doc),
    });
}

fn collect_type_expr_refs(
    te: &Spanned<TypeExpr>,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &te.item {
        TypeExpr::Named(name, args) => {
            if is_user_span(&te.span, user_source) {
                if let Some((target, summary, doc)) = index.type_defs.get(name) {
                    let origin = find_ident_subrange(&te.span, name);
                    definitions.push(DefinitionLink {
                        origin,
                        target: *target,
                        target_path: None,
                    });
                    hovers.push(HoverEntry {
                        range: origin,
                        contents: format_sig_hover(name, summary, doc.as_deref()),
                    });
                }
            }
            for arg in args {
                collect_type_expr_refs(arg, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
            for x in xs {
                collect_type_expr_refs(x, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
            collect_type_expr_refs(inner, user_source, index, hovers, definitions);
        }
        TypeExpr::Record { fields, .. } => {
            for (_, fty) in fields {
                collect_type_expr_refs(fty, user_source, index, hovers, definitions);
            }
        }
        TypeExpr::Function { arg, ret, .. } => {
            collect_type_expr_refs(arg, user_source, index, hovers, definitions);
            collect_type_expr_refs(ret, user_source, index, hovers, definitions);
        }
        TypeExpr::Constrained { constraints, ty } => {
            for c in constraints {
                if is_user_span(&c.span, user_source) {
                    if let Some((target, summary, doc)) = index.trait_defs.get(&c.trait_name) {
                        let origin = find_ident_subrange(&c.span, &c.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                        });
                    }
                }
            }
            collect_type_expr_refs(ty, user_source, index, hovers, definitions);
        }
        TypeExpr::Unit
        | TypeExpr::Int
        | TypeExpr::Float
        | TypeExpr::Bool
        | TypeExpr::String
        | TypeExpr::Wildcard
        | TypeExpr::Var(_)
        | TypeExpr::Never
        | TypeExpr::LitBool(_)
        | TypeExpr::LitInt(_)
        | TypeExpr::LitString(_)
        | TypeExpr::LitKeyword(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_pattern_hovers(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    is_mut_target: bool,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            push_symbol_hover(*sym, &pat.span, user_source, names, schemes, index, hovers);
            if is_user_span(&pat.span, user_source) {
                let origin = span_to_text_range(&pat.span);
                if let Some(&target) = index.sym_defs.get(sym) {
                    if is_mut_target || target != origin {
                        definitions.push(DefinitionLink {
                            origin,
                            target,
                            target_path: index.sym_def_paths.get(sym).cloned(),
                        });
                    }
                }
            }
        }
        Pattern::Typed(inner, ty_expr) => {
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions);
        }
        Pattern::Lit(crate::common::lit::Lit::Keyword(kw)) => {
            if is_user_span(&pat.span, user_source) {
                let full = format!(":{}", kw);
                if let Some(doc) = builtin_condition_hover(&full) {
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&pat.span),
                        contents: doc,
                    });
                }
            }
        }
        Pattern::Label(label_name, inner) => {
            if is_user_span(&pat.span, user_source) {
                if let Some(doc) = builtin_condition_hover(label_name) {
                    let label_len = label_name.len().min(pat.span.len());
                    let label_span = Span::new(pat.span.source(), pat.span.start(), label_len);
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&label_span),
                        contents: doc,
                    });
                }
            }
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        Pattern::As(alias, inner) => {
            push_symbol_hover(
                alias.item,
                &alias.span,
                user_source,
                names,
                schemes,
                index,
                hovers,
            );
            if is_user_span(&alias.span, user_source) {
                let origin = span_to_text_range(&alias.span);
                if let Some(&target) = index.sym_defs.get(&alias.item) {
                    if is_mut_target || target != origin {
                        definitions.push(DefinitionLink {
                            origin,
                            target,
                            target_path: index.sym_def_paths.get(&alias.item).cloned(),
                        });
                    }
                }
            }
            collect_pattern_hovers(
                inner,
                is_mut_target,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        Pattern::Tuple(xs) => {
            for x in xs {
                collect_pattern_hovers(
                    x,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::List { head, rest } => {
            for x in head {
                collect_pattern_hovers(
                    x,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
            if let Some(r) = rest {
                collect_pattern_hovers(
                    r,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_hovers(
                    p,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

pub(super) fn collect_hovers_and_refs(
    node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, index, hovers);
                if is_user_span(&node.span, user_source) {
                    if let Some(&target) = index.sym_defs.get(sym) {
                        definitions.push(DefinitionLink {
                            origin: span_to_text_range(&node.span),
                            target,
                            target_path: index.sym_def_paths.get(sym).cloned(),
                        });
                    }
                }
            }
            Base::Effect(sym, _) => {
                push_symbol_hover(*sym, &node.span, user_source, names, schemes, index, hovers);
            }
            Base::EffectAlias(name, _) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let doc = index.doc_by_target_line.get(&range.start_line).map(String::as_str);
                    let snippet = compact_source_snippet(&node.span, 140);
                    hovers.push(HoverEntry {
                        range,
                        contents: format_sig_hover(name, &snippet, doc),
                    });
                }
            }
            Base::TypeDecl(td) => {
                if is_user_span(&node.span, user_source) {
                    let (summary, doc) = index
                        .type_defs
                        .get(&td.name)
                        .map(|(_, s, d)| (s.as_str(), d.as_deref()))
                        .unwrap_or((td.name.as_str(), None));
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format_sig_hover(&td.name, summary, doc),
                    });
                }
                match &td.body {
                    TypeDeclBody::Alias(te) => {
                        collect_type_expr_refs(te, user_source, index, hovers, definitions);
                    }
                    TypeDeclBody::Adt(variants) => {
                        for v in variants {
                            if let Some(ref payload) = v.payload {
                                collect_type_expr_refs(
                                    payload,
                                    user_source,
                                    index,
                                    hovers,
                                    definitions,
                                );
                            }
                        }
                    }
                    TypeDeclBody::Contract {
                        base, predicate, ..
                    } => {
                        collect_type_expr_refs(base, user_source, index, hovers, definitions);
                        collect_hovers_and_refs(
                            predicate,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    TypeDeclBody::Record { fields, contract } => {
                        for (_, fte) in fields {
                            collect_type_expr_refs(fte, user_source, index, hovers, definitions);
                        }
                        if let Some(c) = contract {
                            collect_hovers_and_refs(
                                &c.predicate,
                                user_source,
                                names,
                                schemes,
                                index,
                                hovers,
                                definitions,
                            );
                        }
                    }
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    let (summary, doc) = index
                        .trait_defs
                        .get(&tr.name)
                        .map(|(_, s, d)| (s.as_str(), d.as_deref()))
                        .unwrap_or((tr.name.as_str(), None));
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format_sig_hover(&tr.name, summary, doc),
                    });
                    for m in &tr.methods {
                        push_symbol_hover(
                            m.sym.item,
                            &m.sym.span,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                        );
                        collect_type_expr_refs(&m.ty, user_source, index, hovers, definitions);
                    }
                }
            }
            Base::Impl(imp) => {
                if is_user_span(&imp.trait_span, user_source) {
                    if let Some((target, summary, doc)) = index.trait_defs.get(&imp.trait_name) {
                        let origin = find_ident_subrange(&imp.trait_span, &imp.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&imp.trait_name, summary, doc.as_deref()),
                        });
                    }
                }
                for c in &imp.constraints {
                    if is_user_span(&c.span, user_source) {
                        if let Some((target, summary, doc)) = index.trait_defs.get(&c.trait_name) {
                            let origin = find_ident_subrange(&c.span, &c.trait_name);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: None,
                            });
                            hovers.push(HoverEntry {
                                range: origin,
                                contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                            });
                        }
                    }
                }
                collect_type_expr_refs(&imp.target, user_source, index, hovers, definitions);
                for (_, _, body) in &imp.methods {
                    collect_hovers_and_refs(
                        body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                collect_pattern_hovers(
                    pat,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(rhs, user_source, names, schemes, index, hovers, definitions);
            }
            Base::MutAssign(pat, rhs) => {
                collect_pattern_hovers(
                    pat,
                    true,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(rhs, user_source, names, schemes, index, hovers, definitions);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_hovers_and_refs(
                        x,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Record(fs) => {
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::NominalRecord(rec_name, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, summary, doc)) = index.type_defs.get(rec_name) {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: None,
                            });
                        }
                    }
                }
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::RecordUpdate(b, fs) => {
                collect_hovers_and_refs(b, user_source, names, schemes, index, hovers, definitions);
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::NominalRecordUpdate(rec_name, b, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, summary, doc)) = index.type_defs.get(rec_name) {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: None,
                            });
                        }
                    }
                }
                collect_hovers_and_refs(b, user_source, names, schemes, index, hovers, definitions);
                for (_, v) in fs {
                    collect_hovers_and_refs(
                        v,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Field(r, field_name) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
                if is_user_span(&node.span, user_source) {
                    let tail_start = r.span.end().min(node.span.end());
                    let tail_len = node.span.end().saturating_sub(tail_start);
                    let tail_span = Span::new(node.span.source(), tail_start, tail_len);
                    let origin = find_ident_subrange(&tail_span, field_name);
                    let mut emitted_hover = false;
                    if let Some(mod_sym) = resolve_module_sym(r, index) {
                        if let Some((target, detail, doc)) =
                            index.module_members.get(&(mod_sym, field_name.clone()))
                        {
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: index
                                    .module_member_paths
                                    .get(&(mod_sym, field_name.clone()))
                                    .cloned(),
                            });
                            if let Some(ref d) = detail {
                                let mod_name =
                                    names.get(&mod_sym).map(String::as_str).unwrap_or("mod");
                                hovers.push(HoverEntry {
                                    range: origin,
                                    contents: format_sig_hover(
                                        &format!("{}.{}", mod_name, field_name),
                                        d,
                                        doc.as_deref(),
                                    ),
                                });
                                emitted_hover = true;
                            }
                        }
                    }
                    if !emitted_hover {
                        if let Some(res) = index.side_table.field_resolutions.get(&node.span.key()) {
                            match res {
                                crate::compiler::unify::FieldResolution::ModuleExport {
                                    field,
                                    scheme,
                                } => {
                                    hovers.push(HoverEntry {
                                        range: origin,
                                        contents: format_sig_hover(
                                            field,
                                            &format_user_scheme(scheme),
                                            None,
                                        ),
                                    });
                                }
                                crate::compiler::unify::FieldResolution::RecordField {
                                    field,
                                    ty,
                                } => {
                                    let field_scheme = Scheme::mono(ty.clone());
                                    hovers.push(HoverEntry {
                                        range: origin,
                                        contents: format_sig_hover(
                                            field,
                                            &format_user_scheme(&field_scheme),
                                            None,
                                        ),
                                    });
                                }
                            }
                        }
                    }
                }
            }
            Base::TypeAscribe(r, ty_expr) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
                collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions);
            }
            Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_hovers_and_refs(l, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(r, user_source, names, schemes, index, hovers, definitions);
            }
            Base::If(c, t, e) => {
                collect_hovers_and_refs(c, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(t, user_source, names, schemes, index, hovers, definitions);
                collect_hovers_and_refs(e, user_source, names, schemes, index, hovers, definitions);
            }
            Base::Match(s, arms) => {
                collect_hovers_and_refs(s, user_source, names, schemes, index, hovers, definitions);
                for arm in arms {
                    collect_pattern_hovers(
                        &arm.pattern,
                        false,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                    if let Some(g) = &arm.guard {
                        collect_hovers_and_refs(
                            g,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_hovers_and_refs(
                    body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_hovers_and_refs(
                            g,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                        );
                    }
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_hovers_and_refs(
                    body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                for arm in arms {
                    collect_hovers_and_refs(
                        &arm.body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
            }
            Base::Builtin(b) => {
                if is_user_span(&node.span, user_source) {
                    let sig = Unifier::builtin_signature(*b);
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format!(
                            "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                            b.name(),
                            sig
                        ),
                    });
                }
            }
            Base::Label(_, label_name) => {
                if is_user_span(&node.span, user_source) {
                    if let Some(doc) = builtin_condition_hover(label_name) {
                        hovers.push(HoverEntry {
                            range: span_to_text_range(&node.span),
                            contents: doc,
                        });
                    }
                }
            }
            Base::Lit(crate::common::lit::Lit::Keyword(kw)) => {
                if is_user_span(&node.span, user_source) {
                    let full = format!(":{}", kw);
                    if let Some(doc) = builtin_condition_hover(&full) {
                        hovers.push(HoverEntry {
                            range: span_to_text_range(&node.span),
                            contents: doc,
                        });
                    }
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_hovers(
                &sl.arg,
                false,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            collect_hovers_and_refs(
                &sl.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        SST::ScopedModule(sm) => {
            collect_hovers_and_refs(
                &sm.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
        SST::ScopedHandle(sh) => {
            collect_hovers_and_refs(
                &sh.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                    collect_hovers_and_refs(
                        eff_expr,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
                collect_pattern_hovers(
                    &arm.pattern,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                if let Some(g) = &arm.guard {
                    collect_hovers_and_refs(
                        g,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                    );
                }
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_hovers_and_refs(
                &sr.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
            for arm in &sr.arms {
                collect_pattern_hovers(
                    &arm.pattern,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_hovers_and_refs(
                &sd.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Signature Help (`textDocument/signatureHelp`) helpers
// ---------------------------------------------------------------------------

