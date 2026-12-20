use crate::{
    common::{Scheme, Source, Span, Spanned},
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
    DefinitionLink, HoverEntry, OccurrenceRole, SymbolKindTag, SymbolOccurrence, SymbolTargetKey,
};

fn sym_kind_for(
    sym: UniqueSymbol,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
) -> SymbolKindTag {
    if let Some(&k) = index.sym_kinds.get(&sym) {
        return k;
    }
    if index.mut_syms.contains(&sym) {
        return SymbolKindTag::Mutable;
    }
    if let Some(sch) = schemes.get(&sym) {
        if sch.to_string().contains("->") {
            return SymbolKindTag::Function;
        }
    }
    SymbolKindTag::Value
}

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
    let raw_name = names.get(&sym).map(String::as_str).unwrap_or("_");
    let display_name: &str = if raw_name.starts_with("__kikko_act_fn_") {
        user_source
            .contents
            .get(span.start()..span.end())
            .map(str::trim)
            .filter(|s| !s.is_empty() && !super::docs::is_synthetic_field_name(s))
            .unwrap_or("")
    } else if super::docs::is_synthetic_sym_name(raw_name) {
        return;
    } else {
        raw_name
    };
    if display_name.is_empty() {
        return;
    }
    let name = display_name;
    let doc = index.sym_docs.get(&sym).map(String::as_str);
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

#[allow(clippy::too_many_arguments)]
fn push_symbol_ref_occurrence(
    sym: UniqueSymbol,
    span: &Span,
    role: OccurrenceRole,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    if !is_user_span(span, user_source) {
        return;
    }
    let Some(name) = names.get(&sym) else {
        return;
    };
    if super::docs::is_synthetic_sym_name(name) {
        return;
    }
    let kind = sym_kind_for(sym, schemes, index);
    let target_range = index.sym_defs.get(&sym).copied();
    let target_path = index.sym_def_paths.get(&sym).cloned();
    let is_builtin = target_range.is_none();
    let key = index.key_for_sym(sym, kind);
    occurrences.push(SymbolOccurrence {
        key,
        name: name.clone(),
        range: span_to_text_range(span),
        role,
        kind,
        is_exported: index.sym_is_exported.contains(&sym) || target_path.is_some(),
        is_builtin,
        target_path,
        target_range,
    });
}

#[allow(clippy::too_many_arguments)]
fn collect_type_expr_refs(
    te: &Spanned<TypeExpr>,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    match &te.item {
        TypeExpr::Named(name, args) => {
            if is_user_span(&te.span, user_source) {
                if let Some((target, target_path, summary, doc, is_record)) =
                    index.type_defs.get(name)
                {
                    let origin = find_ident_subrange(&te.span, name);
                    definitions.push(DefinitionLink {
                        origin,
                        target: *target,
                        target_path: target_path.clone(),
                    });
                    hovers.push(HoverEntry {
                        range: origin,
                        contents: format_sig_hover(name, summary, doc.as_deref()),
                    });
                    let kind = if *is_record {
                        SymbolKindTag::Record
                    } else {
                        SymbolKindTag::Type
                    };
                    let (key, is_exp) =
                        index.type_rename_key(name, target_path.as_deref(), *target, kind);
                    occurrences.push(SymbolOccurrence {
                        key,
                        name: name.clone(),
                        range: origin,
                        role: OccurrenceRole::Reference,
                        kind,
                        is_exported: is_exp,
                        is_builtin: false,
                        target_path: target_path.clone(),
                        target_range: Some(*target),
                    });
                }
            }
            for arg in args {
                collect_type_expr_refs(arg, user_source, index, hovers, definitions, occurrences);
            }
        }
        TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
            for x in xs {
                collect_type_expr_refs(x, user_source, index, hovers, definitions, occurrences);
            }
        }
        TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
            collect_type_expr_refs(inner, user_source, index, hovers, definitions, occurrences);
        }
        TypeExpr::Record { fields, .. } => {
            for (_, fty) in fields {
                collect_type_expr_refs(fty, user_source, index, hovers, definitions, occurrences);
            }
        }
        TypeExpr::Function { arg, ret, .. } => {
            collect_type_expr_refs(arg, user_source, index, hovers, definitions, occurrences);
            collect_type_expr_refs(ret, user_source, index, hovers, definitions, occurrences);
        }
        TypeExpr::Constrained {
            constraints,
            has_fields,
            ty,
        } => {
            for hf in has_fields {
                for (_, fty) in &hf.fields {
                    collect_type_expr_refs(
                        fty,
                        user_source,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                }
            }
            for c in constraints {
                if is_user_span(&c.span, user_source) {
                    if let Some((target, target_path, summary, doc)) =
                        index.trait_defs.get(&c.trait_name)
                    {
                        let origin = find_ident_subrange(&c.span, &c.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                        });
                        let (key, is_exp) = index.trait_rename_key(
                            &c.trait_name,
                            target_path.as_deref(),
                            *target,
                        );
                        occurrences.push(SymbolOccurrence {
                            key,
                            name: c.trait_name.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Trait,
                            is_exported: is_exp,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
            }
            collect_type_expr_refs(ty, user_source, index, hovers, definitions, occurrences);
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
    occurrences: &mut Vec<SymbolOccurrence>,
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
                        if is_mut_target {
                            push_symbol_ref_occurrence(
                                *sym,
                                &pat.span,
                                OccurrenceRole::Reference,
                                user_source,
                                names,
                                schemes,
                                index,
                                occurrences,
                            );
                        }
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
                occurrences,
            );
            collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions, occurrences);
        }
        Pattern::Lit(crate::common::Lit::Keyword(kw)) => {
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
                } else if let Some((target, target_path, summary, doc)) =
                    index.ctor_defs.get(label_name)
                {
                    let origin = find_ident_subrange(&pat.span, label_name);
                    definitions.push(DefinitionLink {
                        origin,
                        target: *target,
                        target_path: target_path.clone(),
                    });
                    hovers.push(HoverEntry {
                        range: origin,
                        contents: format_sig_hover(label_name, summary, doc.as_deref()),
                    });
                    occurrences.push(SymbolOccurrence {
                        key: index.anchored_key(
                            target_path.as_deref(),
                            *target,
                            SymbolKindTag::Constructor,
                        ),
                        name: label_name.clone(),
                        range: origin,
                        role: OccurrenceRole::Reference,
                        kind: SymbolKindTag::Constructor,
                        is_exported: true,
                        is_builtin: false,
                        target_path: target_path.clone(),
                        target_range: Some(*target),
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
                occurrences,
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
                occurrences,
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
                    occurrences,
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
                    occurrences,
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
                    occurrences,
                );
            }
        }
        Pattern::Record {
            name: rec_name,
            fields,
            ..
        } => {
            if let Some(rn) = rec_name {
                if is_user_span(&pat.span, user_source) {
                    if let Some((target, target_path, summary, doc, is_record)) =
                        index.type_defs.get(rn)
                    {
                        let origin = find_ident_subrange(&pat.span, rn);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(rn, summary, doc.as_deref()),
                        });
                        let kind = if *is_record {
                            SymbolKindTag::Record
                        } else {
                            SymbolKindTag::Type
                        };
                        let (key, is_exp) =
                            index.type_rename_key(rn, target_path.as_deref(), *target, kind);
                        occurrences.push(SymbolOccurrence {
                            key,
                            name: rn.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind,
                            is_exported: is_exp,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    } else if let Some((target, target_path, summary, doc)) =
                        index.ctor_defs.get(rn)
                    {
                        let origin = find_ident_subrange(&pat.span, rn);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(rn, summary, doc.as_deref()),
                        });
                        occurrences.push(SymbolOccurrence {
                            key: index.anchored_key(
                                target_path.as_deref(),
                                *target,
                                SymbolKindTag::Constructor,
                            ),
                            name: rn.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Constructor,
                            is_exported: true,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
            }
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
                    occurrences,
                );
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

/// Checks whether a record literal field `(fname, val_expr)` is written using
/// field punning (`Rec { x }` instead of `Rec { x = x }`).
fn is_punned_record_value_field(
    fname: &str,
    val: &Spanned<SST>,
    names: &HashMap<UniqueSymbol, String>,
    user_source: &Arc<Source>,
) -> Option<UniqueSymbol> {
    let SST::Base(Base::Symbol(sym)) = val.item else {
        return None;
    };
    if !is_user_span(&val.span, user_source) {
        return None;
    }
    if names.get(&sym).map(String::as_str) != Some(fname) {
        return None;
    }
    let before = val
        .span
        .source()
        .contents
        .get(..val.span.start())?
        .trim_end();
    if before.ends_with('=') {
        None
    } else {
        Some(sym)
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_hovers_and_refs(
    node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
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
                    push_symbol_ref_occurrence(
                        *sym,
                        &node.span,
                        OccurrenceRole::Reference,
                        user_source,
                        names,
                        schemes,
                        index,
                        occurrences,
                    );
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
                        .map(|(_, _, s, d, _)| (s.as_str(), d.as_deref()))
                        .unwrap_or((td.name.as_str(), None));
                    hovers.push(HoverEntry {
                        range: span_to_text_range(&node.span),
                        contents: format_sig_hover(&td.name, summary, doc),
                    });
                }
                match &td.body {
                    TypeDeclBody::Alias(te) => {
                        collect_type_expr_refs(
                            te,
                            user_source,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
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
                                    occurrences,
                                );
                            }
                        }
                    }
                    TypeDeclBody::Contract {
                        base, predicate, ..
                    } => {
                        collect_type_expr_refs(
                            base,
                            user_source,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                        collect_hovers_and_refs(
                            predicate,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                    TypeDeclBody::Record { fields, contract } => {
                        for (_, fte) in fields {
                            collect_type_expr_refs(
                                fte,
                                user_source,
                                index,
                                hovers,
                                definitions,
                                occurrences,
                            );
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
                                occurrences,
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
                        .map(|(_, _, s, d)| (s.as_str(), d.as_deref()))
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
                        collect_type_expr_refs(
                            &m.ty,
                            user_source,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                }
            }
            Base::Impl(imp) => {
                if is_user_span(&imp.trait_span, user_source) {
                    if let Some((target, target_path, summary, doc)) =
                        index.trait_defs.get(&imp.trait_name)
                    {
                        let origin = find_ident_subrange(&imp.trait_span, &imp.trait_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(&imp.trait_name, summary, doc.as_deref()),
                        });
                        let (key, is_exp) = index.trait_rename_key(
                            &imp.trait_name,
                            target_path.as_deref(),
                            *target,
                        );
                        occurrences.push(SymbolOccurrence {
                            key,
                            name: imp.trait_name.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Trait,
                            is_exported: is_exp,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
                for c in &imp.constraints {
                    if is_user_span(&c.span, user_source) {
                        if let Some((target, target_path, summary, doc)) =
                            index.trait_defs.get(&c.trait_name)
                        {
                            let origin = find_ident_subrange(&c.span, &c.trait_name);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                            hovers.push(HoverEntry {
                                range: origin,
                                contents: format_sig_hover(&c.trait_name, summary, doc.as_deref()),
                            });
                            let (key, is_exp) = index.trait_rename_key(
                                &c.trait_name,
                                target_path.as_deref(),
                                *target,
                            );
                            occurrences.push(SymbolOccurrence {
                                key,
                                name: c.trait_name.clone(),
                                range: origin,
                                role: OccurrenceRole::Reference,
                                kind: SymbolKindTag::Trait,
                                is_exported: is_exp,
                                is_builtin: false,
                                target_path: target_path.clone(),
                                target_range: Some(*target),
                            });
                        }
                    }
                }
                collect_type_expr_refs(
                    &imp.target,
                    user_source,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                for (m_name, m_span, body) in &imp.methods {
                    if is_user_span(m_span, user_source) {
                        if let Some((m_target, m_path)) = index
                            .trait_method_defs
                            .get(&(imp.trait_name.clone(), m_name.clone()))
                        {
                            let origin = find_ident_subrange(m_span, m_name);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *m_target,
                                target_path: m_path.clone(),
                            });
                            occurrences.push(SymbolOccurrence {
                                key: index.anchored_key(
                                    m_path.as_deref(),
                                    *m_target,
                                    SymbolKindTag::Function,
                                ),
                                name: m_name.clone(),
                                range: origin,
                                role: OccurrenceRole::Reference,
                                kind: SymbolKindTag::Function,
                                is_exported: true,
                                is_builtin: false,
                                target_path: m_path.clone(),
                                target_range: Some(*m_target),
                            });
                        }
                    }
                    collect_hovers_and_refs(
                        body,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                let is_use_stmt = is_user_span(&node.span, user_source)
                    && super::symbols::pattern_intersects_sym_set(
                        &pat.item,
                        &index.use_import_syms,
                    );
                collect_pattern_hovers(
                    pat,
                    false,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                if !is_use_stmt {
                    collect_hovers_and_refs(
                        rhs,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                } else if is_user_span(&rhs.span, user_source) {
                    // Still collect hover + semantic module occurrence on the module path in `use m.{ ... }`.
                    collect_hovers_and_refs(
                        rhs,
                        user_source,
                        names,
                        schemes,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                }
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
                    occurrences,
                );
                collect_hovers_and_refs(
                    rhs,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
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
                        occurrences,
                    );
                }
            }
            Base::Record(fs) => {
                for (fname, v) in fs {
                    if let Some(sym) = is_punned_record_value_field(fname, v, names, user_source) {
                        push_symbol_hover(sym, &v.span, user_source, names, schemes, index, hovers);
                        if let Some(&target) = index.sym_defs.get(&sym) {
                            definitions.push(DefinitionLink {
                                origin: span_to_text_range(&v.span),
                                target,
                                target_path: index.sym_def_paths.get(&sym).cloned(),
                            });
                        }
                        push_symbol_ref_occurrence(
                            sym,
                            &v.span,
                            OccurrenceRole::PunnedFieldVal,
                            user_source,
                            names,
                            schemes,
                            index,
                            occurrences,
                        );
                    } else {
                        collect_hovers_and_refs(
                            v,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                }
            }
            Base::NominalRecord(rec_name, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, target_path, summary, doc, is_record)) =
                        index.type_defs.get(rec_name)
                    {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if target_path.is_some() || range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                        }
                        let kind = if *is_record {
                            SymbolKindTag::Record
                        } else {
                            SymbolKindTag::Type
                        };
                        let (key, is_exp) = index.type_rename_key(
                            rec_name,
                            target_path.as_deref(),
                            *target,
                            kind,
                        );
                        occurrences.push(SymbolOccurrence {
                            key,
                            name: rec_name.clone(),
                            range,
                            role: OccurrenceRole::Reference,
                            kind,
                            is_exported: is_exp,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    } else if let Some((target, target_path, summary, doc)) =
                        index.ctor_defs.get(rec_name)
                    {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if target_path.is_some() || range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                        }
                        occurrences.push(SymbolOccurrence {
                            key: index.anchored_key(
                                target_path.as_deref(),
                                *target,
                                SymbolKindTag::Constructor,
                            ),
                            name: rec_name.clone(),
                            range,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Constructor,
                            is_exported: true,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
                for (fname, v) in fs {
                    if let Some(sym) = is_punned_record_value_field(fname, v, names, user_source) {
                        push_symbol_hover(sym, &v.span, user_source, names, schemes, index, hovers);
                        if let Some(&target) = index.sym_defs.get(&sym) {
                            definitions.push(DefinitionLink {
                                origin: span_to_text_range(&v.span),
                                target,
                                target_path: index.sym_def_paths.get(&sym).cloned(),
                            });
                        }
                        push_symbol_ref_occurrence(
                            sym,
                            &v.span,
                            OccurrenceRole::PunnedFieldVal,
                            user_source,
                            names,
                            schemes,
                            index,
                            occurrences,
                        );
                    } else {
                        collect_hovers_and_refs(
                            v,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                }
            }
            Base::RecordUpdate(b, fs) => {
                collect_hovers_and_refs(
                    b,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                for (fname, v) in fs {
                    if let Some(sym) = is_punned_record_value_field(fname, v, names, user_source) {
                        push_symbol_hover(sym, &v.span, user_source, names, schemes, index, hovers);
                        if let Some(&target) = index.sym_defs.get(&sym) {
                            definitions.push(DefinitionLink {
                                origin: span_to_text_range(&v.span),
                                target,
                                target_path: index.sym_def_paths.get(&sym).cloned(),
                            });
                        }
                        push_symbol_ref_occurrence(
                            sym,
                            &v.span,
                            OccurrenceRole::PunnedFieldVal,
                            user_source,
                            names,
                            schemes,
                            index,
                            occurrences,
                        );
                    } else {
                        collect_hovers_and_refs(
                            v,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                }
            }
            Base::NominalRecordUpdate(rec_name, b, fs) => {
                if is_user_span(&node.span, user_source) {
                    if let Some((target, target_path, summary, doc, is_record)) =
                        index.type_defs.get(rec_name)
                    {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if target_path.is_some() || range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                        }
                        let kind = if *is_record {
                            SymbolKindTag::Record
                        } else {
                            SymbolKindTag::Type
                        };
                        let (key, is_exp) = index.type_rename_key(
                            rec_name,
                            target_path.as_deref(),
                            *target,
                            kind,
                        );
                        occurrences.push(SymbolOccurrence {
                            key,
                            name: rec_name.clone(),
                            range,
                            role: OccurrenceRole::Reference,
                            kind,
                            is_exported: is_exp,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    } else if let Some((target, target_path, summary, doc)) =
                        index.ctor_defs.get(rec_name)
                    {
                        let range = find_ident_subrange(&node.span, rec_name);
                        hovers.push(HoverEntry {
                            range,
                            contents: format_sig_hover(rec_name, summary, doc.as_deref()),
                        });
                        if target_path.is_some() || range != *target {
                            definitions.push(DefinitionLink {
                                origin: range,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                        }
                        occurrences.push(SymbolOccurrence {
                            key: index.anchored_key(
                                target_path.as_deref(),
                                *target,
                                SymbolKindTag::Constructor,
                            ),
                            name: rec_name.clone(),
                            range,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Constructor,
                            is_exported: true,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
                collect_hovers_and_refs(
                    b,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                for (fname, v) in fs {
                    if let Some(sym) = is_punned_record_value_field(fname, v, names, user_source) {
                        push_symbol_hover(sym, &v.span, user_source, names, schemes, index, hovers);
                        if let Some(&target) = index.sym_defs.get(&sym) {
                            definitions.push(DefinitionLink {
                                origin: span_to_text_range(&v.span),
                                target,
                                target_path: index.sym_def_paths.get(&sym).cloned(),
                            });
                        }
                        push_symbol_ref_occurrence(
                            sym,
                            &v.span,
                            OccurrenceRole::PunnedFieldVal,
                            user_source,
                            names,
                            schemes,
                            index,
                            occurrences,
                        );
                    } else {
                        collect_hovers_and_refs(
                            v,
                            user_source,
                            names,
                            schemes,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
                    }
                }
            }
            Base::Field(r, field_name) => {
                collect_hovers_and_refs(
                    r,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                if is_user_span(&node.span, user_source) {
                    let tail_start = r.span.end().min(node.span.end());
                    let tail_len = node.span.end().saturating_sub(tail_start);
                    let tail_span = Span::new(node.span.source(), tail_start, tail_len);
                    let origin = find_ident_subrange(&tail_span, field_name);
                    let mut emitted_hover = false;
                    let mut emitted_occ = false;
                    if let Some(mod_sym) = resolve_module_sym(r, index) {
                        if let Some((target, detail, doc)) =
                            index.module_members.get(&(mod_sym, field_name.clone()))
                        {
                            let target_path = index
                                .module_member_paths
                                .get(&(mod_sym, field_name.clone()))
                                .cloned();
                            let rename_anchor = index
                                .module_member_rename_anchors
                                .get(&(mod_sym, field_name.clone()))
                                .copied()
                                .unwrap_or(*target);
                            let member_kind = index
                                .module_member_kinds
                                .get(&(mod_sym, field_name.clone()))
                                .copied()
                                .unwrap_or(SymbolKindTag::Value);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                            occurrences.push(SymbolOccurrence {
                                key: index.anchored_key(
                                    target_path.as_deref(),
                                    rename_anchor,
                                    member_kind,
                                ),
                                name: field_name.clone(),
                                range: origin,
                                role: OccurrenceRole::ModuleMember,
                                kind: member_kind,
                                is_exported: true,
                                is_builtin: false,
                                target_path,
                                target_range: Some(*target),
                            });
                            emitted_occ = true;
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
                        if let Some(res) = index.side_table.field_resolutions.get(&node.span.key())
                        {
                            match res {
                                crate::compiler::unify::FieldResolution::ModuleExport {
                                    field,
                                    scheme,
                                } => {
                                    let sig = format_user_scheme(scheme);
                                    hovers.push(HoverEntry {
                                        range: origin,
                                        contents: format_sig_hover(field, &sig, None),
                                    });
                                    if !emitted_occ {
                                        let kind = if sig.contains("->") {
                                            SymbolKindTag::Function
                                        } else {
                                            SymbolKindTag::Value
                                        };
                                        occurrences.push(SymbolOccurrence {
                                            key: SymbolTargetKey::Local(usize::MAX),
                                            name: field.clone(),
                                            range: origin,
                                            role: OccurrenceRole::ModuleMember,
                                            kind,
                                            is_exported: false,
                                            is_builtin: true,
                                            target_path: None,
                                            target_range: None,
                                        });
                                        emitted_occ = true;
                                    }
                                }
                                crate::compiler::unify::FieldResolution::RecordField {
                                    field,
                                    ty,
                                } => {
                                    let field_scheme = Scheme::mono(ty.clone());
                                    let label = if !field.is_empty()
                                        && field.bytes().all(|b| b.is_ascii_digit())
                                    {
                                        format!(".{}", field)
                                    } else {
                                        field.clone()
                                    };
                                    hovers.push(HoverEntry {
                                        range: origin,
                                        contents: format_sig_hover(
                                            &label,
                                            &format_user_scheme(&field_scheme),
                                            None,
                                        ),
                                    });
                                }
                            }
                        }
                    }
                    if !emitted_occ {
                        occurrences.push(SymbolOccurrence {
                            key: SymbolTargetKey::Local(usize::MAX),
                            name: field_name.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Field,
                            is_exported: false,
                            is_builtin: true,
                            target_path: None,
                            target_range: None,
                        });
                    }
                }
            }
            Base::TypeAscribe(r, ty_expr) => {
                collect_hovers_and_refs(
                    r,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                collect_type_expr_refs(
                    ty_expr,
                    user_source,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
            }
            Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r) => {
                collect_hovers_and_refs(
                    r,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_hovers_and_refs(
                    l,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                collect_hovers_and_refs(
                    r,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
            }
            Base::If(c, t, e) => {
                collect_hovers_and_refs(
                    c,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                collect_hovers_and_refs(
                    t,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                collect_hovers_and_refs(
                    e,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
            }
            Base::Match(s, arms) => {
                collect_hovers_and_refs(
                    s,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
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
                        occurrences,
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
                            occurrences,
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
                        occurrences,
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
                    occurrences,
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
                            occurrences,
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
                        occurrences,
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
                    occurrences,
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
                        occurrences,
                    );
                }
            }
            Base::Builtin(b) => {
                if is_user_span(&node.span, user_source) {
                    let sig = Unifier::builtin_signature(*b);
                    let range = span_to_text_range(&node.span);
                    hovers.push(HoverEntry {
                        range,
                        contents: format!(
                            "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                            b.name(),
                            sig
                        ),
                    });
                    occurrences.push(SymbolOccurrence {
                        key: SymbolTargetKey::Local(usize::MAX),
                        name: b.name().to_string(),
                        range,
                        role: OccurrenceRole::Reference,
                        kind: SymbolKindTag::Function,
                        is_exported: false,
                        is_builtin: true,
                        target_path: None,
                        target_range: None,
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
                    } else if let Some((target, target_path, summary, doc)) =
                        index.ctor_defs.get(label_name)
                    {
                        let origin = span_to_text_range(&node.span);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(label_name, summary, doc.as_deref()),
                        });
                        occurrences.push(SymbolOccurrence {
                            key: index.anchored_key(
                                target_path.as_deref(),
                                *target,
                                SymbolKindTag::Constructor,
                            ),
                            name: label_name.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Constructor,
                            is_exported: true,
                            is_builtin: false,
                            target_path: target_path.clone(),
                            target_range: Some(*target),
                        });
                    }
                }
            }
            Base::Lit(crate::common::Lit::Keyword(kw)) => {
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
                occurrences,
            );
            collect_hovers_and_refs(
                &sl.body,
                user_source,
                names,
                schemes,
                index,
                hovers,
                definitions,
                occurrences,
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
                occurrences,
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
                occurrences,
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
                        occurrences,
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
                    occurrences,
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
                        occurrences,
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
                    occurrences,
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
                occurrences,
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
                    occurrences,
                );
                collect_hovers_and_refs(
                    &arm.body,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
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
                occurrences,
            );
        }
    }
}
