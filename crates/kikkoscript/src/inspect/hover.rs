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
    root: &Spanned<TypeExpr>,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    let mut stack: Vec<&Spanned<TypeExpr>> = vec![root];
    while let Some(te) = stack.pop() {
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
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            TypeExpr::Tuple(xs) | TypeExpr::Union(xs) | TypeExpr::Intersection(xs) => {
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            TypeExpr::List(inner) | TypeExpr::Neg(inner) => {
                stack.push(inner);
            }
            TypeExpr::Record { fields, .. } => {
                for (_, fty) in fields.iter().rev() {
                    stack.push(fty);
                }
            }
            TypeExpr::Function { arg, ret, .. } => {
                stack.push(ret);
                stack.push(arg);
            }
            TypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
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
                stack.push(ty);
                for hf in has_fields.iter().rev() {
                    for (_, fty) in hf.fields.iter().rev() {
                        stack.push(fty);
                    }
                }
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
}

#[allow(clippy::too_many_arguments)]
fn collect_pattern_hovers(
    root: &Spanned<Pattern<UniqueSymbol>>,
    is_mut_target: bool,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    enum PatHoverWork<'a> {
        Pat(&'a Spanned<Pattern<UniqueSymbol>>),
        TypeExpr(&'a Spanned<TypeExpr>),
    }

    let mut stack: Vec<PatHoverWork<'_>> = vec![PatHoverWork::Pat(root)];
    while let Some(item) = stack.pop() {
        let pat = match item {
            PatHoverWork::TypeExpr(ty_expr) => {
                collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions, occurrences);
                continue;
            }
            PatHoverWork::Pat(p) => p,
        };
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
                stack.push(PatHoverWork::TypeExpr(ty_expr));
                stack.push(PatHoverWork::Pat(inner));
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
                    } else {
                        // Prelude / built-in constructor pattern (e.g. `Token-Tree::List`,
                        // `Some`, `Ok`) so semantic tokens classify it as `TOK_ENUM_MEMBER`
                        // even when its name overlaps a built-in type such as `List`.
                        let origin = find_ident_subrange(&pat.span, label_name);
                        occurrences.push(SymbolOccurrence {
                            key: SymbolTargetKey::Local(usize::MAX),
                            name: label_name.clone(),
                            range: origin,
                            role: OccurrenceRole::Reference,
                            kind: SymbolKindTag::Constructor,
                            is_exported: false,
                            is_builtin: true,
                            target_path: None,
                            target_range: None,
                        });
                    }
                }
                stack.push(PatHoverWork::Pat(inner));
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
                stack.push(PatHoverWork::Pat(inner));
            }
            Pattern::Tuple(xs) => {
                for x in xs.iter().rev() {
                    stack.push(PatHoverWork::Pat(x));
                }
            }
            Pattern::List { head, rest } => {
                if let Some(r) = rest {
                    stack.push(PatHoverWork::Pat(r));
                }
                for x in head.iter().rev() {
                    stack.push(PatHoverWork::Pat(x));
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
                for (_, p) in fields.iter().rev() {
                    stack.push(PatHoverWork::Pat(p));
                }
            }
            Pattern::Wildcard | Pattern::Lit(_) => {}
        }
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
fn push_nominal_record_ref(
    rec_name: &str,
    node_span: &Span,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    if !is_user_span(node_span, user_source) {
        return;
    }
    if let Some((target, target_path, summary, doc, is_record)) = index.type_defs.get(rec_name) {
        let range = find_ident_subrange(node_span, rec_name);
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
        let (key, is_exp) = index.type_rename_key(rec_name, target_path.as_deref(), *target, kind);
        occurrences.push(SymbolOccurrence {
            key,
            name: rec_name.to_string(),
            range,
            role: OccurrenceRole::Reference,
            kind,
            is_exported: is_exp,
            is_builtin: false,
            target_path: target_path.clone(),
            target_range: Some(*target),
        });
    } else if let Some((target, target_path, summary, doc)) = index.ctor_defs.get(rec_name) {
        let range = find_ident_subrange(node_span, rec_name);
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
            key: index.anchored_key(target_path.as_deref(), *target, SymbolKindTag::Constructor),
            name: rec_name.to_string(),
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

#[allow(clippy::too_many_arguments)]
fn push_field_tail_hover(
    node_span: &Span,
    r: &Spanned<SST>,
    field_name: &str,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    if !is_user_span(node_span, user_source) {
        return;
    }
    let tail_start = r.span.end().min(node_span.end());
    let tail_len = node_span.end().saturating_sub(tail_start);
    let tail_span = Span::new(node_span.source(), tail_start, tail_len);
    let origin = find_ident_subrange(&tail_span, field_name);
    let mut emitted_hover = false;
    let mut emitted_occ = false;
    if let Some(mod_sym) = resolve_module_sym(r, index) {
        if let Some((target, detail, doc)) =
            index.module_members.get(&(mod_sym, field_name.to_string()))
        {
            let target_path = index
                .module_member_paths
                .get(&(mod_sym, field_name.to_string()))
                .cloned();
            let rename_anchor = index
                .module_member_rename_anchors
                .get(&(mod_sym, field_name.to_string()))
                .copied()
                .unwrap_or(*target);
            let member_kind = index
                .module_member_kinds
                .get(&(mod_sym, field_name.to_string()))
                .copied()
                .unwrap_or(SymbolKindTag::Value);
            definitions.push(DefinitionLink {
                origin,
                target: *target,
                target_path: target_path.clone(),
            });
            occurrences.push(SymbolOccurrence {
                key: index.anchored_key(target_path.as_deref(), rename_anchor, member_kind),
                name: field_name.to_string(),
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
                let mod_name = names.get(&mod_sym).map(String::as_str).unwrap_or("mod");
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
        if let Some(res) = index.side_table.field_resolutions.get(&node_span.key()) {
            match res {
                crate::compiler::unify::FieldResolution::ModuleExport { field, scheme } => {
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
                crate::compiler::unify::FieldResolution::RecordField { field, ty } => {
                    let field_scheme = Scheme::mono(ty.clone());
                    let label = if !field.is_empty() && field.bytes().all(|b| b.is_ascii_digit()) {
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
            name: field_name.to_string(),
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

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_hovers_and_refs(
    root: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    enum HoverWork<'a> {
        Node(&'a Spanned<SST>),
        Pat(&'a Spanned<Pattern<UniqueSymbol>>, bool),
        TypeExpr(&'a Spanned<TypeExpr>),
        FieldTail(&'a Span, &'a Spanned<SST>, &'a str),
        RecordField(&'a str, &'a Spanned<SST>),
        ImplMethodRef(&'a str, &'a str, &'a Span),
    }

    let mut stack: Vec<HoverWork<'_>> = vec![HoverWork::Node(root)];
    while let Some(item) = stack.pop() {
        let node = match item {
            HoverWork::Pat(pat, is_mut_target) => {
                collect_pattern_hovers(
                    pat,
                    is_mut_target,
                    user_source,
                    names,
                    schemes,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                continue;
            }
            HoverWork::TypeExpr(ty_expr) => {
                collect_type_expr_refs(ty_expr, user_source, index, hovers, definitions, occurrences);
                continue;
            }
            HoverWork::FieldTail(node_span, r, field_name) => {
                push_field_tail_hover(
                    node_span,
                    r,
                    field_name,
                    user_source,
                    names,
                    index,
                    hovers,
                    definitions,
                    occurrences,
                );
                continue;
            }
            HoverWork::RecordField(fname, v) => {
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
                    stack.push(HoverWork::Node(v));
                }
                continue;
            }
            HoverWork::ImplMethodRef(trait_name, m_name, m_span) => {
                if is_user_span(m_span, user_source) {
                    if let Some((m_target, m_path)) = index
                        .trait_method_defs
                        .get(&(trait_name.to_string(), m_name.to_string()))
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
                            name: m_name.to_string(),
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
                continue;
            }
            HoverWork::Node(n) => n,
        };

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
                        let doc = index
                            .doc_by_target_line
                            .get(&range.start_line)
                            .map(String::as_str);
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
                            stack.push(HoverWork::TypeExpr(te));
                        }
                        TypeDeclBody::Adt(variants) => {
                            for v in variants.iter().rev() {
                                if let Some(ref payload) = v.payload {
                                    stack.push(HoverWork::TypeExpr(payload));
                                }
                            }
                        }
                        TypeDeclBody::Contract {
                            base, predicate, ..
                        } => {
                            stack.push(HoverWork::Node(predicate));
                            stack.push(HoverWork::TypeExpr(base));
                        }
                        TypeDeclBody::Record { fields, contract } => {
                            if let Some(c) = contract {
                                stack.push(HoverWork::Node(&c.predicate));
                            }
                            for (_, fte) in fields.iter().rev() {
                                stack.push(HoverWork::TypeExpr(fte));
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
                        }
                        for m in tr.methods.iter().rev() {
                            stack.push(HoverWork::TypeExpr(&m.ty));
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
                                    contents: format_sig_hover(
                                        &c.trait_name,
                                        summary,
                                        doc.as_deref(),
                                    ),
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
                    for (m_name, m_span, body) in imp.methods.iter().rev() {
                        stack.push(HoverWork::Node(body));
                        stack.push(HoverWork::ImplMethodRef(
                            imp.trait_name.as_str(),
                            m_name.as_str(),
                            m_span,
                        ));
                    }
                    stack.push(HoverWork::TypeExpr(&imp.target));
                }
                Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                    let is_use_stmt = is_user_span(&node.span, user_source)
                        && super::symbols::pattern_intersects_sym_set(
                            &pat.item,
                            &index.use_import_syms,
                        );
                    if !is_use_stmt || is_user_span(&rhs.span, user_source) {
                        stack.push(HoverWork::Node(rhs));
                    }
                    stack.push(HoverWork::Pat(pat, false));
                }
                Base::MutAssign(pat, rhs) => {
                    stack.push(HoverWork::Node(rhs));
                    stack.push(HoverWork::Pat(pat, true));
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs.iter().rev() {
                        stack.push(HoverWork::Node(x));
                    }
                }
                Base::Record(fs) => {
                    for (fname, v) in fs.iter().rev() {
                        stack.push(HoverWork::RecordField(fname.as_str(), v));
                    }
                }
                Base::NominalRecord(rec_name, fs) => {
                    push_nominal_record_ref(
                        rec_name,
                        &node.span,
                        user_source,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                    for (fname, v) in fs.iter().rev() {
                        stack.push(HoverWork::RecordField(fname.as_str(), v));
                    }
                }
                Base::RecordUpdate(b, fs) => {
                    for (fname, v) in fs.iter().rev() {
                        stack.push(HoverWork::RecordField(fname.as_str(), v));
                    }
                    stack.push(HoverWork::Node(b));
                }
                Base::NominalRecordUpdate(rec_name, b, fs) => {
                    push_nominal_record_ref(
                        rec_name,
                        &node.span,
                        user_source,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                    for (fname, v) in fs.iter().rev() {
                        stack.push(HoverWork::RecordField(fname.as_str(), v));
                    }
                    stack.push(HoverWork::Node(b));
                }
                Base::Field(r, field_name) => {
                    stack.push(HoverWork::FieldTail(&node.span, r, field_name.as_str()));
                    stack.push(HoverWork::Node(r));
                }
                Base::TypeAscribe(r, ty_expr) => {
                    stack.push(HoverWork::TypeExpr(ty_expr));
                    stack.push(HoverWork::Node(r));
                }
                Base::UnaryOp(_, r)
                | Base::Module(r, _)
                | Base::Raise(r)
                | Base::Warn(r)
                | Base::Defer(r) => {
                    stack.push(HoverWork::Node(r));
                }
                Base::BinOp(_, l, r) | Base::Call(l, r) => {
                    stack.push(HoverWork::Node(r));
                    stack.push(HoverWork::Node(l));
                }
                Base::If(c, t, e) => {
                    stack.push(HoverWork::Node(e));
                    stack.push(HoverWork::Node(t));
                    stack.push(HoverWork::Node(c));
                }
                Base::Match(s, arms) => {
                    for arm in arms.iter().rev() {
                        stack.push(HoverWork::Node(&arm.body));
                        if let Some(g) = &arm.guard {
                            stack.push(HoverWork::Node(g));
                        }
                        stack.push(HoverWork::Pat(&arm.pattern, false));
                    }
                    stack.push(HoverWork::Node(s));
                }
                Base::Handle { body, arms, .. } => {
                    for arm in arms.iter().rev() {
                        stack.push(HoverWork::Node(&arm.body));
                        if let Some(g) = &arm.guard {
                            stack.push(HoverWork::Node(g));
                        }
                    }
                    stack.push(HoverWork::Node(body));
                }
                Base::Restart { body, arms } => {
                    for arm in arms.iter().rev() {
                        stack.push(HoverWork::Node(&arm.body));
                    }
                    stack.push(HoverWork::Node(body));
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
                        } else {
                            // Prelude / built-in constructor value (e.g. `Token-Tree::List`,
                            // `Some`, `Ok`) so semantic tokens classify it as `TOK_ENUM_MEMBER`
                            // even when its name overlaps a built-in type such as `List`.
                            let origin = span_to_text_range(&node.span);
                            occurrences.push(SymbolOccurrence {
                                key: SymbolTargetKey::Local(usize::MAX),
                                name: label_name.clone(),
                                range: origin,
                                role: OccurrenceRole::Reference,
                                kind: SymbolKindTag::Constructor,
                                is_exported: false,
                                is_builtin: true,
                                target_path: None,
                                target_range: None,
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
                stack.push(HoverWork::Node(&sl.body));
                stack.push(HoverWork::Pat(&sl.arg, false));
            }
            SST::ScopedModule(sm) => {
                stack.push(HoverWork::Node(&sm.body));
            }
            SST::ScopedHandle(sh) => {
                for arm in sh.arms.iter().rev() {
                    stack.push(HoverWork::Node(&arm.body));
                    if let Some(g) = &arm.guard {
                        stack.push(HoverWork::Node(g));
                    }
                    stack.push(HoverWork::Pat(&arm.pattern, false));
                    if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                        stack.push(HoverWork::Node(eff_expr));
                    }
                }
                stack.push(HoverWork::Node(&sh.body));
            }
            SST::ScopedRestart(sr) => {
                for arm in sr.arms.iter().rev() {
                    stack.push(HoverWork::Node(&arm.body));
                    stack.push(HoverWork::Pat(&arm.pattern, false));
                }
                stack.push(HoverWork::Node(&sr.body));
            }
            SST::ScopedDefer(sd) => {
                stack.push(HoverWork::Node(&sd.body));
            }
        }
    }
}
