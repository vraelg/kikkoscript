use crate::{
    common::{Scheme, Source, Span, Spanned, Ty},
    compat::*,
    compiler::Unifier,
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, TypeExpr, SST},
    },
};

use super::{
    docs::{builtin_condition_hover, format_sig_hover, format_user_scheme_capped},
    is_user_span, span_to_text_range,
    symbols::{compact_source_snippet, find_ident_subrange, resolve_module_sym, DefIndex},
    DefinitionLink, HoverEntry, OccurrenceRole, SymbolKindTag, SymbolOccurrence, SymbolTargetKey,
    TextRange,
};

/// Maximum rendered byte length of a single hover entry (`HoverEntry::contents`).
pub const MAX_HOVER_ENTRY_BYTES: usize = 4096;

/// Maximum cumulative byte budget across all `HoverEntry::contents` in a single
/// [`DocumentAnalysis`](super::DocumentAnalysis).
pub const MAX_TOTAL_HOVER_BYTES: usize = 512 * 1024;

fn is_function_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Function { .. } => true,
        Ty::Intersection(members) => members.iter().any(is_function_ty),
        _ => false,
    }
}

/// Truncates a rendered hover Markdown string to at most `max_bytes` UTF-8
/// bytes, appending a clear `...` marker and closing any open triple-backtick
/// code fence cleanly.
pub(super) fn truncate_hover_contents(contents: String, max_bytes: usize) -> String {
    if contents.len() <= max_bytes {
        return contents;
    }
    if max_bytes < 8 {
        let mut cut = max_bytes.min(contents.len());
        while cut > 0 && !contents.is_char_boundary(cut) {
            cut -= 1;
        }
        return contents[..cut].to_string();
    }
    let fence_suffix = "...\n```";
    let plain_suffix = "...";
    let mut cut = max_bytes.saturating_sub(plain_suffix.len()).min(contents.len());
    while cut > 0 && !contents.is_char_boundary(cut) {
        cut -= 1;
    }
    let prefix = &contents[..cut];
    if prefix.matches("```").count() % 2 == 1 {
        let mut fcut = max_bytes
            .saturating_sub(fence_suffix.len())
            .min(contents.len());
        while fcut > 0 && !contents.is_char_boundary(fcut) {
            fcut -= 1;
        }
        let fprefix = contents[..fcut].trim_end_matches([' ', '\t', '\r', '\n']);
        let mut out = String::with_capacity(fprefix.len() + fence_suffix.len());
        out.push_str(fprefix);
        out.push_str(fence_suffix);
        return out;
    }
    let clean = prefix.trim_end_matches([' ', '\t', '\r', '\n']);
    let mut out = String::with_capacity(clean.len() + plain_suffix.len());
    out.push_str(clean);
    out.push_str(plain_suffix);
    out
}

/// Enforces both per-entry (`max_entry_bytes`) and cumulative (`max_total_bytes`)
/// byte budgets across an existing hover list in-place, returning `(used_bytes, exhausted)`.
pub(super) fn enforce_hover_budgets_with(
    hovers: &mut Vec<HoverEntry>,
    max_entry_bytes: usize,
    max_total_bytes: usize,
) -> (usize, bool) {
    let mut used = 0usize;
    let mut keep = 0usize;
    let mut exhausted = false;
    for entry in hovers.iter_mut() {
        let truncated = truncate_hover_contents(core::mem::take(&mut entry.contents), max_entry_bytes);
        if used.saturating_add(truncated.len()) > max_total_bytes {
            exhausted = true;
            break;
        }
        used = used.saturating_add(truncated.len());
        entry.contents = truncated;
        keep += 1;
    }
    hovers.truncate(keep);
    (used, exhausted || used >= max_total_bytes)
}

pub(super) fn enforce_hover_budgets(hovers: &mut Vec<HoverEntry>) {
    let _ = enforce_hover_budgets_with(hovers, MAX_HOVER_ENTRY_BYTES, MAX_TOTAL_HOVER_BYTES);
}

struct HoverSink<'a> {
    entries: &'a mut Vec<HoverEntry>,
    used_bytes: usize,
    max_entry_bytes: usize,
    max_total_bytes: usize,
    exhausted: bool,
    scheme_cache: HashMap<UniqueSymbol, String>,
}

impl<'a> HoverSink<'a> {
    fn new(
        entries: &'a mut Vec<HoverEntry>,
        max_entry_bytes: usize,
        max_total_bytes: usize,
    ) -> Self {
        let (used_bytes, exhausted) =
            enforce_hover_budgets_with(entries, max_entry_bytes, max_total_bytes);
        Self {
            entries,
            used_bytes,
            max_entry_bytes,
            max_total_bytes,
            exhausted,
            scheme_cache: HashMap::new(),
        }
    }

    #[inline]
    fn is_exhausted(&self) -> bool {
        self.exhausted || self.used_bytes >= self.max_total_bytes
    }

    fn push(&mut self, range: TextRange, contents: String) {
        if self.is_exhausted() {
            return;
        }
        let capped = truncate_hover_contents(contents, self.max_entry_bytes);
        if self.used_bytes.saturating_add(capped.len()) > self.max_total_bytes {
            self.exhausted = true;
            return;
        }
        self.used_bytes = self.used_bytes.saturating_add(capped.len());
        self.entries.push(HoverEntry {
            range,
            contents: capped,
        });
    }

    fn format_cached_scheme(&mut self, sym: UniqueSymbol, scheme: &Scheme) -> String {
        if let Some(cached) = self.scheme_cache.get(&sym) {
            return cached.clone();
        }
        let formatted = format_user_scheme_capped(scheme, self.max_entry_bytes);
        self.scheme_cache.insert(sym, formatted.clone());
        formatted
    }
}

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
        if is_function_ty(&sch.ty) {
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
    hovers: &mut HoverSink<'_>,
) {
    if hovers.is_exhausted() || !is_user_span(span, user_source) {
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
    let max_sig_bytes = hovers.max_entry_bytes;
    let detail = if let Some(scheme) = schemes.get(&sym) {
        if scheme.ty_vars.is_empty() && scheme.trait_bounds.is_empty() {
            if let Some(narrowed) = index.side_table.expr_types.get(&span.key()).filter(|ty| {
                !matches!(
                    ty,
                    Ty::Named(qn, _) if qn == crate::compiler::unify::STD_MAP_PATH_MODULE_TY_NAME
                )
            }) {
                format_user_scheme_capped(&Scheme::mono(narrowed.clone()), max_sig_bytes)
            } else {
                hovers.format_cached_scheme(sym, scheme)
            }
        } else {
            hovers.format_cached_scheme(sym, scheme)
        }
    } else if let Some(ty) = index.side_table.expr_types.get(&span.key()) {
        format_user_scheme_capped(&Scheme::mono(ty.clone()), max_sig_bytes)
    } else {
        return;
    };
    hovers.push(
        span_to_text_range(span),
        format_sig_hover(name, &detail, doc),
    );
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
fn push_trait_ref(
    trait_name: &str,
    span: &Span,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut HoverSink<'_>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    if !is_user_span(span, user_source) {
        return;
    }
    let Some((target, target_path, summary, doc)) = index.trait_defs.get(trait_name) else {
        return;
    };
    let origin = find_ident_subrange(span, trait_name);
    definitions.push(DefinitionLink {
        origin,
        target: *target,
        target_path: target_path.clone(),
    });
    hovers.push(origin, format_sig_hover(trait_name, summary, doc.as_deref()));
    let (key, is_exp) = index.trait_rename_key(trait_name, target_path.as_deref(), *target);
    occurrences.push(SymbolOccurrence {
        key,
        name: trait_name.to_string(),
        range: origin,
        role: OccurrenceRole::Reference,
        kind: SymbolKindTag::Trait,
        is_exported: is_exp,
        is_builtin: false,
        target_path: target_path.clone(),
        target_range: Some(*target),
    });
}

#[allow(clippy::too_many_arguments)]
fn collect_type_expr_refs(
    root: &Spanned<TypeExpr>,
    user_source: &Arc<Source>,
    index: &DefIndex,
    hovers: &mut HoverSink<'_>,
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
                        hovers.push(origin, format_sig_hover(name, summary, doc.as_deref()));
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
                    push_trait_ref(
                        &c.trait_name,
                        &c.span,
                        user_source,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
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
            | TypeExpr::LitKeyword(_)
            | TypeExpr::InferIntersection => {}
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
    hovers: &mut HoverSink<'_>,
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
                if is_user_span(&pat.span, user_source) && is_user_span(&inner.span, user_source) {
                    if let Pattern::Symbol(sym) = &inner.item {
                        let outer_start = pat.span.start();
                        if outer_start < inner.span.start() {
                            if let Some(name) = names.get(sym) {
                                for off in super::symbols::collect_stacked_sig_head_offsets(
                                    &user_source.contents,
                                    outer_start,
                                    inner.span.start(),
                                    name,
                                ) {
                                    let sig_span = Span::new(user_source, off, name.len());
                                    push_symbol_hover(
                                        *sym,
                                        &sig_span,
                                        user_source,
                                        names,
                                        schemes,
                                        index,
                                        hovers,
                                    );
                                }
                            }
                        }
                        if matches!(ty_expr.item, TypeExpr::InferIntersection)
                            && is_user_span(&ty_expr.span, user_source)
                        {
                            push_symbol_hover(
                                *sym,
                                &ty_expr.span,
                                user_source,
                                names,
                                schemes,
                                index,
                                hovers,
                            );
                        }
                    }
                }
                stack.push(PatHoverWork::TypeExpr(ty_expr));
                stack.push(PatHoverWork::Pat(inner));
            }
            Pattern::Lit(crate::common::Lit::Keyword(kw)) => {
                if is_user_span(&pat.span, user_source) {
                    let full = format!(":{}", kw);
                    if let Some(doc) = builtin_condition_hover(&full) {
                        hovers.push(span_to_text_range(&pat.span), doc);
                    }
                }
            }
            Pattern::Label(label_name, inner) => {
                if is_user_span(&pat.span, user_source) {
                    if let Some(doc) = builtin_condition_hover(label_name) {
                        let label_len = label_name.len().min(pat.span.len());
                        let label_span = Span::new(pat.span.source(), pat.span.start(), label_len);
                        hovers.push(span_to_text_range(&label_span), doc);
                    } else if let Some((target, target_path, summary, doc)) =
                        index.ctor_defs.get(label_name)
                    {
                        let origin = find_ident_subrange(&pat.span, label_name);
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: target_path.clone(),
                        });
                        hovers.push(origin, format_sig_hover(label_name, summary, doc.as_deref()));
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
                            hovers.push(origin, format_sig_hover(rn, summary, doc.as_deref()));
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
                            hovers.push(origin, format_sig_hover(rn, summary, doc.as_deref()));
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
            Pattern::Or(alts) => {
                for alt in alts.iter().rev() {
                    stack.push(PatHoverWork::Pat(alt));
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
    hovers: &mut HoverSink<'_>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    if !is_user_span(node_span, user_source) {
        return;
    }
    if let Some((target, target_path, summary, doc, is_record)) = index.type_defs.get(rec_name) {
        let range = find_ident_subrange(node_span, rec_name);
        hovers.push(range, format_sig_hover(rec_name, summary, doc.as_deref()));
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
        hovers.push(range, format_sig_hover(rec_name, summary, doc.as_deref()));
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
    hovers: &mut HoverSink<'_>,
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
                if !hovers.is_exhausted() {
                    let mod_name = names.get(&mod_sym).map(String::as_str).unwrap_or("mod");
                    hovers.push(
                        origin,
                        format_sig_hover(
                            &format!("{}.{}", mod_name, field_name),
                            d,
                            doc.as_deref(),
                        ),
                    );
                }
                emitted_hover = true;
            }
        }
    }
    if !emitted_hover {
        if let Some(res) = index.side_table.field_resolutions.get(&node_span.key()) {
            match res {
                crate::compiler::unify::FieldResolution::ModuleExport { field, scheme } => {
                    if !hovers.is_exhausted() {
                        let sig = format_user_scheme_capped(scheme, hovers.max_entry_bytes);
                        hovers.push(origin, format_sig_hover(field, &sig, None));
                    }
                    if !emitted_occ {
                        let kind = if is_function_ty(&scheme.ty) {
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
                    if !hovers.is_exhausted() {
                        let field_scheme = Scheme::mono(ty.clone());
                        let label = if !field.is_empty() && field.bytes().all(|b| b.is_ascii_digit())
                        {
                            format!(".{}", field)
                        } else {
                            field.clone()
                        };
                        let sig = format_user_scheme_capped(&field_scheme, hovers.max_entry_bytes);
                        hovers.push(origin, format_sig_hover(&label, &sig, None));
                    }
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

fn push_recited_multi_hovers_and_defs(
    assign_node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &DefIndex,
    hovers: &mut HoverSink<'_>,
    definitions: &mut Vec<DefinitionLink>,
) {
    let SST::Base(Base::Assign(pat, _)) = &assign_node.item else {
        return;
    };
    let assign_span = &assign_node.span;
    if !is_user_span(assign_span, user_source)
        || !is_user_span(&pat.span, user_source)
        || assign_span.end() <= pat.span.end()
    {
        return;
    }
    let Pattern::Typed(inner, ty) = &pat.item else {
        return;
    };
    if !matches!(ty.item, TypeExpr::InferIntersection) {
        return;
    }
    let Pattern::Symbol(sym) = &inner.item else {
        return;
    };
    let Some(name) = names.get(sym) else {
        return;
    };
    let Some(offsets) = index
        .recited_multi_head_offsets
        .get(&(assign_span.start(), assign_span.end()))
    else {
        return;
    };
    let target = index.sym_defs.get(sym).copied();
    for &off in offsets {
        let rec_span = Span::new(user_source, off, name.len());
        push_symbol_hover(*sym, &rec_span, user_source, names, schemes, index, hovers);
        if let Some(t) = target {
            definitions.push(DefinitionLink {
                origin: span_to_text_range(&rec_span),
                target: t,
                target_path: None,
            });
        }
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
    let mut hovers = HoverSink::new(hovers, MAX_HOVER_ENTRY_BYTES, MAX_TOTAL_HOVER_BYTES);
    let hovers = &mut hovers;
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
                        hovers.push(range, format_sig_hover(name, &snippet, doc));
                    }
                }
                Base::TypeDecl(td) => {
                    if is_user_span(&node.span, user_source) {
                        let (summary, doc) = index
                            .type_defs
                            .get(&td.name)
                            .map(|(_, _, s, d, _)| (s.as_str(), d.as_deref()))
                            .unwrap_or((td.name.as_str(), None));
                        hovers.push(
                            span_to_text_range(&node.span),
                            format_sig_hover(&td.name, summary, doc),
                        );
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
                        TypeDeclBody::Record {
                            fields,
                            defaults,
                            contract,
                        } => {
                            if let Some(c) = contract {
                                stack.push(HoverWork::Node(&c.predicate));
                            }
                            for (_, def_expr) in defaults.iter().rev() {
                                stack.push(HoverWork::Node(def_expr));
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
                        hovers.push(
                            span_to_text_range(&node.span),
                            format_sig_hover(&tr.name, summary, doc),
                        );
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
                    push_trait_ref(
                        &imp.trait_name,
                        &imp.trait_span,
                        user_source,
                        index,
                        hovers,
                        definitions,
                        occurrences,
                    );
                    for c in &imp.constraints {
                        push_trait_ref(
                            &c.trait_name,
                            &c.span,
                            user_source,
                            index,
                            hovers,
                            definitions,
                            occurrences,
                        );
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
                    if matches!(base, Base::Assign(_, _)) {
                        push_recited_multi_hovers_and_defs(
                            node, user_source, names, schemes, index, hovers, definitions,
                        );
                    }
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
                Base::NominalRecord(rec_name, fs) | Base::NominalRecordDefaults(rec_name, fs) => {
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
                        let range = span_to_text_range(&node.span);
                        if !hovers.is_exhausted() {
                            let sig = Unifier::builtin_signature(*b);
                            hovers.push(
                                range,
                                format!(
                                    "```kk\n{} :: {}\n```\n\nBuilt-in VM primitive.",
                                    b.name(),
                                    sig
                                ),
                            );
                        }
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
                            hovers.push(span_to_text_range(&node.span), doc);
                        } else if let Some((target, target_path, summary, doc)) =
                            index.ctor_defs.get(label_name)
                        {
                            let origin = span_to_text_range(&node.span);
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                            hovers.push(
                                origin,
                                format_sig_hover(label_name, summary, doc.as_deref()),
                            );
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
                            hovers.push(span_to_text_range(&node.span), doc);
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inspect::analyze_document;

    #[test]
    fn r22_hover_truncation_closes_code_fence_and_caps_bytes() {
        let huge = format!("```kk\nbig :: {}\n```\n\nDoc text", "Int, ".repeat(2000));
        let capped = truncate_hover_contents(huge, 256);
        assert!(capped.len() <= 256, "len was {}", capped.len());
        assert!(capped.contains("..."), "expected ellipsis marker: {}", capped);
        assert_eq!(
            capped.matches("```").count() % 2,
            0,
            "code fence must remain balanced: {}",
            capped
        );
    }

    #[test]
    fn r22_hover_sink_enforces_cumulative_byte_budget() {
        let mut entries = Vec::new();
        let range = TextRange {
            start_line: 0,
            start_col: 0,
            end_line: 0,
            end_col: 1,
            start_byte: 0,
            end_byte: 1,
        };
        let mut sink = HoverSink::new(&mut entries, 64, 150);
        for _ in 0..20 {
            sink.push(range, format!("```kk\nx :: {}\n```", "String, ".repeat(40)));
        }
        let total: usize = entries.iter().map(|e| e.contents.len()).sum();
        assert!(total <= 150, "cumulative bytes exceeded cap: {}", total);
        assert!(!entries.is_empty());
        assert!(entries.iter().all(|e| e.contents.len() <= 64));
    }

    #[test]
    fn r22_analyze_document_caps_huge_inferred_type_hovers() {
        // 1. Exponential tuple doubling produces a > 4 KiB inferred type while
        //    staying comfortably inside unifier step limits, proving individual
        //    hover strings are capped and gracefully truncated with `...`.
        let mut src = String::from("t0 = (1, \"a\", true, 2)\n");
        for i in 1..=7 {
            src.push_str(&format!("t{} = (t{}, t{})\n", i, i - 1, i - 1));
        }
        // 2. A documented helper referenced 300 times would exceed
        //    `MAX_TOTAL_HOVER_BYTES` (512 KiB) without cumulative hover budgeting.
        for _ in 0..40 {
            src.push_str(";;; Detailed documentation line for cumulative hover budget check.\n");
        }
        src.push_str("doc-fn = x -> x + 1\n");
        src.push_str("vals = [\n");
        for i in 0..300 {
            src.push_str(&format!("    doc-fn {},\n", i));
        }
        src.push_str("]\n(t7, vals)\n");

        let analysis = analyze_document(Source::named(&src, "huge_hover.kk"));
        assert!(
            analysis.diagnostics.is_empty(),
            "expected zero diagnostics, got {:?}",
            analysis.diagnostics
        );
        let mut total_bytes = 0usize;
        let mut saw_truncated = false;
        for h in &analysis.hovers {
            assert!(
                h.contents.len() <= MAX_HOVER_ENTRY_BYTES,
                "single hover exceeded MAX_HOVER_ENTRY_BYTES ({} > {})",
                h.contents.len(),
                MAX_HOVER_ENTRY_BYTES
            );
            assert_eq!(
                h.contents.matches("```").count() % 2,
                0,
                "hover markdown fence must stay balanced"
            );
            if h.contents.contains("...") {
                saw_truncated = true;
            }
            total_bytes += h.contents.len();
        }
        assert!(
            total_bytes <= MAX_TOTAL_HOVER_BYTES,
            "total hover bytes exceeded cap ({} > {})",
            total_bytes,
            MAX_TOTAL_HOVER_BYTES
        );
        assert!(
            saw_truncated,
            "expected huge inferred type hover to be truncated with `...`"
        );
        // Cumulative cap must have stopped pushing hovers before all 300 references.
        assert!(
            analysis.hovers.len() < 300,
            "expected cumulative hover budget to cap total hover entries, got {} entries ({} bytes)",
            analysis.hovers.len(),
            total_bytes
        );
    }
}
