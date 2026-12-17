use crate::{
    common::{Span, Scheme, Source, Spanned},
    compat::*,
    construct::{
        symbol::UniqueSymbol,
        token::TokenTree,
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, SST},
    },
    prelude::is_std_source_path,
};

use super::{
    docs::{format_sig_hover, format_user_scheme, partition_doc_comments},
    is_user_span, span_to_text_range, DefinitionLink, DocumentSymbolInfo, DocumentSymbolKind,
    HoverEntry, TextRange,
};

pub(super) type ModuleMemberEntry = (TextRange, Option<String>, Option<String>);
pub(super) type RawMacroSymbols = (
    Vec<DocumentSymbolInfo>,
    Vec<(String, TextRange, Option<String>)>,
);

#[derive(Default)]
pub(super) struct DefIndex {
    pub(super) sym_defs: HashMap<UniqueSymbol, TextRange>,
    pub(super) sym_def_paths: HashMap<UniqueSymbol, String>,
    pub(super) sym_docs: HashMap<UniqueSymbol, String>,
    pub(super) type_defs: HashMap<String, (TextRange, String, Option<String>)>,
    pub(super) trait_defs: HashMap<String, (TextRange, String, Option<String>)>,
    pub(super) module_members: HashMap<(UniqueSymbol, String), ModuleMemberEntry>,
    pub(super) module_member_paths: HashMap<(UniqueSymbol, String), String>,
    pub(super) module_aliases: HashMap<UniqueSymbol, UniqueSymbol>,
    pub(super) doc_by_target_line: HashMap<usize, String>,
    pub(super) use_import_syms: HashSet<UniqueSymbol>,
    pub(super) side_table: crate::compiler::unify::TypedSideTable,
}

fn is_sibling_module_source(src: &Arc<Source>, user_source: &Arc<Source>) -> bool {
    if Arc::ptr_eq(src, user_source) {
        return false;
    }
    let path = src.path_display();
    path != "<prelude>" && !is_std_source_path(&path)
}

/// Indexes top-level sibling module declarations (e.g. `math = mod do ... end`
/// lowered from `src/math.kk`) into `index` so `use math.{...}` and `math.fn`
/// in `user_source` resolve hover docs and cross-file go-to-definition links.
#[allow(clippy::only_used_in_recursion)]
pub(super) fn index_sibling_module_defs(
    node: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
) {
    let SST::Base(Base::Block(stmts)) = &node.item else {
        return;
    };
    for stmt in stmts {
        if let SST::Base(Base::Assign(pat, rhs)) = &stmt.item {
            if let SST::ScopedModule(sm) = &rhs.item {
                let sib_src = sm.body.span.source();
                if !is_sibling_module_source(sib_src, user_source) {
                    continue;
                }
                let sib_path = sib_src.path_display();
                let (_, sib_docs) = partition_doc_comments(&sib_src.contents);
                if let Some(mod_sym) = pattern_primary_sym(&pat.item) {
                    let mod_range = span_to_text_range(&Span::point(sib_src, 0));
                    index.sym_defs.entry(mod_sym).or_insert(mod_range);
                    index
                        .sym_def_paths
                        .entry(mod_sym)
                        .or_insert_with(|| sib_path.clone());
                    let mut member_spans: HashMap<UniqueSymbol, (TextRange, Option<String>)> =
                        HashMap::new();
                    collect_sibling_body_spans(&sm.body, sib_src, &sib_docs, &mut member_spans);
                    for (export_name, sym) in &sm.exports {
                        let (target, doc) = member_spans
                            .get(sym)
                            .cloned()
                            .unwrap_or((mod_range, None));
                        let detail = schemes.get(sym).map(format_user_scheme);
                        index.module_members.insert(
                            (mod_sym, export_name.clone()),
                            (target, detail, doc),
                        );
                        index
                            .module_member_paths
                            .insert((mod_sym, export_name.clone()), sib_path.clone());
                    }
                    // Also index nested submodules inside `sm.body`.
                    index_sibling_module_defs(&sm.body, user_source, names, schemes, index);
                }
            }
        }
    }
}

fn collect_sibling_body_spans(
    node: &Spanned<SST>,
    sib_src: &Arc<Source>,
    sib_docs: &HashMap<usize, String>,
    out: &mut HashMap<UniqueSymbol, (TextRange, Option<String>)>,
) {
    let SST::Base(Base::Block(stmts)) = &node.item else {
        return;
    };
    for stmt in stmts {
        if !Arc::ptr_eq(stmt.span.source(), sib_src) {
            continue;
        }
        let full_range = span_to_text_range(&stmt.span);
        let doc = sib_docs.get(&full_range.start_line).cloned();
        match &stmt.item {
            SST::Base(Base::Assign(pat, _) | Base::DeclareMut(pat, _)) => {
                if let Some(sym) = pattern_primary_sym(&pat.item) {
                    let sel = span_to_text_range(&pat.span);
                    out.entry(sym).or_insert((sel, doc));
                }
            }
            SST::Base(Base::Effect(sym, name)) => {
                let sel = find_ident_subrange(&stmt.span, name);
                out.entry(*sym).or_insert((sel, doc));
            }
            _ => {}
        }
    }
}

pub(super) fn find_ident_subrange(span: &Span, ident: &str) -> TextRange {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        if let Some(off) = slice.find(ident) {
            let sub = Span::new(span.source(), start + off, ident.len());
            return span_to_text_range(&sub);
        }
    }
    span_to_text_range(span)
}

pub(super) fn compact_source_snippet(span: &Span, max_chars: usize) -> String {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    let raw = contents.get(start..end).unwrap_or("").trim();
    let mut collapsed = String::new();
    let mut prev_ws = false;
    for ch in raw.chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                collapsed.push(' ');
                prev_ws = true;
            }
        } else {
            collapsed.push(ch);
            prev_ws = false;
        }
    }
    if collapsed.chars().count() > max_chars {
        let mut out: String = collapsed.chars().take(max_chars.saturating_sub(3)).collect();
        out.push_str("...");
        out
    } else {
        collapsed
    }
}

fn pattern_primary_sym(pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    match pat {
        Pattern::Symbol(sym) => Some(*sym),
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => pattern_primary_sym(&inner.item),
        Pattern::As(alias, _) => Some(alias.item),
        _ => None,
    }
}

pub(super) fn resolve_module_sym(expr: &Spanned<SST>, index: &DefIndex) -> Option<UniqueSymbol> {
    match &expr.item {
        SST::Base(Base::Symbol(sym)) => {
            let canonical = index.module_aliases.get(sym).copied().unwrap_or(*sym);
            let has_members = index
                .module_members
                .keys()
                .any(|(m, _)| *m == canonical);
            if has_members {
                Some(canonical)
            } else {
                None
            }
        }
        _ => None,
    }
}


/// Returns `true` if `pat` binds at least one symbol present in `sym_set`.
pub(super) fn pattern_intersects_sym_set(
    pat: &Pattern<UniqueSymbol>,
    sym_set: &HashSet<UniqueSymbol>,
) -> bool {
    match pat {
        Pattern::Symbol(s) => sym_set.contains(s),
        Pattern::Typed(inner, _) => pattern_intersects_sym_set(&inner.item, sym_set),
        Pattern::As(alias, inner) => {
            sym_set.contains(&alias.item) || pattern_intersects_sym_set(&inner.item, sym_set)
        }
        Pattern::Tuple(ps) => ps
            .iter()
            .any(|p| pattern_intersects_sym_set(&p.item, sym_set)),
        Pattern::List { head, rest } => {
            head.iter()
                .any(|p| pattern_intersects_sym_set(&p.item, sym_set))
                || rest
                    .as_ref()
                    .is_some_and(|r| pattern_intersects_sym_set(&r.item, sym_set))
        }
        Pattern::Label(_, inner) => pattern_intersects_sym_set(&inner.item, sym_set),
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|(_, p)| pattern_intersects_sym_set(&p.item, sym_set)),
        Pattern::Wildcard | Pattern::Lit(_) => false,
    }
}

pub(super) fn extract_raw_macro_symbols(
    tree: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    doc_by_target_line: &HashMap<usize, String>,
) -> RawMacroSymbols {
    let mut symbols = Vec::new();
    let mut defs = Vec::new();
    if let TokenTree::Block(lines) = &tree.item {
        for line in lines {
            if line.item.len() >= 3
                && matches!(&line.item[0].item, TokenTree::Iden(kw) if kw == "macro")
                && matches!(&line.item[2].item, TokenTree::Op(op, _) if op == "=")
            {
                if let TokenTree::Iden(name) = &line.item[1].item {
                    if Arc::ptr_eq(line.item[1].span.source(), user_source) {
                        let sel = span_to_text_range(&line.item[1].span);
                        let full = span_to_text_range(&line.span);
                        let doc = doc_by_target_line.get(&full.start_line).cloned();
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Macro,
                            detail: Some("macro".to_string()),
                            doc: doc.clone(),
                            range: full,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                        defs.push((name.clone(), sel, doc));
                    }
                }
            }
        }
    }
    (symbols, defs)
}

pub(super) fn collect_raw_macro_refs(
    tree: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    macro_defs: &HashMap<String, (TextRange, Option<String>)>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &tree.item {
        TokenTree::Block(lines) => {
            for line in lines {
                let skip_decl_idx = if line.item.len() >= 3
                    && matches!(&line.item[0].item, TokenTree::Iden(kw) if kw == "macro")
                    && matches!(&line.item[2].item, TokenTree::Op(op, _) if op == "=")
                {
                    Some(1usize)
                } else {
                    None
                };
                for (i, item) in line.item.iter().enumerate() {
                    if skip_decl_idx == Some(i) {
                        continue;
                    }
                    collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
                }
            }
        }
        TokenTree::Brace(lines) | TokenTree::NsBrace(_, lines) => {
            for line in lines {
                for item in &line.item {
                    collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
                }
            }
        }
        TokenTree::Set(items) | TokenTree::List(items) | TokenTree::Form(items) => {
            for item in items {
                collect_raw_macro_refs(item, user_source, macro_defs, hovers, definitions);
            }
        }
        TokenTree::Iden(name) => {
            if is_user_span(&tree.span, user_source) {
                if let Some((target, doc)) = macro_defs.get(name) {
                    let origin = span_to_text_range(&tree.span);
                    if origin != *target {
                        definitions.push(DefinitionLink {
                            origin,
                            target: *target,
                            target_path: None,
                        });
                        hovers.push(HoverEntry {
                            range: origin,
                            contents: format_sig_hover(name, "macro", doc.as_deref()),
                        });
                    }
                }
            }
        }
        TokenTree::Label(_) | TokenTree::Op(_, _) | TokenTree::Lit(_) => {}
    }
}

struct SymbolSink<'a> {
    names: &'a HashMap<UniqueSymbol, String>,
    schemes: &'a HashMap<UniqueSymbol, Scheme>,
    kind: DocumentSymbolKind,
    full_range: TextRange,
    doc: Option<String>,
    owner_mod: Option<UniqueSymbol>,
    children: Vec<DocumentSymbolInfo>,
    out: &'a mut Vec<DocumentSymbolInfo>,
}

fn collect_pattern_defs(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    user_source: &Arc<Source>,
    index: &mut DefIndex,
    mut sink: Option<&mut SymbolSink<'_>>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if is_user_span(&pat.span, user_source) {
                let sel = span_to_text_range(&pat.span);
                let is_reassignment = index
                    .sym_defs
                    .get(sym)
                    .is_some_and(|&existing| existing != sel);
                index.sym_defs.entry(*sym).or_insert(sel);
                if !is_reassignment {
                    if let Some(ref mut s) = sink {
                        if let Some(ref doc) = s.doc {
                            index.sym_docs.entry(*sym).or_insert_with(|| doc.clone());
                        }
                        if let Some(name) = s.names.get(sym) {
                            let detail = s.schemes.get(sym).map(format_user_scheme);
                            if let Some(mod_sym) = s.owner_mod {
                                index.module_members.insert(
                                    (mod_sym, name.clone()),
                                    (sel, detail.clone(), s.doc.clone()),
                                );
                            }
                            s.out.push(DocumentSymbolInfo {
                                name: name.clone(),
                                kind: s.kind,
                                detail,
                                doc: s.doc.clone(),
                                range: s.full_range,
                                selection_range: sel,
                                children: core::mem::take(&mut s.children),
                                is_public: true,
                            });
                        }
                    }
                }
            }
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            collect_pattern_defs(inner, user_source, index, sink);
        }
        Pattern::As(alias, inner) => {
            if is_user_span(&alias.span, user_source) {
                let sel = span_to_text_range(&alias.span);
                let is_reassignment = index
                    .sym_defs
                    .get(&alias.item)
                    .is_some_and(|&existing| existing != sel);
                index.sym_defs.entry(alias.item).or_insert(sel);
                if !is_reassignment {
                    if let Some(ref mut s) = sink {
                        if let Some(ref doc) = s.doc {
                            index
                                .sym_docs
                                .entry(alias.item)
                                .or_insert_with(|| doc.clone());
                        }
                        if let Some(name) = s.names.get(&alias.item) {
                            let detail = s.schemes.get(&alias.item).map(format_user_scheme);
                            if let Some(mod_sym) = s.owner_mod {
                                index.module_members.insert(
                                    (mod_sym, name.clone()),
                                    (sel, detail.clone(), s.doc.clone()),
                                );
                            }
                            s.out.push(DocumentSymbolInfo {
                                name: name.clone(),
                                kind: s.kind,
                                detail,
                                doc: s.doc.clone(),
                                range: s.full_range,
                                selection_range: sel,
                                children: core::mem::take(&mut s.children),
                                is_public: true,
                            });
                        }
                    }
                }
            }
            collect_pattern_defs(inner, user_source, index, sink);
        }
        Pattern::Tuple(items) => {
            for item in items {
                collect_pattern_defs(item, user_source, index, sink.as_deref_mut());
            }
        }
        Pattern::List { head, rest } => {
            for item in head {
                collect_pattern_defs(item, user_source, index, sink.as_deref_mut());
            }
            if let Some(r) = rest {
                collect_pattern_defs(r, user_source, index, sink);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_defs(p, user_source, index, sink.as_deref_mut());
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_defs_and_symbols(
    node: &Spanned<SST>,
    is_top_level: bool,
    owner_mod: Option<UniqueSymbol>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
    symbols: &mut Vec<DocumentSymbolInfo>,
    definitions: &mut Vec<DefinitionLink>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                for stmt in stmts {
                    collect_defs_and_symbols(
                        stmt,
                        is_top_level,
                        owner_mod,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                // `use mod.{ a, b }` lowers to `Assign(Record { ... }, Symbol(mod_sym))`.
                // Link imported names directly to their definitions inside the module
                // without creating duplicate outline entries.
                if is_user_span(&node.span, user_source) && pattern_intersects_sym_set(&pat.item, &index.use_import_syms) {
                    if let Some(mod_sym) = resolve_module_sym(rhs, index) {
                        if let Pattern::Record { fields, .. } = &pat.item {
                            for (field_name, fpat) in fields {
                                if let Some((target, _, member_doc)) =
                                    index.module_members.get(&(mod_sym, field_name.clone())).cloned()
                                {
                                    let target_path = index
                                        .module_member_paths
                                        .get(&(mod_sym, field_name.clone()))
                                        .cloned();
                                    if is_user_span(&fpat.span, user_source) {
                                        definitions.push(DefinitionLink {
                                            origin: span_to_text_range(&fpat.span),
                                            target,
                                            target_path: target_path.clone(),
                                        });
                                    }
                                    if let Some(local_sym) = pattern_primary_sym(&fpat.item) {
                                        index.sym_defs.insert(local_sym, target);
                                        if let Some(p) = target_path {
                                            index.sym_def_paths.insert(local_sym, p);
                                        }
                                        if let Some(d) = member_doc {
                                            index.sym_docs.insert(local_sym, d);
                                        }
                                    }
                                } else {
                                    collect_pattern_defs(fpat, user_source, index, None);
                                }
                            }
                            return;
                        }
                    }
                    collect_pattern_defs(pat, user_source, index, None);
                    return;
                }

                // Track module aliasing (`m2 = m1`) so `m2.member` also jumps to `m1`.
                if let (Some(lhs_sym), Some(rhs_mod)) = (
                    pattern_primary_sym(&pat.item),
                    resolve_module_sym(rhs, index),
                ) {
                    index.module_aliases.insert(lhs_sym, rhs_mod);
                }

                let kind = match &rhs.item {
                    SST::ScopedLambda(_) => DocumentSymbolKind::Function,
                    SST::ScopedModule(_) => DocumentSymbolKind::Module,
                    _ => DocumentSymbolKind::Variable,
                };

                // Collect nested `mod { ... }` member symbols before emitting the parent.
                let mut mod_children = Vec::new();
                if let SST::ScopedModule(sm) = &rhs.item {
                    let mod_sym = pattern_primary_sym(&pat.item);
                    collect_defs_and_symbols(
                        &sm.body,
                        true,
                        mod_sym,
                        user_source,
                        names,
                        schemes,
                        index,
                        &mut mod_children,
                        definitions,
                    );
                    if let Some(ref type_exports) = sm.type_exports {
                        let mut pub_locals: HashSet<&str> = HashSet::new();
                        for (_, sym) in &sm.exports {
                            if let Some(local_name) = names.get(sym) {
                                pub_locals.insert(local_name.as_str());
                            }
                        }
                        for (_, local_type) in type_exports.iter() {
                            pub_locals.insert(local_type.as_str());
                        }
                        for child in &mut mod_children {
                            child.is_public = pub_locals.contains(child.name.as_str());
                        }
                    }
                }

                if is_top_level && is_user_span(&node.span, user_source) {
                    let full_range = span_to_text_range(&node.span);
                    let doc = index.doc_by_target_line.get(&full_range.start_line).cloned();
                    let mut sink = SymbolSink {
                        names,
                        schemes,
                        kind,
                        full_range,
                        doc,
                        owner_mod,
                        children: mod_children,
                        out: symbols,
                    };
                    collect_pattern_defs(pat, user_source, index, Some(&mut sink));
                } else {
                    collect_pattern_defs(pat, user_source, index, None);
                }

                if !matches!(&rhs.item, SST::ScopedModule(_)) {
                    collect_defs_and_symbols(
                        rhs,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::MutAssign(_, rhs) => {
                collect_defs_and_symbols(
                    rhs,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::Effect(sym, name) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    index.sym_defs.entry(*sym).or_insert(sel);
                    if let Some(ref d) = doc {
                        index.sym_docs.entry(*sym).or_insert_with(|| d.clone());
                    }
                    let detail = schemes.get(sym).map(format_user_scheme);
                    if let Some(mod_sym) = owner_mod {
                        index
                            .module_members
                            .insert((mod_sym, name.clone()), (sel, detail.clone(), doc.clone()));
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Effect,
                            detail,
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
            }
            Base::EffectAlias(name, _) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let detail = Some(compact_source_snippet(&node.span, 140));
                    if let Some(mod_sym) = owner_mod {
                        index
                            .module_members
                            .insert((mod_sym, name.clone()), (sel, detail.clone(), doc.clone()));
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: name.clone(),
                            kind: DocumentSymbolKind::Effect,
                            detail,
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
            }
            Base::TypeDecl(td) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, &td.name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let snippet = compact_source_snippet(&node.span, 140);
                    let detail = if snippet.is_empty() {
                        if td.is_opaque {
                            format!("opaque type {}", td.name)
                        } else {
                            format!("type {}", td.name)
                        }
                    } else {
                        snippet
                    };
                    index
                        .type_defs
                        .entry(td.name.clone())
                        .or_insert((sel, detail.clone(), doc.clone()));
                    if let Some(mod_sym) = owner_mod {
                        index.module_members.insert(
                            (mod_sym, td.name.clone()),
                            (sel, Some(detail.clone()), doc.clone()),
                        );
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: td.name.clone(),
                            kind: DocumentSymbolKind::Type,
                            detail: Some(detail),
                            doc,
                            range,
                            selection_range: sel,
                            children: Vec::new(),
                            is_public: true,
                        });
                    }
                }
                match &td.body {
                    TypeDeclBody::Contract { predicate, .. } => {
                        collect_defs_and_symbols(
                            predicate,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    TypeDeclBody::Record {
                        contract: Some(c), ..
                    } => {
                        collect_defs_and_symbols(
                            &c.predicate,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    _ => {}
                }
            }
            Base::Trait(tr) => {
                if is_user_span(&node.span, user_source) {
                    let range = span_to_text_range(&node.span);
                    let sel = find_ident_subrange(&node.span, &tr.name);
                    let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                    let snippet = compact_source_snippet(&node.span, 140);
                    let detail = if snippet.is_empty() {
                        let params_str = tr
                            .params
                            .iter()
                            .map(|(_, n)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(" ");
                        if let Some((_, eff_name)) = &tr.effect_param {
                            format!("trait {} {} can {}", tr.name, params_str, eff_name)
                        } else {
                            format!("trait {} {}", tr.name, params_str)
                        }
                    } else {
                        snippet
                    };
                    let mut method_children = Vec::new();
                    for m in &tr.methods {
                        if is_user_span(&m.sym.span, user_source) {
                            let mrange = span_to_text_range(&m.sym.span);
                            let mdoc = index.doc_by_target_line.get(&mrange.start_line).cloned();
                            index.sym_defs.entry(m.sym.item).or_insert(mrange);
                            if let Some(ref d) = mdoc {
                                index.sym_docs.entry(m.sym.item).or_insert_with(|| d.clone());
                            }
                            let mdetail = schemes
                                .get(&m.sym.item)
                                .map(|s| s.to_string())
                                .or_else(|| Some(compact_source_snippet(&m.ty.span, 100)));
                            if let Some(mod_sym) = owner_mod {
                                index.module_members.insert(
                                    (mod_sym, m.name.clone()),
                                    (mrange, mdetail.clone(), mdoc.clone()),
                                );
                            }
                            method_children.push(DocumentSymbolInfo {
                                name: m.name.clone(),
                                kind: DocumentSymbolKind::Function,
                                detail: mdetail,
                                doc: mdoc,
                                range: mrange,
                                selection_range: mrange,
                                children: Vec::new(),
                                is_public: true,
                            });
                        }
                    }
                    index
                        .trait_defs
                        .entry(tr.name.clone())
                        .or_insert((sel, detail.clone(), doc.clone()));
                    if let Some(mod_sym) = owner_mod {
                        index.module_members.insert(
                            (mod_sym, tr.name.clone()),
                            (sel, Some(detail.clone()), doc.clone()),
                        );
                    }
                    if is_top_level {
                        symbols.push(DocumentSymbolInfo {
                            name: tr.name.clone(),
                            kind: DocumentSymbolKind::Trait,
                            detail: Some(detail),
                            doc,
                            range,
                            selection_range: sel,
                            children: method_children,
                            is_public: true,
                        });
                    }
                }
            }
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_defs_and_symbols(
                        body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_defs_and_symbols(
                        x,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_defs_and_symbols(
                        v,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_defs_and_symbols(
                    b,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for (_, v) in fs {
                    collect_defs_and_symbols(
                        v,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Field(r, _)
            | Base::UnaryOp(_, r)
            | Base::Module(r, _)
            | Base::Raise(r)
            | Base::Warn(r)
            | Base::Defer(r)
            | Base::TypeAscribe(r, _) => {
                collect_defs_and_symbols(
                    r,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_defs_and_symbols(
                    l,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    r,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::If(c, t, e) => {
                collect_defs_and_symbols(
                    c,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    t,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                collect_defs_and_symbols(
                    e,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
            Base::Match(s, arms) => {
                collect_defs_and_symbols(
                    s,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    collect_pattern_defs(&arm.pattern, user_source, index, None);
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_defs_and_symbols(
                    body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_defs_and_symbols(
                            g,
                            false,
                            None,
                            user_source,
                            names,
                            schemes,
                            index,
                            symbols,
                            definitions,
                        );
                    }
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_defs_and_symbols(
                    body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
                for arm in arms {
                    collect_defs_and_symbols(
                        &arm.body,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
            }
            Base::Lit(_)
            | Base::Wildcard
            | Base::Symbol(_)
            | Base::Builtin(_)
            | Base::Label(_, _)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_pattern_defs(&sl.arg, user_source, index, None);
            collect_defs_and_symbols(
                &sl.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
        SST::ScopedModule(sm) => {
            collect_defs_and_symbols(
                &sm.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
        SST::ScopedHandle(sh) => {
            if let Some(cap_sym) = sh.cap_sym {
                if is_user_span(&node.span, user_source) {
                    let cap_name = names.get(&cap_sym).map(String::as_str).unwrap_or("");
                    if !cap_name.is_empty() {
                        let range = find_ident_subrange(&node.span, cap_name);
                        index.sym_defs.entry(cap_sym).or_insert(range);
                    }
                }
            }
            collect_defs_and_symbols(
                &sh.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                    collect_defs_and_symbols(
                        eff_expr,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
                collect_pattern_defs(&arm.pattern, user_source, index, None);
                if let Some(g) = &arm.guard {
                    collect_defs_and_symbols(
                        g,
                        false,
                        None,
                        user_source,
                        names,
                        schemes,
                        index,
                        symbols,
                        definitions,
                    );
                }
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_defs_and_symbols(
                &sr.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
            for arm in &sr.arms {
                collect_pattern_defs(&arm.pattern, user_source, index, None);
                collect_defs_and_symbols(
                    &arm.body,
                    false,
                    None,
                    user_source,
                    names,
                    schemes,
                    index,
                    symbols,
                    definitions,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_defs_and_symbols(
                &sd.body,
                false,
                None,
                user_source,
                names,
                schemes,
                index,
                symbols,
                definitions,
            );
        }
    }
}
