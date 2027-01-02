use crate::{
    common::{Span, Scheme, Source, Spanned},
    compat::*,
    compiler::lex::Lexer,
    construct::{
        symbol::UniqueSymbol,
        token::{
            skip_discard_in_tokens_cached, Delim, DoEndElseTracker, Token, TokenLookaheadCache,
            TokenTree,
        },
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, TypeExpr, SST},
    },
    prelude::is_std_source_path,
};

use super::{
    docs::{format_sig_hover, format_user_scheme, partition_doc_comments},
    is_user_span, span_to_text_range, DefinitionLink, DocumentSymbolInfo, DocumentSymbolKind,
    HoverEntry, OccurrenceRole, SymbolKindTag, SymbolOccurrence, SymbolTargetKey, TextRange,
};

pub(super) type ModuleMemberEntry = (TextRange, Option<String>, Option<String>);
pub(super) type TypeDefEntry = (TextRange, Option<String>, String, Option<String>, bool);
pub(super) type TraitDefEntry = (TextRange, Option<String>, String, Option<String>);
pub(super) type ModuleTypeMemberEntry = (TextRange, Option<String>, String, Option<String>, bool, bool);
pub(super) type CtorDefEntry = (TextRange, Option<String>, String, Option<String>);
pub(super) type TraitMethodSpan = (String, TextRange, Option<String>);
pub(super) type PubDeclGroup = (Option<UniqueSymbol>, Vec<(Spanned<String>, Spanned<String>)>);
type SiblingCtorSpan = (String, TextRange, String, Option<String>);
type SiblingTraitMethodSpan = (String, UniqueSymbol, TextRange, Option<String>);
pub(super) type RawMacroSymbols = (
    Vec<DocumentSymbolInfo>,
    Vec<(String, TextRange, Option<String>)>,
);

/// Maximum number of explicit `@pub` export aliases recorded per symbol.
pub(super) const MAX_EXPORT_ALIASES_PER_SYMBOL: usize = 64;
/// Maximum cumulative bytes allocated across all `exported_names` in a single document.
pub(super) const MAX_TOTAL_EXPORT_ALIAS_BYTES: usize = 64 * 1024;

#[derive(Default)]
pub(super) struct DefIndex {
    pub(super) self_path: String,
    pub(super) root_has_pub: bool,
    pub(super) root_pub_locals: HashSet<String>,
    /// Top-level local names that appear in `@pub` ONLY under an explicit alias
    /// (`@pub { local as exported }` with `local != exported`), so renaming the
    /// local stays file-private while renaming `exported` anchors on the alias.
    pub(super) root_pub_aliased_only_locals: HashSet<String>,
    pub(super) sym_defs: HashMap<UniqueSymbol, TextRange>,
    pub(super) sym_def_paths: HashMap<UniqueSymbol, String>,
    /// Module symbols belonging to sibling `.kk` files and their nested
    /// submodules (indexed for cross-file resolution, never exposed directly
    /// as top-level consumer completions or signatures).
    pub(super) sibling_mod_syms: HashSet<UniqueSymbol>,
    /// Top-level `std.*` symbols (such as algebraic effects `Write`, `Exit`,
    /// `Read-File`, `Par-Map`, `Term-Enter-Raw`) injected into root scope from
    /// `<std>` / `<std.*>` sources.
    pub(super) std_top_level_syms: HashSet<UniqueSymbol>,
    pub(super) sym_rename_anchors: HashMap<UniqueSymbol, TextRange>,
    pub(super) sym_docs: HashMap<UniqueSymbol, String>,
    pub(super) sym_kinds: HashMap<UniqueSymbol, SymbolKindTag>,
    pub(super) sym_is_exported: HashSet<UniqueSymbol>,
    pub(super) mut_syms: HashSet<UniqueSymbol>,
    pub(super) type_defs: HashMap<String, TypeDefEntry>,
    pub(super) type_rename_anchors: HashMap<String, (Option<String>, TextRange, bool)>,
    pub(super) trait_defs: HashMap<String, TraitDefEntry>,
    pub(super) trait_rename_anchors: HashMap<String, (Option<String>, TextRange, bool)>,
    pub(super) trait_method_defs: HashMap<(String, String), (TextRange, Option<String>)>,
    pub(super) ctor_defs: HashMap<String, CtorDefEntry>,
    pub(super) module_members: HashMap<(UniqueSymbol, String), ModuleMemberEntry>,
    pub(super) module_member_paths: HashMap<(UniqueSymbol, String), String>,
    pub(super) module_member_rename_anchors: HashMap<(UniqueSymbol, String), TextRange>,
    pub(super) module_member_kinds: HashMap<(UniqueSymbol, String), SymbolKindTag>,
    pub(super) module_submodules: HashMap<(UniqueSymbol, String), UniqueSymbol>,
    pub(super) module_type_members: HashMap<(UniqueSymbol, String), ModuleTypeMemberEntry>,
    pub(super) module_type_rename_anchors: HashMap<(UniqueSymbol, String), TextRange>,
    pub(super) module_ctors: HashMap<(UniqueSymbol, String), Vec<(String, CtorDefEntry)>>,
    pub(super) module_trait_methods: HashMap<(UniqueSymbol, String), Vec<TraitMethodSpan>>,
    pub(super) module_aliases: HashMap<UniqueSymbol, UniqueSymbol>,
    pub(super) doc_by_target_line: HashMap<usize, String>,
    pub(super) use_import_syms: HashSet<UniqueSymbol>,
    pub(super) pub_use_import_syms: HashSet<UniqueSymbol>,
    pub(super) pub_decls: Vec<PubDeclGroup>,
    pub(super) top_level_syms: HashMap<String, UniqueSymbol>,
    pub(super) side_table: crate::compiler::unify::TypedSideTable,
    /// Cumulative bytes charged to [`DocumentSymbolInfo::exported_names`]
    /// across the document so adversarial `@pub` alias lists stay strictly bounded.
    pub(super) used_export_alias_bytes: usize,
    /// Cached byte start offsets of recited `name | ...` clause heads per
    /// `name :: multi` assignment, keyed by `(assign_start_byte, assign_end_byte)`
    /// so `inspect/hover.rs` reuses them without re-lexing or rescanning.
    pub(super) recited_multi_head_offsets: HashMap<(usize, usize), Vec<usize>>,
}

impl DefIndex {
    /// Computes the canonical [`SymbolTargetKey`] for a hoisted value/function/
    /// module/effect symbol so single-file and cross-file workspace rename
    /// identify the exact same target cleanly.
    pub(super) fn key_for_sym(&self, sym: UniqueSymbol, _kind: SymbolKindTag) -> SymbolTargetKey {
        if let Some(path) = self.sym_def_paths.get(&sym) {
            if let Some(&target) = self
                .sym_rename_anchors
                .get(&sym)
                .or_else(|| self.sym_defs.get(&sym))
            {
                return SymbolTargetKey::Anchored {
                    path: path.clone(),
                    start_byte: target.start_byte,
                    end_byte: target.end_byte,
                };
            }
        }
        if self.sym_is_exported.contains(&sym) {
            if let Some(&target) = self
                .sym_rename_anchors
                .get(&sym)
                .or_else(|| self.sym_defs.get(&sym))
            {
                return SymbolTargetKey::Anchored {
                    path: self.self_path.clone(),
                    start_byte: target.start_byte,
                    end_byte: target.end_byte,
                };
            }
        }
        SymbolTargetKey::Local(sym.0)
    }

    pub(super) fn anchored_key(
        &self,
        target_path: Option<&str>,
        target: TextRange,
        _kind: SymbolKindTag,
    ) -> SymbolTargetKey {
        SymbolTargetKey::Anchored {
            path: target_path
                .map(str::to_string)
                .unwrap_or_else(|| self.self_path.clone()),
            start_byte: target.start_byte,
            end_byte: target.end_byte,
        }
    }

    pub(super) fn type_rename_key(
        &self,
        name: &str,
        fallback_path: Option<&str>,
        fallback_target: TextRange,
        kind: SymbolKindTag,
    ) -> (SymbolTargetKey, bool) {
        if let Some((apath, arange, is_exp)) = self.type_rename_anchors.get(name) {
            return (self.anchored_key(apath.as_deref(), *arange, kind), *is_exp);
        }
        let is_exp = fallback_path.is_some()
            || !self.root_has_pub
            || (self.root_pub_locals.contains(name)
                && !self.root_pub_aliased_only_locals.contains(name));
        (
            self.anchored_key(fallback_path, fallback_target, kind),
            is_exp,
        )
    }

    pub(super) fn trait_rename_key(
        &self,
        name: &str,
        fallback_path: Option<&str>,
        fallback_target: TextRange,
    ) -> (SymbolTargetKey, bool) {
        if let Some((apath, arange, is_exp)) = self.trait_rename_anchors.get(name) {
            return (
                self.anchored_key(apath.as_deref(), *arange, SymbolKindTag::Trait),
                *is_exp,
            );
        }
        let is_exp = fallback_path.is_some()
            || !self.root_has_pub
            || (self.root_pub_locals.contains(name)
                && !self.root_pub_aliased_only_locals.contains(name));
        (
            self.anchored_key(fallback_path, fallback_target, SymbolKindTag::Trait),
            is_exp,
        )
    }
}

fn is_sibling_module_source(src: &Arc<Source>, user_source: &Arc<Source>) -> bool {
    if Arc::ptr_eq(src, user_source) {
        return false;
    }
    let path = src.path_display();
    path != "<prelude>" && !is_std_source_path(&path)
}

#[derive(Default)]
struct SiblingBodyIndex {
    value_spans: HashMap<UniqueSymbol, (TextRange, Option<String>, SymbolKindTag)>,
    type_defs: HashMap<String, (TextRange, String, Option<String>, bool, bool)>,
    ctors_by_type: HashMap<String, Vec<SiblingCtorSpan>>,
    trait_defs: HashMap<String, (TextRange, String, Option<String>)>,
    trait_methods: HashMap<String, Vec<SiblingTraitMethodSpan>>,
    submodules: HashMap<String, UniqueSymbol>,
}

/// Indexes top-level sibling module declarations (e.g. `math = module do ... end`
/// lowered from `src/math.kk`) into `index` so `use math.{...}` and `math.fn`
/// in `user_source` resolve hover docs, cross-file go-to-definition links
/// (values, functions, types, records, opaque types, traits, methods, effects,
/// and nested submodules), and workspace rename targets.
pub(super) fn index_sibling_module_defs(
    root: &Spanned<SST>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
) {
    let mut work: Vec<&Spanned<SST>> = vec![root];
    while let Some(node) = work.pop() {
        let SST::Base(Base::Block(stmts)) = &node.item else {
            continue;
        };
        let mut nested_bodies: Vec<&Spanned<SST>> = Vec::new();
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
                        index.sibling_mod_syms.insert(mod_sym);
                        index
                            .sym_def_paths
                            .entry(mod_sym)
                            .or_insert_with(|| sib_path.clone());
                        index.sym_kinds.entry(mod_sym).or_insert(SymbolKindTag::Module);

                        let mut body_idx = SiblingBodyIndex::default();
                        collect_sibling_body_spans(&sm.body, sib_src, &sib_docs, &mut body_idx);

                        for (sub_name, sub_sym) in &body_idx.submodules {
                            index
                                .module_submodules
                                .insert((mod_sym, sub_name.clone()), *sub_sym);
                        }

                        for (export_name, sym) in &sm.exports {
                            if export_name.ends_with("#mh") || export_name.starts_with("__") {
                                continue;
                            }
                            let (target, doc, kind) = body_idx
                                .value_spans
                                .get(sym)
                                .cloned()
                                .unwrap_or((mod_range, None, SymbolKindTag::Value));
                            let detail = schemes.get(sym).map(format_user_scheme);
                            let refined_kind = if kind == SymbolKindTag::Value
                                && detail.as_deref().is_some_and(|d| d.contains("->"))
                            {
                                SymbolKindTag::Function
                            } else {
                                kind
                            };
                            index.module_members.insert(
                                (mod_sym, export_name.clone()),
                                (target, detail, doc),
                            );
                            index
                                .module_member_paths
                                .insert((mod_sym, export_name.clone()), sib_path.clone());
                            index
                                .module_member_kinds
                                .insert((mod_sym, export_name.clone()), refined_kind);
                            if let Some(local_name) = names.get(sym) {
                                if local_name != export_name {
                                    if let Some(alias_range) =
                                        find_pub_alias_export_range(sib_src, local_name, export_name)
                                    {
                                        index
                                            .module_member_rename_anchors
                                            .insert((mod_sym, export_name.clone()), alias_range);
                                    }
                                }
                            }
                        }

                        // Index exported types, records, opaque types, and non-opaque ADT constructors.
                        let type_export_pairs: Vec<(String, String)> = match &sm.type_exports {
                            Some(texps) => texps
                                .iter()
                                .map(|(exp, loc)| (exp.clone(), loc.clone()))
                                .collect(),
                            None => body_idx
                                .type_defs
                                .keys()
                                .chain(body_idx.trait_defs.keys())
                                .map(|n| (n.clone(), n.clone()))
                                .collect(),
                        };

                        for (exported_name, local_name) in type_export_pairs {
                            let alias_anchor = if exported_name != local_name {
                                find_pub_alias_export_range(sib_src, &local_name, &exported_name)
                            } else {
                                None
                            };
                            if let Some((target, detail, doc, is_record, is_opaque)) =
                                body_idx.type_defs.get(&local_name).cloned()
                            {
                                let kind = if is_record {
                                    SymbolKindTag::Record
                                } else {
                                    SymbolKindTag::Type
                                };
                                index.module_type_members.insert(
                                    (mod_sym, exported_name.clone()),
                                    (target, Some(sib_path.clone()), detail.clone(), doc.clone(), false, is_record),
                                );
                                if let Some(ar) = alias_anchor {
                                    index
                                        .module_type_rename_anchors
                                        .insert((mod_sym, exported_name.clone()), ar);
                                    index
                                        .module_member_rename_anchors
                                        .insert((mod_sym, exported_name.clone()), ar);
                                }
                                index.module_members.entry((mod_sym, exported_name.clone())).or_insert((
                                    target,
                                    Some(detail),
                                    doc,
                                ));
                                index
                                    .module_member_paths
                                    .entry((mod_sym, exported_name.clone()))
                                    .or_insert_with(|| sib_path.clone());
                                index
                                    .module_member_kinds
                                    .entry((mod_sym, exported_name.clone()))
                                    .or_insert(kind);
                                if !is_opaque {
                                    if let Some(ctors) = body_idx.ctors_by_type.get(&local_name) {
                                        let entries: Vec<(String, CtorDefEntry)> = ctors
                                            .iter()
                                            .map(|(cname, crange, cdetail, cdoc)| {
                                                (
                                                    cname.clone(),
                                                    (*crange, Some(sib_path.clone()), cdetail.clone(), cdoc.clone()),
                                                )
                                            })
                                            .collect();
                                        index
                                            .module_ctors
                                            .insert((mod_sym, exported_name.clone()), entries);
                                    }
                                }
                            } else if let Some((target, detail, doc)) =
                                body_idx.trait_defs.get(&local_name).cloned()
                            {
                                index.module_type_members.insert(
                                    (mod_sym, exported_name.clone()),
                                    (target, Some(sib_path.clone()), detail.clone(), doc.clone(), true, false),
                                );
                                if let Some(ar) = alias_anchor {
                                    index
                                        .module_type_rename_anchors
                                        .insert((mod_sym, exported_name.clone()), ar);
                                    index
                                        .module_member_rename_anchors
                                        .insert((mod_sym, exported_name.clone()), ar);
                                }
                                index.module_members.insert(
                                    (mod_sym, exported_name.clone()),
                                    (target, Some(detail), doc),
                                );
                                index
                                    .module_member_paths
                                    .insert((mod_sym, exported_name.clone()), sib_path.clone());
                                index
                                    .module_member_kinds
                                    .insert((mod_sym, exported_name.clone()), SymbolKindTag::Trait);
                                if let Some(methods) = body_idx.trait_methods.get(&local_name) {
                                    let m_entries: Vec<(String, TextRange, Option<String>)> = methods
                                        .iter()
                                        .map(|(mname, _, mrange, _)| {
                                            (mname.clone(), *mrange, Some(sib_path.clone()))
                                        })
                                        .collect();
                                    index
                                        .module_trait_methods
                                        .insert((mod_sym, exported_name.clone()), m_entries);
                                }
                            }
                        }

                        // Also ensure exported traits that came through runtime `sm.exports`
                        // (since `trait Name` binds a marker symbol `Name`) register as traits,
                        // including when aliased via `@pub { Inner-Tr as Public-Tr }`.
                        for (exp_name, sym) in &sm.exports {
                            if exp_name.ends_with("#mh") || exp_name.starts_with("__") {
                                continue;
                            }
                            let local_tname = names.get(sym).map(String::as_str).unwrap_or(exp_name);
                            if let Some((target, detail, doc)) = body_idx.trait_defs.get(local_tname) {
                                index.module_type_members.entry((mod_sym, exp_name.clone())).or_insert((
                                    *target,
                                    Some(sib_path.clone()),
                                    detail.clone(),
                                    doc.clone(),
                                    true,
                                    false,
                                ));
                                if local_tname != exp_name {
                                    if let Some(ar) =
                                        find_pub_alias_export_range(sib_src, local_tname, exp_name)
                                    {
                                        index
                                            .module_type_rename_anchors
                                            .entry((mod_sym, exp_name.clone()))
                                            .or_insert(ar);
                                        index
                                            .module_member_rename_anchors
                                            .entry((mod_sym, exp_name.clone()))
                                            .or_insert(ar);
                                    }
                                }
                                index.module_members.insert(
                                    (mod_sym, exp_name.clone()),
                                    (*target, Some(detail.clone()), doc.clone()),
                                );
                                index
                                    .module_member_paths
                                    .insert((mod_sym, exp_name.clone()), sib_path.clone());
                                index
                                    .module_member_kinds
                                    .insert((mod_sym, exp_name.clone()), SymbolKindTag::Trait);
                                if let Some(methods) = body_idx.trait_methods.get(local_tname) {
                                    let m_entries: Vec<(String, TextRange, Option<String>)> = methods
                                        .iter()
                                        .map(|(mname, _, mrange, _)| {
                                            (mname.clone(), *mrange, Some(sib_path.clone()))
                                        })
                                        .collect();
                                    index
                                        .module_trait_methods
                                        .entry((mod_sym, exp_name.clone()))
                                        .or_insert(m_entries);
                                }
                            }
                        }

                        // Queue nested submodules inside `sm.body`.
                        nested_bodies.push(&sm.body);
                    }
                }
            }
        }
        for nb in nested_bodies.into_iter().rev() {
            work.push(nb);
        }
    }
}

fn collect_sibling_body_spans(
    node: &Spanned<SST>,
    sib_src: &Arc<Source>,
    sib_docs: &HashMap<usize, String>,
    out: &mut SiblingBodyIndex,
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
            SST::Base(Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs)) => {
                if let Some((sym, sym_span)) = pattern_primary_sym_and_span(pat) {
                    let sel = span_to_text_range(sym_span);
                    let kind = match &rhs.item {
                        SST::ScopedLambda(_) => SymbolKindTag::Function,
                        SST::ScopedModule(_) => {
                            let mod_name = sib_src
                                .contents
                                .get(sym_span.start()..sym_span.end())
                                .unwrap_or("")
                                .trim();
                            if !mod_name.is_empty() {
                                out.submodules.insert(mod_name.to_string(), sym);
                            }
                            SymbolKindTag::Module
                        }
                        _ => SymbolKindTag::Value,
                    };
                    out.value_spans.entry(sym).or_insert((sel, doc, kind));
                }
            }
            SST::Base(Base::Effect(sym, name)) => {
                let sel = find_ident_subrange(&stmt.span, name);
                out.value_spans
                    .entry(*sym)
                    .or_insert((sel, doc, SymbolKindTag::Effect));
            }
            SST::Base(Base::TypeDecl(td)) => {
                let sel = find_ident_subrange(&stmt.span, &td.name);
                let is_record = matches!(td.body, TypeDeclBody::Record { .. });
                let detail = if td.is_opaque {
                    format_opaque_type_header(&stmt.span, &td.name, td.params.len(), is_record)
                } else {
                    let snippet = compact_source_snippet(&stmt.span, 140);
                    if snippet.is_empty() {
                        format!("{} {}", if is_record { "record" } else { "type" }, td.name)
                    } else {
                        snippet
                    }
                };
                out.type_defs
                    .entry(td.name.clone())
                    .or_insert((sel, detail.clone(), doc.clone(), is_record, td.is_opaque));
                if let TypeDeclBody::Adt(variants) = &td.body {
                    let mut ctors = Vec::with_capacity(variants.len());
                    for v in variants {
                        let crange = find_ident_subrange(&v.span, &v.name);
                        ctors.push((v.name.clone(), crange, detail.clone(), doc.clone()));
                    }
                    out.ctors_by_type.insert(td.name.clone(), ctors);
                }
            }
            SST::Base(Base::Trait(tr)) => {
                let sel = find_ident_subrange(&stmt.span, &tr.name);
                let snippet = compact_source_snippet(&stmt.span, 140);
                let detail = if snippet.is_empty() {
                    format!("trait {}", tr.name)
                } else {
                    snippet
                };
                out.trait_defs
                    .entry(tr.name.clone())
                    .or_insert((sel, detail.clone(), doc.clone()));
                out.value_spans
                    .entry(tr.sym.item)
                    .or_insert((sel, doc, SymbolKindTag::Trait));
                let mut mlist = Vec::with_capacity(tr.methods.len());
                for m in &tr.methods {
                    let mrange = span_to_text_range(&m.sym.span);
                    let mdoc = sib_docs.get(&mrange.start_line).cloned();
                    out.value_spans
                        .entry(m.sym.item)
                        .or_insert((mrange, mdoc.clone(), SymbolKindTag::Function));
                    mlist.push((m.name.clone(), m.sym.item, mrange, mdoc));
                }
                out.trait_methods.insert(tr.name.clone(), mlist);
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

/// Formats only the public header of an `opaque type` or `opaque record`
/// declaration (e.g. `opaque type Name[a]` / `opaque record Name[a]`), never
/// exposing private constructors, fields, or `where` predicates after `=`.
fn format_opaque_type_header(
    span: &Span,
    name: &str,
    param_count: usize,
    is_record: bool,
) -> String {
    let kind = if is_record { "record" } else { "type" };
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(raw) = contents.get(start..end) {
        let mut collapsed = String::new();
        let mut in_comment = false;
        let mut prev_ws = true;
        let mut found_eq = false;
        let mut chars = raw.chars().peekable();
        while let Some(ch) = chars.next() {
            if in_comment {
                if ch == '\n' {
                    in_comment = false;
                    if !prev_ws {
                        collapsed.push(' ');
                        prev_ws = true;
                    }
                }
            } else if ch == ';' && chars.peek() == Some(&';') {
                chars.next();
                in_comment = true;
            } else if ch == '=' {
                found_eq = true;
                break;
            } else if ch.is_whitespace() {
                if !prev_ws {
                    collapsed.push(' ');
                    prev_ws = true;
                }
            } else {
                collapsed.push(ch);
                prev_ws = false;
            }
        }
        if found_eq {
            if collapsed.ends_with(' ') {
                collapsed.pop();
            }
            if collapsed.starts_with("opaque ") && collapsed.contains(name) {
                return collapsed;
            }
        }
    }
    if param_count == 0 {
        format!("opaque {} {}", kind, name)
    } else {
        let params: Vec<String> = (0..param_count)
            .map(|idx| {
                if idx < 26 {
                    String::from((b'a' + idx as u8) as char)
                } else {
                    format!("t{}", idx)
                }
            })
            .collect();
        format!("opaque {} {}[{}]", kind, name, params.join(", "))
    }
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
    let collapsed = collapsed.replace(", }", " }");
    if collapsed.chars().count() > max_chars {
        let mut out: String = collapsed.chars().take(max_chars.saturating_sub(3)).collect();
        out.push_str("...");
        out
    } else {
        collapsed
    }
}

fn pattern_primary_sym(mut pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Symbol(sym) => return Some(*sym),
            Pattern::Typed(inner, _) | Pattern::Label(_, inner) => pat = &inner.item,
            Pattern::As(alias, _) => return Some(alias.item),
            _ => return None,
        }
    }
}

fn pattern_primary_sym_and_span(
    mut pat: &Spanned<Pattern<UniqueSymbol>>,
) -> Option<(UniqueSymbol, &Span)> {
    loop {
        match &pat.item {
            Pattern::Symbol(sym) => return Some((*sym, &pat.span)),
            Pattern::Typed(inner, _) | Pattern::Label(_, inner) => pat = inner,
            Pattern::As(alias, _) => return Some((alias.item, &alias.span)),
            _ => return None,
        }
    }
}

pub(super) fn resolve_module_sym(mut expr: &Spanned<SST>, index: &DefIndex) -> Option<UniqueSymbol> {
    let mut fields: Vec<&str> = Vec::new();
    let root_sym = loop {
        match &expr.item {
            SST::Base(Base::Symbol(sym)) => break *sym,
            SST::Base(Base::Field(parent, sub_name)) => {
                fields.push(sub_name.as_str());
                expr = parent;
            }
            _ => return None,
        }
    };
    let canonical = index.module_aliases.get(&root_sym).copied().unwrap_or(root_sym);
    let has_members = index
        .module_members
        .keys()
        .any(|(m, _)| *m == canonical)
        || index
            .module_type_members
            .keys()
            .any(|(m, _)| *m == canonical)
        || index
            .module_submodules
            .keys()
            .any(|(m, _)| *m == canonical);
    if !has_members {
        return None;
    }
    let mut cur = canonical;
    for sub_name in fields.into_iter().rev() {
        let sub_sym = index
            .module_submodules
            .get(&(cur, sub_name.to_string()))
            .copied()?;
        cur = index.module_aliases.get(&sub_sym).copied().unwrap_or(sub_sym);
    }
    Some(cur)
}


/// Returns `true` if `pat` binds at least one symbol present in `sym_set`.
pub(super) fn pattern_intersects_sym_set(
    root: &Pattern<UniqueSymbol>,
    sym_set: &HashSet<UniqueSymbol>,
) -> bool {
    let mut work: Vec<&Pattern<UniqueSymbol>> = vec![root];
    while let Some(pat) = work.pop() {
        match pat {
            Pattern::Symbol(s) => {
                if sym_set.contains(s) {
                    return true;
                }
            }
            Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
                work.push(&inner.item);
            }
            Pattern::As(alias, inner) => {
                if sym_set.contains(&alias.item) {
                    return true;
                }
                work.push(&inner.item);
            }
            Pattern::Tuple(ps) => {
                for p in ps.iter().rev() {
                    work.push(&p.item);
                }
            }
            Pattern::List { head, rest } => {
                if let Some(r) = rest {
                    work.push(&r.item);
                }
                for p in head.iter().rev() {
                    work.push(&p.item);
                }
            }
            Pattern::Record { fields, .. } => {
                for (_, p) in fields.iter().rev() {
                    work.push(&p.item);
                }
            }
            Pattern::Or(alts) => {
                for alt in alts.iter().rev() {
                    work.push(&alt.item);
                }
            }
            Pattern::Wildcard | Pattern::Lit(_) => {}
        }
    }
    false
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
                    if !super::docs::is_synthetic_sym_name(name)
                        && Arc::ptr_eq(line.item[1].span.source(), user_source)
                    {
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
                            exported_names: Vec::new(),
                        });
                        defs.push((name.clone(), sel, doc));
                    }
                }
            }
        }
    }
    (symbols, defs)
}

/// Collects identifier names referenced inside `macro name = <params> -> <body>`
/// bodies in `tree` before macro expansion strips them, skipping macro parameter
/// patterns before `->` and unquoted `$param` splices so private module helpers
/// used by macros are not falsely flagged as unused bindings without suppressing
/// unrelated bindings that happen to share a macro parameter name.
pub(super) fn collect_macro_body_referenced_idents(tree: &Spanned<TokenTree>) -> HashSet<String> {
    fn collect_param_names(root: &Spanned<TokenTree>, params: &mut HashSet<String>) {
        let mut work: Vec<&Spanned<TokenTree>> = vec![root];
        while let Some(t) = work.pop() {
            match &t.item {
                TokenTree::Iden(s) => {
                    params.insert(s.clone());
                }
                TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                    for line in lines.iter().rev() {
                        for tok in line.item.iter().rev() {
                            work.push(tok);
                        }
                    }
                }
                TokenTree::Form(xs)
                | TokenTree::FnForm(xs)
                | TokenTree::List(xs)
                | TokenTree::Set(xs) => {
                    for x in xs.iter().rev() {
                        work.push(x);
                    }
                }
                TokenTree::Label(_)
                | TokenTree::Lit(_)
                | TokenTree::Op(_, _)
                | TokenTree::Placeholder(_) => {}
            }
        }
    }

    fn collect_idents_in_slice(
        root_slice: &[Spanned<TokenTree>],
        params: &HashSet<String>,
        out: &mut HashSet<String>,
    ) {
        let mut work: Vec<&[Spanned<TokenTree>]> = vec![root_slice];
        while let Some(slice) = work.pop() {
            let mut prev_is_unquote = false;
            let mut child_slices: Vec<&[Spanned<TokenTree>]> = Vec::new();
            for tok in slice {
                match &tok.item {
                    TokenTree::Op(op, _) if op == "$" || op == "$$" || op == "..$" => {
                        prev_is_unquote = true;
                    }
                    TokenTree::Iden(s) => {
                        if !prev_is_unquote && !params.contains(s) {
                            out.insert(s.clone());
                        }
                        prev_is_unquote = false;
                    }
                    TokenTree::Label(s) => {
                        if !prev_is_unquote {
                            out.insert(s.clone());
                        }
                        prev_is_unquote = false;
                    }
                    TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                        prev_is_unquote = false;
                        for line in lines {
                            child_slices.push(&line.item);
                        }
                    }
                    TokenTree::Form(xs)
                    | TokenTree::FnForm(xs)
                    | TokenTree::List(xs)
                    | TokenTree::Set(xs) => {
                        prev_is_unquote = false;
                        child_slices.push(xs);
                    }
                    TokenTree::Lit(_) | TokenTree::Op(_, _) | TokenTree::Placeholder(_) => {
                        prev_is_unquote = false;
                    }
                }
            }
            for cs in child_slices.into_iter().rev() {
                work.push(cs);
            }
        }
    }

    fn collect_macro_rhs(rhs: &[Spanned<TokenTree>], out: &mut HashSet<String>) {
        // Unwrap a parenthesized lambda form `macro m = ([x] -> body)`.
        let effective = if rhs.len() == 1 {
            if let TokenTree::Form(inner) = &rhs[0].item {
                inner.as_slice()
            } else {
                rhs
            }
        } else {
            rhs
        };
        if let Some(arrow_idx) = effective
            .iter()
            .position(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
        {
            let mut params = HashSet::new();
            for p in &effective[..arrow_idx] {
                collect_param_names(p, &mut params);
            }
            collect_idents_in_slice(&effective[arrow_idx + 1..], &params, out);
        } else {
            let empty = HashSet::new();
            collect_idents_in_slice(effective, &empty, out);
        }
    }

    let mut out = HashSet::new();
    let mut work: Vec<&Spanned<TokenTree>> = vec![tree];
    while let Some(t) = work.pop() {
        match &t.item {
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                let mut children: Vec<&Spanned<TokenTree>> = Vec::new();
                for line in lines {
                    if line.item.len() >= 4
                        && matches!(&line.item[0].item, TokenTree::Iden(kw) if kw == "macro")
                        && matches!(&line.item[2].item, TokenTree::Op(op, _) if op == "=")
                    {
                        collect_macro_rhs(&line.item[3..], &mut out);
                    } else {
                        for tok in &line.item {
                            children.push(tok);
                        }
                    }
                }
                for child in children.into_iter().rev() {
                    work.push(child);
                }
            }
            TokenTree::Form(xs)
            | TokenTree::FnForm(xs)
            | TokenTree::List(xs)
            | TokenTree::Set(xs) => {
                for x in xs.iter().rev() {
                    work.push(x);
                }
            }
            TokenTree::Iden(_)
            | TokenTree::Label(_)
            | TokenTree::Lit(_)
            | TokenTree::Op(_, _)
            | TokenTree::Placeholder(_) => {}
        }
    }
    out
}

/// Extracts `(local, exported)` pairs listed in top-level `@pub { ... }`
/// directives from the pre-expansion [`TokenTree`] so public macros (which
/// `Expander` strips from runtime `@pub` lists) preserve public visibility and
/// export aliases in `kk doc` and `inspect`.
pub(super) fn extract_raw_root_pub_entries(tree: &Spanned<TokenTree>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let TokenTree::Block(lines) = &tree.item else {
        return out;
    };
    for line in lines {
        let items = &line.item;
        let brace_idx = if items.len() >= 3
            && matches!(&items[0].item, TokenTree::Op(op, _) if op == "@")
            && matches!(&items[1].item, TokenTree::Iden(kw) if kw == "pub")
        {
            Some(2)
        } else if items.len() >= 2
            && matches!(&items[0].item, TokenTree::Op(op, _) if op == "@pub")
        {
            Some(1)
        } else {
            None
        };
        let Some(bidx) = brace_idx else {
            continue;
        };
        let TokenTree::Brace(entries) = &items[bidx].item else {
            continue;
        };
        for entry_line in entries {
            for slice in entry_line
                .item
                .split(|t| matches!(&t.item, TokenTree::Op(op, _) if op == ","))
            {
                match slice {
                    [tok] => {
                        if let TokenTree::Iden(name) | TokenTree::Label(name) = &tok.item {
                            out.push((name.clone(), name.clone()));
                        }
                    }
                    [orig, as_tok, alias]
                        if matches!(&as_tok.item, TokenTree::Iden(kw) if kw == "as") =>
                    {
                        if let (
                            TokenTree::Iden(local) | TokenTree::Label(local),
                            TokenTree::Iden(exported) | TokenTree::Label(exported),
                        ) = (&orig.item, &alias.item)
                        {
                            out.push((local.clone(), exported.clone()));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

/// Records a `(local, exported)` `@pub` export pair in O(1) expected time,
/// skipping synthetic compiler/macro names on both sides and enforcing the
/// per-symbol alias cap [`MAX_EXPORT_ALIASES_PER_SYMBOL`].
pub(super) fn record_pub_export<'a>(
    exports_by_local: &mut HashMap<&'a str, Vec<&'a str>>,
    seen: &mut HashSet<(&'a str, &'a str)>,
    local: &'a str,
    exported: &'a str,
) {
    if super::docs::is_synthetic_sym_name(local) || super::docs::is_synthetic_sym_name(exported) {
        return;
    }
    let list = exports_by_local.entry(local).or_default();
    if list.len() >= MAX_EXPORT_ALIASES_PER_SYMBOL {
        return;
    }
    if seen.insert((local, exported)) {
        list.push(exported);
    }
}

/// Annotates `is_public` and `exported_names` on a module's
/// [`DocumentSymbolInfo`] list without mutating local declaration `name`s or
/// cloning subtrees.
///
/// - Unexported declarations remain in place with `is_public = false` and
///   empty `exported_names`.
/// - Declarations exported strictly under their own local `name` receive
///   `is_public = true` and empty `exported_names` (zero allocation).
/// - Declarations exported under at least one alias receive `is_public = true`
///   and `exported_names` listing each exported name in declaration order,
///   capped per symbol and pre-charged against [`MAX_TOTAL_EXPORT_ALIAS_BYTES`].
pub(super) fn annotate_pub_exports(
    symbols: &mut [DocumentSymbolInfo],
    exports_by_local: &HashMap<&str, Vec<&str>>,
    macro_exports_by_local: Option<&HashMap<&str, Vec<&str>>>,
    used_alias_bytes: &mut usize,
) {
    for sym in symbols {
        let lookup_map = if sym.kind == DocumentSymbolKind::Macro {
            macro_exports_by_local.unwrap_or(exports_by_local)
        } else {
            exports_by_local
        };
        let Some(exp_names) = lookup_map
            .get(sym.name.as_str())
            .filter(|list| !list.is_empty())
        else {
            sym.is_public = false;
            sym.exported_names.clear();
            continue;
        };

        // Fast path: exported strictly under its own local name (zero allocation).
        if exp_names.len() == 1 && exp_names[0] == sym.name.as_str() {
            sym.is_public = true;
            sym.exported_names.clear();
            continue;
        }

        let mut collected = Vec::new();
        for &exp in exp_names.iter().take(MAX_EXPORT_ALIASES_PER_SYMBOL) {
            let cost = exp.len().saturating_add(core::mem::size_of::<String>());
            if used_alias_bytes.saturating_add(cost) > MAX_TOTAL_EXPORT_ALIAS_BYTES {
                break;
            }
            *used_alias_bytes = used_alias_bytes.saturating_add(cost);
            collected.push(exp.to_string());
        }

        if collected.is_empty() {
            // Byte budget exhausted before any alias could be recorded.
            // Preserve visibility only if the symbol is also exported under
            // its own local name so alias-only private locals never leak.
            sym.is_public = exp_names.contains(&sym.name.as_str());
            sym.exported_names.clear();
        } else if collected.len() == 1 && collected[0] == sym.name {
            let cost = sym.name.len().saturating_add(core::mem::size_of::<String>());
            *used_alias_bytes = used_alias_bytes.saturating_sub(cost);
            sym.is_public = true;
            sym.exported_names.clear();
        } else {
            sym.is_public = true;
            sym.exported_names = collected;
        }
    }
}

/// Scans `user_tree` before macro expansion for cross-module `use mod.{ mac }`,
/// `use mod.{..}`, and qualified `mod.mac` references against `sibling_macros`,
/// populating `macro_defs` (for subsequent unqualified invocations) alongside
/// cross-file `DefinitionLink`s, `HoverEntry`s, and `SymbolOccurrence`s.
#[allow(clippy::too_many_arguments)]
fn push_sibling_macro_ref(
    mod_name: &str,
    mname: &str,
    origin: TextRange,
    target: TextRange,
    path: &str,
    doc: Option<&str>,
    role: OccurrenceRole,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    definitions.push(DefinitionLink {
        origin,
        target,
        target_path: Some(path.to_string()),
    });
    hovers.push(HoverEntry {
        range: origin,
        contents: format_sig_hover(&format!("{}.{}", mod_name, mname), "macro", doc),
    });
    occurrences.push(SymbolOccurrence {
        key: SymbolTargetKey::Anchored {
            path: path.to_string(),
            start_byte: target.start_byte,
            end_byte: target.end_byte,
        },
        name: mname.to_string(),
        range: origin,
        role,
        kind: SymbolKindTag::Macro,
        is_exported: true,
        is_builtin: false,
        target_path: Some(path.to_string()),
        target_range: Some(target),
    });
}

#[allow(clippy::too_many_arguments)]
fn scan_qualified_macro_items<'a>(
    items: &'a [Spanned<TokenTree>],
    user_source: &Arc<Source>,
    sibling_macros: &HashMap<(String, String), (TextRange, String, Option<String>)>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
    children: &mut Vec<&'a Spanned<TokenTree>>,
) {
    let mut i = 0;
    while i < items.len() {
        if let (
            Some(Spanned { item: TokenTree::Iden(mod_name), .. }),
            Some(Spanned { item: TokenTree::Op(dot, _), .. }),
            Some(m_tok @ Spanned { item: TokenTree::Iden(mname), .. }),
        ) = (items.get(i), items.get(i + 1), items.get(i + 2))
        {
            if dot == "." && is_user_span(&m_tok.span, user_source) {
                if let Some((target, path, doc)) =
                    sibling_macros.get(&(mod_name.clone(), mname.clone()))
                {
                    push_sibling_macro_ref(
                        mod_name,
                        mname,
                        span_to_text_range(&m_tok.span),
                        *target,
                        path,
                        doc.as_deref(),
                        OccurrenceRole::ModuleMember,
                        hovers,
                        definitions,
                        occurrences,
                    );
                    i += 3;
                    continue;
                }
            }
        }
        children.push(&items[i]);
        i += 1;
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_cross_module_macro_refs(
    root: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    sibling_macros: &HashMap<(String, String), (TextRange, String, Option<String>)>,
    macro_defs: &mut HashMap<String, (TextRange, Option<String>, Option<String>)>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    let mut work: Vec<&Spanned<TokenTree>> = vec![root];
    while let Some(tree) = work.pop() {
        let mut children: Vec<&Spanned<TokenTree>> = Vec::new();
        match &tree.item {
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                for line in lines {
                    let items = &line.item;
                    // Handle `[@pub] use <mod>.{ ... }`
                    let use_idx = if matches!(items.first().map(|t| &t.item), Some(TokenTree::Op(op, _)) if op == "@pub")
                        && matches!(items.get(1).map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "use")
                    {
                        Some(1usize)
                    } else if matches!(items.first().map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "use")
                    {
                        Some(0usize)
                    } else {
                        None
                    };
                    if let Some(ui) = use_idx {
                        if let (
                            Some(Spanned { item: TokenTree::Iden(mod_name), .. }),
                            Some(Spanned { item: TokenTree::Op(dot, _), .. }),
                            Some(Spanned { item: TokenTree::Brace(brace_lines), .. }),
                        ) = (items.get(ui + 1), items.get(ui + 2), items.get(ui + 3))
                        {
                            if dot == "." {
                                for bline in brace_lines {
                                    let bitems = &bline.item;
                                    if bitems.len() == 1
                                        && matches!(&bitems[0].item, TokenTree::Op(op, _) if op == "..")
                                    {
                                        for ((m, mname), (target, path, doc)) in sibling_macros {
                                            if m == mod_name {
                                                macro_defs.entry(mname.clone()).or_insert((
                                                    *target,
                                                    Some(path.clone()),
                                                    doc.clone(),
                                                ));
                                            }
                                        }
                                        continue;
                                    }
                                    let mut j = 0;
                                    while j < bitems.len() {
                                        if let TokenTree::Iden(mname) = &bitems[j].item {
                                            if let Some((target, path, doc)) =
                                                sibling_macros.get(&(mod_name.clone(), mname.clone()))
                                            {
                                                let origin = span_to_text_range(&bitems[j].span);
                                                let has_alias = matches!(
                                                    bitems.get(j + 1).map(|t| &t.item),
                                                    Some(TokenTree::Iden(kw)) if kw == "as"
                                                );
                                                let alias_name = if has_alias {
                                                    if let Some(Spanned { item: TokenTree::Iden(al), .. }) =
                                                        bitems.get(j + 2)
                                                    {
                                                        Some(al.clone())
                                                    } else {
                                                        None
                                                    }
                                                } else {
                                                    None
                                                };
                                                if is_user_span(&bitems[j].span, user_source) {
                                                    push_sibling_macro_ref(
                                                        mod_name,
                                                        mname,
                                                        origin,
                                                        *target,
                                                        path,
                                                        doc.as_deref(),
                                                        if alias_name.is_some() {
                                                            OccurrenceRole::UseImportSource
                                                        } else {
                                                            OccurrenceRole::UseImport
                                                        },
                                                        hovers,
                                                        definitions,
                                                        occurrences,
                                                    );
                                                }
                                                let local_name =
                                                    alias_name.unwrap_or_else(|| mname.clone());
                                                macro_defs.entry(local_name).or_insert((
                                                    *target,
                                                    Some(path.clone()),
                                                    doc.clone(),
                                                ));
                                            }
                                        }
                                        j += 1;
                                    }
                                }
                            }
                        }
                    }

                    // Handle qualified `<mod>.<macro>` references on the same line.
                    scan_qualified_macro_items(
                        items,
                        user_source,
                        sibling_macros,
                        hovers,
                        definitions,
                        occurrences,
                        &mut children,
                    );
                }
            }
            TokenTree::Set(items)
            | TokenTree::List(items)
            | TokenTree::Form(items)
            | TokenTree::FnForm(items) => {
                scan_qualified_macro_items(
                    items,
                    user_source,
                    sibling_macros,
                    hovers,
                    definitions,
                    occurrences,
                    &mut children,
                );
            }
            TokenTree::Iden(_)
            | TokenTree::Label(_)
            | TokenTree::Op(_, _)
            | TokenTree::Lit(_)
            | TokenTree::Placeholder(_) => {}
        }
        for child in children.into_iter().rev() {
            work.push(child);
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_raw_macro_refs(
    root: &Spanned<TokenTree>,
    user_source: &Arc<Source>,
    self_path: &str,
    macro_defs: &HashMap<String, (TextRange, Option<String>, Option<String>)>,
    hovers: &mut Vec<HoverEntry>,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    let mut work: Vec<&Spanned<TokenTree>> = vec![root];
    while let Some(tree) = work.pop() {
        let mut children: Vec<&Spanned<TokenTree>> = Vec::new();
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
                    // Skip `use mod.{ ... }` lines (already handled by `collect_cross_module_macro_refs`).
                    let is_use_line = matches!(line.item.first().map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "use")
                        || (matches!(line.item.first().map(|t| &t.item), Some(TokenTree::Op(op, _)) if op == "@pub")
                            && matches!(line.item.get(1).map(|t| &t.item), Some(TokenTree::Iden(kw)) if kw == "use"));
                    if is_use_line {
                        continue;
                    }
                    for (i, item) in line.item.iter().enumerate() {
                        if skip_decl_idx == Some(i) {
                            continue;
                        }
                        // Skip `.member` after a dot so record field names never collide with macros.
                        if i > 0 && matches!(&line.item[i - 1].item, TokenTree::Op(op, _) if op == ".") {
                            continue;
                        }
                        children.push(item);
                    }
                }
            }
            TokenTree::Brace(lines) => {
                for line in lines {
                    for (i, item) in line.item.iter().enumerate() {
                        if i > 0 && matches!(&line.item[i - 1].item, TokenTree::Op(op, _) if op == ".") {
                            continue;
                        }
                        children.push(item);
                    }
                }
            }
            TokenTree::Set(items)
            | TokenTree::List(items)
            | TokenTree::Form(items)
            | TokenTree::FnForm(items) => {
                for (i, item) in items.iter().enumerate() {
                    if i > 0 && matches!(&items[i - 1].item, TokenTree::Op(op, _) if op == ".") {
                        continue;
                    }
                    children.push(item);
                }
            }
            TokenTree::Iden(name) => {
                if is_user_span(&tree.span, user_source) {
                    if let Some((target, target_path, doc)) = macro_defs.get(name) {
                        let origin = span_to_text_range(&tree.span);
                        if target_path.is_some() || origin != *target {
                            definitions.push(DefinitionLink {
                                origin,
                                target: *target,
                                target_path: target_path.clone(),
                            });
                            hovers.push(HoverEntry {
                                range: origin,
                                contents: format_sig_hover(name, "macro", doc.as_deref()),
                            });
                            let anchor_path = target_path
                                .clone()
                                .unwrap_or_else(|| self_path.to_string());
                            occurrences.push(SymbolOccurrence {
                                key: SymbolTargetKey::Anchored {
                                    path: anchor_path,
                                    start_byte: target.start_byte,
                                    end_byte: target.end_byte,
                                },
                                name: name.clone(),
                                range: origin,
                                role: OccurrenceRole::Reference,
                                kind: SymbolKindTag::Macro,
                                is_exported: true,
                                is_builtin: false,
                                target_path: target_path.clone(),
                                target_range: Some(*target),
                            });
                        }
                    }
                }
            }
            TokenTree::Label(_)
            | TokenTree::Op(_, _)
            | TokenTree::Lit(_)
            | TokenTree::Placeholder(_) => {}
        }
        for child in children.into_iter().rev() {
            work.push(child);
        }
    }
}

struct SymbolSink<'a> {
    names: &'a HashMap<UniqueSymbol, String>,
    schemes: &'a HashMap<UniqueSymbol, Scheme>,
    kind: DocumentSymbolKind,
    sym_kind_tag: SymbolKindTag,
    full_range: TextRange,
    doc: Option<String>,
    owner_mod: Option<UniqueSymbol>,
    is_exported_top: bool,
    children: Vec<DocumentSymbolInfo>,
    out: &'a mut Vec<DocumentSymbolInfo>,
}

fn is_ident_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '-'
}

fn find_word_in_slice(slice: &str, ident: &str) -> Option<usize> {
    if ident.is_empty() {
        return None;
    }
    let mut search = 0usize;
    while let Some(rel) = slice[search..].find(ident) {
        let abs = search + rel;
        let before_ok = abs == 0
            || !slice[..abs]
                .chars()
                .next_back()
                .is_some_and(is_ident_word_char);
        let after_idx = abs + ident.len();
        let after_ok = !slice[after_idx..]
            .chars()
            .next()
            .is_some_and(is_ident_word_char);
        if before_ok && after_ok {
            return Some(abs);
        }
        search = after_idx;
    }
    None
}

fn find_word_subrange(span: &Span, ident: &str) -> TextRange {
    if ident.is_empty() {
        return span_to_text_range(span);
    }
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        if let Some(abs) = find_word_in_slice(slice, ident) {
            let sub = Span::new(span.source(), start + abs, ident.len());
            return span_to_text_range(&sub);
        }
    }
    find_ident_subrange(span, ident)
}

/// Finds whole-word `ident` inside `span` strictly after the first occurrence
/// of `marker` (e.g., `"="` for ADT constructors or `"{"` for `use` lists).
fn find_word_subrange_after(span: &Span, marker: &str, ident: &str) -> TextRange {
    if ident.is_empty() {
        return span_to_text_range(span);
    }
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        if let Some(mpos) = slice.find(marker) {
            let after = mpos + marker.len();
            if let Some(rel) = find_word_in_slice(&slice[after..], ident) {
                let sub = Span::new(span.source(), start + after + rel, ident.len());
                return span_to_text_range(&sub);
            }
        }
    }
    find_word_subrange(span, ident)
}

/// Finds the source export name immediately preceding `as <alias>` at `alias_origin`
/// inside a `use mod.{ orig as alias }` statement, avoiding false matches against
/// the module prefix or earlier aliases.
fn find_use_alias_source_range(
    stmt_span: &Span,
    field_name: &str,
    alias_origin: TextRange,
) -> Option<TextRange> {
    if field_name.is_empty() {
        return None;
    }
    let contents = &stmt_span.source().contents;
    let stmt_start = stmt_span.start().min(contents.len());
    let alias_start = alias_origin.start_byte.min(contents.len());
    if alias_start <= stmt_start {
        return None;
    }
    let prefix = contents.get(stmt_start..alias_start)?;
    let brace_rel = prefix.find('{').map(|i| i + 1).unwrap_or(0);
    let inside = &prefix[brace_rel..];
    let trimmed = inside.trim_end();
    let before_as = trimmed.strip_suffix("as")?;
    if before_as
        .chars()
        .next_back()
        .is_some_and(is_ident_word_char)
    {
        return None;
    }
    let before_name = before_as.trim_end();
    let src_end = stmt_start + brace_rel + before_name.len();
    let src_start = src_end.checked_sub(field_name.len())?;
    if contents.get(src_start..src_end) != Some(field_name) {
        return None;
    }
    if src_start > stmt_start
        && contents[..src_start]
            .chars()
            .next_back()
            .is_some_and(is_ident_word_char)
    {
        return None;
    }
    Some(span_to_text_range(&Span::new(
        stmt_span.source(),
        src_start,
        field_name.len(),
    )))
}

fn token_name(tok: &Token) -> Option<&str> {
    match tok {
        Token::Iden(s) | Token::Label(s) => Some(s.as_str()),
        _ => None,
    }
}

/// Token-aware lookup for a single `(exported_name, local_name)` entry inside
/// a `use mod.{ ... }` statement, returning `(exported_range, alias_range)` so
/// `use mod.{ Foo as Bar, Bar as Baz }` never confuses an earlier alias `Bar`
/// with the later source name `Bar`.
fn find_use_list_item_ranges(
    stmt_span: &Span,
    exported_name: &str,
    local_name: &str,
) -> (TextRange, Option<TextRange>) {
    let contents = &stmt_span.source().contents;
    let start = stmt_span.start().min(contents.len());
    let end = stmt_span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        if let Ok(lexed) = Lexer::lex(Source::named(slice, "<use-list>")) {
            let toks = &lexed.item;
            if let Some(open_idx) = toks
                .iter()
                .position(|t| matches!(t.item, Token::Open(Delim::Curly)))
            {
                let mut j = open_idx + 1;
                let mut depth = 1usize;
                while j < toks.len() && depth > 0 {
                    match &toks[j].item {
                        Token::Open(Delim::Curly | Delim::Set) => {
                            depth += 1;
                            j += 1;
                        }
                        Token::Close(Delim::Curly | Delim::Set) => {
                            depth -= 1;
                            j += 1;
                        }
                        Token::Sep => {
                            j += 1;
                        }
                        Token::Op(op, _) if op == "," => {
                            j += 1;
                        }
                        _ if depth == 1 => {
                            if let Some(src_name) = token_name(&toks[j].item) {
                                let src_span = Span::new(
                                    stmt_span.source(),
                                    start + toks[j].span.start(),
                                    toks[j].span.len(),
                                );
                                let has_as = toks
                                    .get(j + 1)
                                    .is_some_and(|t| matches!(&t.item, Token::Iden(s) if s == "as"));
                                if has_as {
                                    if let Some(alias_tok) = toks.get(j + 2) {
                                        if let Some(alias_name) = token_name(&alias_tok.item) {
                                            if src_name == exported_name && alias_name == local_name
                                            {
                                                let alias_span = Span::new(
                                                    stmt_span.source(),
                                                    start + alias_tok.span.start(),
                                                    alias_tok.span.len(),
                                                );
                                                return (
                                                    span_to_text_range(&src_span),
                                                    Some(span_to_text_range(&alias_span)),
                                                );
                                            }
                                            j += 3;
                                            continue;
                                        }
                                    }
                                    j += 2;
                                    continue;
                                } else if src_name == exported_name && exported_name == local_name {
                                    return (span_to_text_range(&src_span), None);
                                }
                            }
                            j += 1;
                        }
                        _ => {
                            j += 1;
                        }
                    }
                }
            }
        }
    }
    (
        find_word_subrange_after(stmt_span, "{", exported_name),
        None,
    )
}

pub(super) fn is_do_or_end_keyword(toks: &[Spanned<Token>], idx: usize, kw: &str) -> bool {
    if !matches!(&toks[idx].item, Token::Iden(s) if s == kw) {
        return false;
    }
    let prev_is_dot = idx > 0 && matches!(&toks[idx - 1].item, Token::Op(op, _) if op == ".");
    if prev_is_dot {
        return false;
    }
    let prev_is_rule_kw = idx > 0
        && matches!(&toks[idx - 1].item, Token::Iden(w) if matches!(w.as_str(), "token" | "rule" | "regex"))
        && !(idx >= 2 && matches!(&toks[idx - 2].item, Token::Op(op, _) if op == "."));
    let next = toks.get(idx + 1).map(|t| &t.item);
    let after_rule_kw = prev_is_rule_kw
        && (matches!(next, Some(Token::Open(Delim::Curly)))
            || matches!(
                next,
                Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
            ));
    if after_rule_kw {
        return false;
    }
    let next_is_field_op = matches!(next, Some(Token::Op(op, _)) if op == "=" || op == "::");
    !next_is_field_op
}

fn is_block_opener_tok(toks: &[Spanned<Token>], idx: usize) -> bool {
    matches!(
        toks.get(idx).map(|t| &t.item),
        Some(Token::Open(Delim::DoEnd | Delim::Curly))
    ) || (idx < toks.len() && is_do_or_end_keyword(toks, idx, "do"))
}

enum TokenScanFrame {
    DoEnd(DoEndElseTracker),
    Curly {
        is_nominal: bool,
        at_entry_start: bool,
        after_comma: bool,
    },
    Other(Delim),
}

#[inline]
fn clear_scan_curly_entry(stack: &mut [TokenScanFrame]) {
    if let Some(TokenScanFrame::Curly {
        ref mut at_entry_start,
        ref mut after_comma,
        ..
    }) = stack.last_mut()
    {
        *at_entry_start = false;
        *after_comma = false;
    }
}

fn step_scan_stack(
    stack: &mut Vec<TokenScanFrame>,
    toks: &[Spanned<Token>],
    idx: usize,
    cache: &mut TokenLookaheadCache,
) {
    let prev_is_dot = idx > 0 && matches!(&toks[idx - 1].item, Token::Op(op, _) if op == ".");
    let next = toks.get(idx + 1).map(|t| &t.item);
    match &toks[idx].item {
        Token::Sep => {
            match stack.last_mut() {
                Some(TokenScanFrame::DoEnd(tracker)) => tracker.on_sep(),
                Some(TokenScanFrame::Curly {
                    ref mut at_entry_start,
                    ref mut after_comma,
                    ..
                }) => {
                    *at_entry_start = true;
                    *after_comma = false;
                }
                _ => {}
            }
        }
        Token::Semi => {
            if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                tracker.on_semi();
            }
        }
        Token::Open(delim) => {
            let in_flat = matches!(
                stack.last(),
                Some(TokenScanFrame::Other(
                    Delim::Paren | Delim::FnParen | Delim::Square
                ))
            );
            let prev_tok = if in_flat {
                toks[..idx]
                    .iter()
                    .rev()
                    .find(|t| !matches!(t.item, Token::Sep))
                    .map(|t| &t.item)
            } else if idx > 0 {
                Some(&toks[idx - 1].item)
            } else {
                None
            };
            let is_nom = *delim == Delim::Curly && matches!(prev_tok, Some(Token::Label(_)));
            clear_scan_curly_entry(stack);
            match delim {
                Delim::DoEnd => stack.push(TokenScanFrame::DoEnd(DoEndElseTracker::default())),
                Delim::Curly => stack.push(TokenScanFrame::Curly {
                    is_nominal: is_nom,
                    at_entry_start: true,
                    after_comma: false,
                }),
                other => stack.push(TokenScanFrame::Other(other.clone())),
            }
        }
        Token::Close(delim) => {
            let matches_top = match (stack.last(), delim) {
                (Some(TokenScanFrame::DoEnd(_)), Delim::DoEnd) => true,
                (Some(TokenScanFrame::Curly { .. }), Delim::Curly) => true,
                (Some(TokenScanFrame::Other(Delim::Set)), Delim::Curly) => true,
                (Some(TokenScanFrame::Other(Delim::FnParen)), Delim::Paren) => true,
                (Some(TokenScanFrame::Other(d)), c) => d == c,
                _ => false,
            };
            if matches_top {
                stack.pop();
                if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
            }
        }
        Token::Iden(s) if s == "do" || s == "end" => {
            let is_do = s == "do";
            let next_is_eq = matches!(next, Some(Token::Op(op, _)) if op == "=");
            let next_is_colon = matches!(next, Some(Token::Op(op, _)) if op == "::");
            let before_comma = matches!(next, Some(Token::Op(op, _)) if op == ",");
            let next_is_field_op = next_is_eq || next_is_colon;
            let prev_is_rule_kw = idx > 0
                && matches!(&toks[idx - 1].item, Token::Iden(w) if matches!(w.as_str(), "token" | "rule" | "regex"))
                && !(idx >= 2 && matches!(&toks[idx - 2].item, Token::Op(op, _) if op == "."));
            let after_rule_kw = prev_is_rule_kw
                && (matches!(next, Some(Token::Open(Delim::Curly)))
                    || matches!(
                        next,
                        Some(Token::Lit(crate::common::Lit::Regex(rx))) if rx.grammar_origin().is_some()
                    ));
            let curly_exempt = match stack.last() {
                Some(&TokenScanFrame::Curly {
                    is_nominal,
                    at_entry_start,
                    after_comma,
                }) => {
                    let next_is_close_curly = matches!(next, Some(Token::Close(Delim::Curly)));
                    let next_sep_then_close = matches!(next, Some(Token::Sep))
                        && toks
                            .get(idx + 2..)
                            .and_then(|rest| rest.iter().find(|t| !matches!(t.item, Token::Sep)))
                            .is_some_and(|t| matches!(t.item, Token::Close(Delim::Curly)));
                    next_is_colon
                        || (at_entry_start && before_comma)
                        || ((is_nominal || after_comma)
                            && at_entry_start
                            && if is_do {
                                next_is_close_curly || next_sep_then_close
                            } else {
                                next_is_close_curly || matches!(next, Some(Token::Sep))
                            })
                }
                _ => false,
            };
            let is_exempt = prev_is_dot || after_rule_kw || next_is_eq || curly_exempt;
            if !is_exempt {
                if is_do {
                    let is_chain = match stack.last_mut() {
                        Some(TokenScanFrame::DoEnd(tracker)) => {
                            tracker.resolve_do_in_tokens(toks, idx + 1, 0, cache)
                        }
                        _ => false,
                    };
                    if !is_chain {
                        clear_scan_curly_entry(stack);
                        stack.push(TokenScanFrame::DoEnd(DoEndElseTracker::default()));
                    }
                } else if matches!(stack.last(), Some(TokenScanFrame::DoEnd(_))) {
                    stack.pop();
                    if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                }
            } else {
                clear_scan_curly_entry(stack);
                if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                    tracker.on_word(s, prev_is_dot, next_is_field_op);
                }
            }
        }
        Token::Op(op, spacing) => {
            if let Some(TokenScanFrame::Curly {
                ref mut at_entry_start,
                ref mut after_comma,
                ..
            }) = stack.last_mut()
            {
                if op == "," {
                    *at_entry_start = true;
                    *after_comma = true;
                } else {
                    *at_entry_start = false;
                    *after_comma = false;
                }
            }
            if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                tracker.on_op_with_spacing(op, *spacing);
            }
        }
        other => {
            clear_scan_curly_entry(stack);
            if let Some(TokenScanFrame::DoEnd(tracker)) = stack.last_mut() {
                let next_is_field_op =
                    matches!(next, Some(Token::Op(op, _)) if op == "=" || op == "::");
                tracker.on_token(other, prev_is_dot, next_is_field_op);
            }
        }
    }
}

/// Token-aware lookup for the capture binder `cap_name` in
/// `handle ... with <cap> do`, `handler <cap> do`, or
/// `on-raise/on-warn/on-effect <cap> do/{ ... }`, skipping nested `match k do`
/// or nested `handle ... with k do` expressions inside the handled body.
fn find_handle_cap_range(stmt_span: &Span, cap_name: &str) -> Option<TextRange> {
    if cap_name.is_empty() {
        return None;
    }
    let contents = &stmt_span.source().contents;
    let start = stmt_span.start().min(contents.len());
    let end = stmt_span.end().min(contents.len());
    let slice = contents.get(start..end)?;
    let toks = Lexer::lex(Source::named(slice, "<handle-cap>")).ok()?.item;
    let first = toks.first()?;
    match &first.item {
        Token::Iden(kw) if kw == "handle" => {
            let mut scan_stack: Vec<TokenScanFrame> = Vec::new();
            let mut lookahead_cache = TokenLookaheadCache::default();
            let mut handle_nest = 0usize;
            let mut j = 1usize;
            while j < toks.len() {
                if scan_stack.is_empty() {
                    match &toks[j].item {
                        Token::Iden(s) if s == "handle" || s == "restart" => {
                            handle_nest += 1;
                            j += 1;
                            continue;
                        }
                        Token::Iden(s) if s == "with" => {
                            if handle_nest == 0 {
                                let cap_ok = toks.get(j + 1).is_some_and(|t| {
                                    matches!(&t.item, Token::Iden(n) if n == cap_name)
                                });
                                let block_ok = is_block_opener_tok(&toks, j + 2);
                                if cap_ok && block_ok {
                                    let ct = &toks[j + 1];
                                    return Some(span_to_text_range(&Span::new(
                                        stmt_span.source(),
                                        start + ct.span.start(),
                                        ct.span.len(),
                                    )));
                                }
                                return None;
                            }
                            handle_nest -= 1;
                            j += 1;
                            continue;
                        }
                        _ => {}
                    }
                }
                step_scan_stack(&mut scan_stack, &toks, j, &mut lookahead_cache);
                j += 1;
            }
            None
        }
        Token::Iden(kw)
            if matches!(
                kw.as_str(),
                "handler" | "on-raise" | "on-warn" | "on-effect"
            ) =>
        {
            let cap_tok = toks.get(1)?;
            if matches!(&cap_tok.item, Token::Iden(n) if n == cap_name)
                && is_block_opener_tok(&toks, 2)
            {
                Some(span_to_text_range(&Span::new(
                    stmt_span.source(),
                    start + cap_tok.span.start(),
                    cap_tok.span.len(),
                )))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Token-aware lookup for the exported alias span `exported_name` inside
/// top-level `@pub { local_name as exported_name }` in `sib_src`, ignoring
/// comments, strings, and nested `mod` blocks.
fn find_pub_alias_export_range(
    sib_src: &Arc<Source>,
    local_name: &str,
    exported_name: &str,
) -> Option<TextRange> {
    let toks = Lexer::lex(Arc::clone(sib_src)).ok()?.item;
    let mut scan_stack: Vec<TokenScanFrame> = Vec::new();
    let mut lookahead_cache = TokenLookaheadCache::default();
    let mut i = 0usize;
    while i < toks.len() {
        if scan_stack.is_empty()
            && matches!(&toks[i].item, Token::Op(op, _) if op == "@")
            && toks
                .get(i + 1)
                .is_some_and(|t| matches!(&t.item, Token::Iden(s) if s == "pub"))
            && toks
                .get(i + 2)
                .is_some_and(|t| matches!(t.item, Token::Open(Delim::Curly)))
        {
            let mut j = i + 3;
            let mut inner_depth = 1usize;
            while j < toks.len() && inner_depth > 0 {
                match &toks[j].item {
                    Token::Open(_) => {
                        inner_depth += 1;
                        j += 1;
                    }
                    Token::Close(_) => {
                        inner_depth -= 1;
                        j += 1;
                    }
                    Token::Sep => {
                        j += 1;
                    }
                    Token::Op(op, _) if op == "," => {
                        j += 1;
                    }
                    _ if inner_depth == 1 => {
                        if let Some(loc) = token_name(&toks[j].item) {
                            let has_as = toks
                                .get(j + 1)
                                .is_some_and(|t| matches!(&t.item, Token::Iden(s) if s == "as"));
                            if has_as {
                                if let Some(exp_tok) = toks.get(j + 2) {
                                    if loc == local_name
                                        && token_name(&exp_tok.item) == Some(exported_name)
                                    {
                                        return Some(span_to_text_range(&exp_tok.span));
                                    }
                                    j += 3;
                                    continue;
                                }
                            }
                        }
                        j += 1;
                    }
                    _ => {
                        j += 1;
                    }
                }
            }
            i = j;
            continue;
        }
        step_scan_stack(&mut scan_stack, &toks, i, &mut lookahead_cache);
        i += 1;
    }
    None
}

/// Collects the byte start offset of every standalone `name :: ...` signature
/// head occurring at delimiter depth 0 within `contents[range_start..range_end]`.
pub(super) fn collect_stacked_sig_head_offsets(
    contents: &str,
    range_start: usize,
    range_end: usize,
    name: &str,
) -> Vec<usize> {
    let mut out = Vec::new();
    let Some(slice) = contents.get(range_start..range_end) else {
        return out;
    };
    let bytes = slice.as_bytes();
    let name_bytes = name.as_bytes();
    if name_bytes.is_empty() {
        return out;
    }
    let mut i = 0usize;
    let mut at_line_start = true;
    let mut delim_depth = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if at_line_start {
            if b == b' ' || b == b'\t' || b == b'\r' {
                i += 1;
                continue;
            }
            if b == b'\n' {
                i += 1;
                continue;
            }
            at_line_start = false;
            if delim_depth == 0
                && bytes[i..].starts_with(name_bytes)
                && i + name_bytes.len() < bytes.len()
            {
                let mut j = i + name_bytes.len();
                while j < bytes.len() && matches!(bytes[j], b' ' | b'\t') {
                    j += 1;
                }
                if bytes[j..].starts_with(b"::") && bytes.get(j + 2) != Some(&b':') {
                    out.push(range_start + i);
                    i = j + 2;
                    continue;
                }
            }
        }
        match b {
            b'\n' => {
                at_line_start = true;
                i += 1;
            }
            b';' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b';' {
                    i += 2;
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                } else {
                    at_line_start = true;
                    i += 1;
                }
            }
            b'"' | b'\'' => {
                let q = b;
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == q {
                        i += 1;
                        break;
                    }
                    if bytes[i] == b'\n' {
                        at_line_start = true;
                    }
                    i += 1;
                }
            }
            b'(' | b'[' | b'{' => {
                delim_depth = delim_depth.saturating_add(1);
                i += 1;
            }
            b')' | b']' | b'}' => {
                delim_depth = delim_depth.saturating_sub(1);
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }
    out
}

/// Collects the byte start offset of every recited `name | ...` clause head
/// occurring at delimiter depth 0 within `user_source[range_start..range_end]`,
/// respecting `;;` comments, strings, `#_` discards, `{ do }` / `{ end }`
/// record punning, grammar rule names, and nested `do ... end` / `else if ... do`
/// blocks without copying the slice into a fresh [`Source`].
pub(super) fn collect_recited_multi_head_offsets(
    user_source: &Arc<Source>,
    range_start: usize,
    range_end: usize,
    name: &str,
    user_tokens: Option<&[Spanned<Token>]>,
) -> Vec<usize> {
    let mut out = Vec::new();
    let contents = &user_source.contents;
    if name.is_empty()
        || range_start >= range_end
        || range_end > contents.len()
        || !contents.is_char_boundary(range_start)
        || !contents.is_char_boundary(range_end)
    {
        return out;
    }
    // O(1) fast path: if the first non-whitespace, non-comment token after
    // `name :: multi` is a bare `|`, this declaration uses default omitted-name
    // style and cannot have recited clause heads.
    let bytes = contents.as_bytes();
    let mut peek = range_start;
    while peek < range_end {
        let b = bytes[peek];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0B | 0x0C) {
            peek += 1;
        } else if b == b';' && peek + 1 < range_end && bytes[peek + 1] == b';' {
            peek += 2;
            while peek < range_end && bytes[peek] != b'\n' {
                peek += 1;
            }
        } else if b >= 0x80 {
            let c = contents[peek..range_end].chars().next().unwrap();
            if c.is_whitespace() {
                peek += c.len_utf8();
            } else {
                break;
            }
        } else {
            break;
        }
    }
    if peek >= range_end {
        return out;
    }
    if bytes[peek] == b'|'
        && (peek + 1 >= range_end || !matches!(bytes[peek + 1], b'>' | b'?' | b'|'))
    {
        return out;
    }

    let owned_toks;
    let toks: &[Spanned<Token>] = if let Some(all_toks) = user_tokens {
        let lo = all_toks.partition_point(|t| t.span.start() < range_start);
        let hi = all_toks.partition_point(|t| t.span.start() < range_end);
        &all_toks[lo..hi]
    } else {
        let Ok(lexed) = Lexer::lex_range(Arc::clone(user_source), range_start, range_end, 0, 0)
        else {
            return out;
        };
        owned_toks = lexed;
        &owned_toks
    };
    let mut lookahead_cache = TokenLookaheadCache::default();
    let mut first = 0usize;
    while first < toks.len() {
        match &toks[first].item {
            Token::Sep => first += 1,
            Token::Discard => {
                let (next_idx, _) =
                    skip_discard_in_tokens_cached(toks, first, &mut lookahead_cache);
                if next_idx <= first {
                    break;
                }
                first = next_idx;
            }
            Token::Op(op, _) if op == "|" => return out,
            _ => break,
        }
    }

    let mut scan_stack: Vec<TokenScanFrame> = Vec::new();
    let mut at_line_start = false;
    let mut idx = 0usize;
    while idx < toks.len() {
        match &toks[idx].item {
            Token::Sep | Token::Semi => {
                at_line_start = true;
                step_scan_stack(&mut scan_stack, toks, idx, &mut lookahead_cache);
                idx += 1;
            }
            Token::Discard => {
                let (next_idx, saw_sep) =
                    skip_discard_in_tokens_cached(toks, idx, &mut lookahead_cache);
                if saw_sep {
                    at_line_start = true;
                    match scan_stack.last_mut() {
                        Some(TokenScanFrame::DoEnd(tracker)) => tracker.on_sep(),
                        Some(TokenScanFrame::Curly {
                            ref mut at_entry_start,
                            ref mut after_comma,
                            ..
                        }) => {
                            *at_entry_start = true;
                            *after_comma = false;
                        }
                        _ => {}
                    }
                }
                idx = if next_idx > idx { next_idx } else { idx + 1 };
            }
            _ => {
                if at_line_start
                    && scan_stack.is_empty()
                    && matches!(&toks[idx].item, Token::Iden(w) if w == name)
                {
                    let mut p = idx + 1;
                    while p < toks.len() && matches!(toks[p].item, Token::Discard) {
                        let (next_p, saw_sep) =
                            skip_discard_in_tokens_cached(toks, p, &mut lookahead_cache);
                        if saw_sep || next_p <= p {
                            break;
                        }
                        p = next_p;
                    }
                    if matches!(toks.get(p).map(|t| &t.item), Some(Token::Op(op, _)) if op == "|") {
                        out.push(toks[idx].span.start());
                    }
                }
                at_line_start = false;
                step_scan_stack(&mut scan_stack, toks, idx, &mut lookahead_cache);
                idx += 1;
            }
        }
    }
    out
}

fn collect_recited_multi_head_occurrences(
    assign_span: &Span,
    pat: &Spanned<Pattern<UniqueSymbol>>,
    user_source: &Arc<Source>,
    user_tokens: Option<&[Spanned<Token>]>,
    names: &HashMap<UniqueSymbol, String>,
    index: &mut DefIndex,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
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
    let sym_kind = index
        .sym_kinds
        .get(sym)
        .copied()
        .unwrap_or(SymbolKindTag::Function);
    let is_exported = index.sym_is_exported.contains(sym);
    let key = index.key_for_sym(*sym, sym_kind);
    let target_range = index.sym_defs.get(sym).copied();
    let offsets = collect_recited_multi_head_offsets(
        user_source,
        pat.span.end(),
        assign_span.end(),
        name,
        user_tokens,
    );
    for &off in &offsets {
        let rec_range = span_to_text_range(&Span::new(user_source, off, name.len()));
        occurrences.push(SymbolOccurrence {
            key: key.clone(),
            name: name.clone(),
            range: rec_range,
            role: OccurrenceRole::Reference,
            kind: sym_kind,
            is_exported,
            is_builtin: false,
            target_path: None,
            target_range,
        });
    }
    if !offsets.is_empty() {
        index
            .recited_multi_head_offsets
            .insert((assign_span.start(), assign_span.end()), offsets);
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_pattern_defs(
    root_pat: &Spanned<Pattern<UniqueSymbol>>,
    is_param: bool,
    root_record_field: Option<&str>,
    user_source: &Arc<Source>,
    names: &HashMap<UniqueSymbol, String>,
    index: &mut DefIndex,
    mut sink: Option<&mut SymbolSink<'_>>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    enum PatDefWork<'a> {
        Visit(&'a Spanned<Pattern<UniqueSymbol>>, Option<&'a str>),
        AfterTyped(
            &'a Spanned<Pattern<UniqueSymbol>>,
            &'a Spanned<Pattern<UniqueSymbol>>,
        ),
    }

    let mut work: Vec<PatDefWork<'_>> = vec![PatDefWork::Visit(root_pat, root_record_field)];
    while let Some(item) = work.pop() {
        match item {
            PatDefWork::AfterTyped(pat, inner) => {
                // Record every standalone type-signature head (`foo :: T` or
                // stacked `foo :: T1` / `foo :: T2` / `foo :: multi` above `foo`)
                // as an occurrence sharing the same key so rename keeps every
                // signature line synchronized with the definition.
                if is_user_span(&pat.span, user_source) && is_user_span(&inner.span, user_source) {
                    let outer_start = pat.span.start();
                    if outer_start < inner.span.start() {
                        if let Pattern::Symbol(sym) = &inner.item {
                            if let Some(name) = names.get(sym) {
                                let sym_kind = index
                                    .sym_kinds
                                    .get(sym)
                                    .copied()
                                    .unwrap_or(SymbolKindTag::Value);
                                let is_exported = index.sym_is_exported.contains(sym);
                                let key = index.key_for_sym(*sym, sym_kind);
                                let target_range = index.sym_defs.get(sym).copied();
                                let offsets = collect_stacked_sig_head_offsets(
                                    &user_source.contents,
                                    outer_start,
                                    inner.span.start(),
                                    name,
                                );
                                for off in offsets {
                                    let sig_range = span_to_text_range(&Span::new(
                                        user_source,
                                        off,
                                        name.len(),
                                    ));
                                    occurrences.push(SymbolOccurrence {
                                        key: key.clone(),
                                        name: name.clone(),
                                        range: sig_range,
                                        role: OccurrenceRole::Reference,
                                        kind: sym_kind,
                                        is_exported,
                                        is_builtin: false,
                                        target_path: None,
                                        target_range,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            PatDefWork::Visit(pat, in_record_field) => match &pat.item {
                Pattern::Symbol(sym) => {
                    if is_user_span(&pat.span, user_source) {
                        let sel = span_to_text_range(&pat.span);
                        let is_reassignment = index
                            .sym_defs
                            .get(sym)
                            .is_some_and(|&existing| existing != sel);
                        index.sym_defs.entry(*sym).or_insert(sel);
                        let sym_kind = if index.mut_syms.contains(sym) {
                            SymbolKindTag::Mutable
                        } else if let Some(ref s) = sink {
                            s.sym_kind_tag
                        } else if is_param {
                            SymbolKindTag::Parameter
                        } else {
                            SymbolKindTag::Value
                        };
                        index.sym_kinds.entry(*sym).or_insert(sym_kind);
                        if !is_reassignment {
                            if let Some(ref mut s) = sink {
                                if let Some(ref doc) = s.doc {
                                    index.sym_docs.entry(*sym).or_insert_with(|| doc.clone());
                                }
                                if let Some(name) = s.names.get(sym) {
                                    let is_exp = s.is_exported_top
                                        && (s.owner_mod.is_some()
                                            || !index.root_has_pub
                                            || (index.root_pub_locals.contains(name)
                                                && !index.root_pub_aliased_only_locals.contains(name)));
                                    if is_exp {
                                        index.sym_is_exported.insert(*sym);
                                    }
                                    if s.owner_mod.is_none() {
                                        index.top_level_syms.entry(name.clone()).or_insert(*sym);
                                    }
                                    let detail = s.schemes.get(sym).map(format_user_scheme);
                                    if let Some(mod_sym) = s.owner_mod {
                                        index.module_members.insert(
                                            (mod_sym, name.clone()),
                                            (sel, detail.clone(), s.doc.clone()),
                                        );
                                        index
                                            .module_member_kinds
                                            .insert((mod_sym, name.clone()), sym_kind);
                                        if sym_kind == SymbolKindTag::Module {
                                            index.module_submodules.insert((mod_sym, name.clone()), *sym);
                                        }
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
                                        exported_names: Vec::new(),
                                    });
                                }
                            }
                            if let Some(name) = names.get(sym) {
                                if !name.starts_with("__") && !name.contains('#') {
                                    let is_pun = in_record_field == Some(name.as_str())
                                        && user_source
                                            .contents
                                            .get(..pat.span.start())
                                            .is_none_or(|before| !before.trim_end().ends_with('='));
                                    let role = if is_pun {
                                        OccurrenceRole::PunnedFieldPat
                                    } else {
                                        OccurrenceRole::Declaration
                                    };
                                    let is_exported = index.sym_is_exported.contains(sym);
                                    let key = index.key_for_sym(*sym, sym_kind);
                                    occurrences.push(SymbolOccurrence {
                                        key,
                                        name: name.clone(),
                                        range: sel,
                                        role,
                                        kind: sym_kind,
                                        is_exported,
                                        is_builtin: false,
                                        target_path: None,
                                        target_range: Some(sel),
                                    });
                                }
                            }
                        } else if let Some(name) = names.get(sym) {
                            if !name.starts_with("__") && !name.contains('#') {
                                let is_pun = in_record_field == Some(name.as_str())
                                    && user_source
                                        .contents
                                        .get(..pat.span.start())
                                        .is_none_or(|before| !before.trim_end().ends_with('='));
                                let role = if is_pun {
                                    OccurrenceRole::PunnedFieldPat
                                } else {
                                    OccurrenceRole::Reference
                                };
                                let is_exported = index.sym_is_exported.contains(sym);
                                let key = index.key_for_sym(*sym, sym_kind);
                                occurrences.push(SymbolOccurrence {
                                    key,
                                    name: name.clone(),
                                    range: sel,
                                    role,
                                    kind: sym_kind,
                                    is_exported,
                                    is_builtin: false,
                                    target_path: index.sym_def_paths.get(sym).cloned(),
                                    target_range: index.sym_defs.get(sym).copied(),
                                });
                            }
                        }
                    }
                }
                Pattern::Typed(inner, _) => {
                    work.push(PatDefWork::AfterTyped(pat, inner));
                    work.push(PatDefWork::Visit(inner, None));
                }
                Pattern::Label(_, inner) => {
                    work.push(PatDefWork::Visit(inner, None));
                }
                Pattern::As(alias, inner) => {
                    if is_user_span(&alias.span, user_source) {
                        let sel = span_to_text_range(&alias.span);
                        let is_reassignment = index
                            .sym_defs
                            .get(&alias.item)
                            .is_some_and(|&existing| existing != sel);
                        index.sym_defs.entry(alias.item).or_insert(sel);
                        let sym_kind = if index.mut_syms.contains(&alias.item) {
                            SymbolKindTag::Mutable
                        } else if is_param {
                            SymbolKindTag::Parameter
                        } else {
                            SymbolKindTag::Value
                        };
                        index.sym_kinds.entry(alias.item).or_insert(sym_kind);
                        if !is_reassignment {
                            if let Some(ref mut s) = sink {
                                if let Some(ref doc) = s.doc {
                                    index
                                        .sym_docs
                                        .entry(alias.item)
                                        .or_insert_with(|| doc.clone());
                                }
                                if let Some(name) = s.names.get(&alias.item) {
                                    let is_exp = s.is_exported_top
                                        && (s.owner_mod.is_some()
                                            || !index.root_has_pub
                                            || (index.root_pub_locals.contains(name)
                                                && !index.root_pub_aliased_only_locals.contains(name)));
                                    if is_exp {
                                        index.sym_is_exported.insert(alias.item);
                                    }
                                    let detail = s.schemes.get(&alias.item).map(format_user_scheme);
                                    if let Some(mod_sym) = s.owner_mod {
                                        index.module_members.insert(
                                            (mod_sym, name.clone()),
                                            (sel, detail.clone(), s.doc.clone()),
                                        );
                                        index
                                            .module_member_kinds
                                            .insert((mod_sym, name.clone()), sym_kind);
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
                                        exported_names: Vec::new(),
                                    });
                                }
                            }
                            if let Some(name) = names.get(&alias.item) {
                                if !name.starts_with("__") && !name.contains('#') {
                                    let is_exported = index.sym_is_exported.contains(&alias.item);
                                    let key = index.key_for_sym(alias.item, sym_kind);
                                    occurrences.push(SymbolOccurrence {
                                        key,
                                        name: name.clone(),
                                        range: sel,
                                        role: OccurrenceRole::Declaration,
                                        kind: sym_kind,
                                        is_exported,
                                        is_builtin: false,
                                        target_path: None,
                                        target_range: Some(sel),
                                    });
                                }
                            }
                        } else if let Some(name) = names.get(&alias.item) {
                            if !name.starts_with("__") && !name.contains('#') {
                                let is_exported = index.sym_is_exported.contains(&alias.item);
                                let key = index.key_for_sym(alias.item, sym_kind);
                                occurrences.push(SymbolOccurrence {
                                    key,
                                    name: name.clone(),
                                    range: sel,
                                    role: OccurrenceRole::Reference,
                                    kind: sym_kind,
                                    is_exported,
                                    is_builtin: false,
                                    target_path: index.sym_def_paths.get(&alias.item).cloned(),
                                    target_range: index.sym_defs.get(&alias.item).copied(),
                                });
                            }
                        }
                    }
                    work.push(PatDefWork::Visit(inner, None));
                }
                Pattern::Tuple(items) => {
                    for item in items.iter().rev() {
                        work.push(PatDefWork::Visit(item, None));
                    }
                }
                Pattern::List { head, rest } => {
                    if let Some(r) = rest {
                        work.push(PatDefWork::Visit(r, None));
                    }
                    for item in head.iter().rev() {
                        work.push(PatDefWork::Visit(item, None));
                    }
                }
                Pattern::Record { fields, .. } => {
                    for (fname, p) in fields.iter().rev() {
                        work.push(PatDefWork::Visit(p, Some(fname.as_str())));
                    }
                }
                Pattern::Or(alts) => {
                    for alt in alts.iter().rev() {
                        work.push(PatDefWork::Visit(alt, None));
                    }
                }
                Pattern::Wildcard | Pattern::Lit(_) => {}
            },
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_defs_and_symbols(
    root: &Spanned<SST>,
    root_is_top_level: bool,
    root_owner_mod: Option<UniqueSymbol>,
    user_source: &Arc<Source>,
    user_tokens: Option<&[Spanned<Token>]>,
    names: &HashMap<UniqueSymbol, String>,
    schemes: &HashMap<UniqueSymbol, Scheme>,
    index: &mut DefIndex,
    symbols: &mut Vec<DocumentSymbolInfo>,
    definitions: &mut Vec<DefinitionLink>,
    hovers: &mut Vec<HoverEntry>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    enum DefWork<'a> {
        Visit {
            node: &'a Spanned<SST>,
            is_top_level: bool,
            owner_mod: Option<UniqueSymbol>,
        },
        PatDefs {
            pat: &'a Spanned<Pattern<UniqueSymbol>>,
            is_param: bool,
        },
        FinishScopedModule {
            node: &'a Spanned<SST>,
            pat: &'a Spanned<Pattern<UniqueSymbol>>,
            sm: &'a crate::construct::tree::ScopedModule<Spanned<SST>>,
            is_top_level: bool,
            owner_mod: Option<UniqueSymbol>,
            kind: DocumentSymbolKind,
            sym_kind_tag: SymbolKindTag,
        },
    }

    let mut work: Vec<DefWork<'_>> = vec![DefWork::Visit {
        node: root,
        is_top_level: root_is_top_level,
        owner_mod: root_owner_mod,
    }];
    let mut nested_symbols: Vec<Vec<DocumentSymbolInfo>> = Vec::new();

    while let Some(item) = work.pop() {
        match item {
            DefWork::PatDefs { pat, is_param } => {
                collect_pattern_defs(
                    pat,
                    is_param,
                    None,
                    user_source,
                    names,
                    index,
                    None,
                    occurrences,
                );
            }
            DefWork::FinishScopedModule {
                node,
                pat,
                sm,
                is_top_level,
                owner_mod,
                kind,
                sym_kind_tag,
            } => {
                let mut mod_children = nested_symbols.pop().unwrap_or_default();
                if let Some(ref type_exports) = sm.type_exports {
                    let mut exports_by_local: HashMap<&str, Vec<&str>> = HashMap::new();
                    let mut seen_exports: HashSet<(&str, &str)> = HashSet::new();
                    for (exp_name, sym) in &sm.exports {
                        if let Some(local_name) = names.get(sym) {
                            record_pub_export(
                                &mut exports_by_local,
                                &mut seen_exports,
                                local_name.as_str(),
                                exp_name.as_str(),
                            );
                        }
                    }
                    for (exp_type, local_type) in type_exports.iter() {
                        record_pub_export(
                            &mut exports_by_local,
                            &mut seen_exports,
                            local_type.as_str(),
                            exp_type.as_str(),
                        );
                    }
                    annotate_pub_exports(
                        &mut mod_children,
                        &exports_by_local,
                        None,
                        &mut index.used_export_alias_bytes,
                    );
                }
                let active_symbols = nested_symbols.last_mut().unwrap_or(symbols);
                if is_top_level && is_user_span(&node.span, user_source) {
                    let full_range = span_to_text_range(&node.span);
                    let doc = index.doc_by_target_line.get(&full_range.start_line).cloned();
                    let mut sink = SymbolSink {
                        names,
                        schemes,
                        kind,
                        sym_kind_tag,
                        full_range,
                        doc,
                        owner_mod,
                        is_exported_top: true,
                        children: mod_children,
                        out: active_symbols,
                    };
                    collect_pattern_defs(
                        pat,
                        false,
                        None,
                        user_source,
                        names,
                        index,
                        Some(&mut sink),
                        occurrences,
                    );
                } else {
                    collect_pattern_defs(
                        pat,
                        false,
                        None,
                        user_source,
                        names,
                        index,
                        None,
                        occurrences,
                    );
                }
            }
            DefWork::Visit {
                node,
                is_top_level,
                owner_mod,
            } => {
                let active_symbols = nested_symbols.last_mut().unwrap_or(symbols);
                match &node.item {
                    SST::Base(base) => match base {
                        Base::Block(stmts) => {
                            for stmt in stmts.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: stmt,
                                    is_top_level,
                                    owner_mod,
                                });
                            }
                        }
                        Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                            // Record top-level `std.*` symbols (such as `OpenTopLevel` rebinds for
                            // `Write`, `Exit`, `Read-File`, `Par-Map`, `Term-Enter-Raw`) without
                            // sweeping in `<prelude>` internals or `std = module do ... end`.
                            if is_top_level
                                && owner_mod.is_none()
                                && matches!(base, Base::Assign(_, _))
                                && !matches!(&rhs.item, SST::ScopedModule(_))
                                && !is_user_span(&node.span, user_source)
                                && is_std_source_path(&node.span.source().path_display())
                            {
                                if let Some(sym) = pattern_primary_sym(&pat.item) {
                                    if names.get(&sym).is_some_and(|n| {
                                        n != "std" && !super::docs::is_synthetic_sym_name(n)
                                    }) {
                                        index.std_top_level_syms.insert(sym);
                                    }
                                }
                            }

                            // `use mod.{ a, b }` lowers to `Assign(Record { ... }, Symbol(mod_sym))`.
                            // Link imported names directly to their definitions inside the module,
                            // recording `SymbolOccurrence`s for workspace rename and surfacing
                            // `@pub use` re-exports in `symbols` for `kk doc`.
                            if is_user_span(&node.span, user_source)
                                && pattern_intersects_sym_set(&pat.item, &index.use_import_syms)
                            {
                                if let Some(mod_sym) = resolve_module_sym(rhs, index) {
                                    // Link the module root itself in `use mod.{ ... }` to its definition/file.
                                    if is_user_span(&rhs.span, user_source) {
                                        if let Some(&mod_target) = index.sym_defs.get(&mod_sym) {
                                            definitions.push(DefinitionLink {
                                                origin: span_to_text_range(&rhs.span),
                                                target: mod_target,
                                                target_path: index
                                                    .sym_def_paths
                                                    .get(&mod_sym)
                                                    .cloned(),
                                            });
                                        }
                                    }
                                    if let Pattern::Record { fields, .. } = &pat.item {
                                        for (field_name, fpat) in fields {
                                            let local_sym_opt = pattern_primary_sym(&fpat.item);
                                            let local_name_opt =
                                                local_sym_opt.and_then(|s| names.get(&s).cloned());
                                            let is_aliased = local_name_opt
                                                .as_deref()
                                                .is_some_and(|ln| ln != field_name.as_str());
                                            let is_pub_use = local_sym_opt
                                                .is_some_and(|s| index.pub_use_import_syms.contains(&s));

                                            if let Some((target, detail, member_doc)) = index
                                                .module_members
                                                .get(&(mod_sym, field_name.clone()))
                                                .cloned()
                                            {
                                                let target_path = index
                                                    .module_member_paths
                                                    .get(&(mod_sym, field_name.clone()))
                                                    .cloned();
                                                let rename_anchor = index
                                                    .module_member_rename_anchors
                                                    .get(&(mod_sym, field_name.clone()))
                                                    .copied()
                                                    .unwrap_or(target);
                                                let member_kind = index
                                                    .module_member_kinds
                                                    .get(&(mod_sym, field_name.clone()))
                                                    .copied()
                                                    .unwrap_or(SymbolKindTag::Value);
                                                if is_user_span(&fpat.span, user_source) {
                                                    let origin = span_to_text_range(&fpat.span);
                                                    definitions.push(DefinitionLink {
                                                        origin,
                                                        target,
                                                        target_path: target_path.clone(),
                                                    });
                                                    let anchored = index.anchored_key(
                                                        target_path.as_deref(),
                                                        rename_anchor,
                                                        member_kind,
                                                    );
                                                    if is_aliased {
                                                        if let Some(src_range) =
                                                            find_use_alias_source_range(
                                                                &node.span,
                                                                field_name,
                                                                origin,
                                                            )
                                                        {
                                                            if src_range != origin {
                                                                definitions.push(DefinitionLink {
                                                                    origin: src_range,
                                                                    target,
                                                                    target_path: target_path.clone(),
                                                                });
                                                                occurrences.push(SymbolOccurrence {
                                                                    key: anchored,
                                                                    name: field_name.clone(),
                                                                    range: src_range,
                                                                    role: OccurrenceRole::UseImportSource,
                                                                    kind: member_kind,
                                                                    is_exported: true,
                                                                    is_builtin: false,
                                                                    target_path: target_path.clone(),
                                                                    target_range: Some(target),
                                                                });
                                                            }
                                                        }
                                                        if let Some(local_sym) = local_sym_opt {
                                                            occurrences.push(SymbolOccurrence {
                                                                key: SymbolTargetKey::Local(local_sym.0),
                                                                name: local_name_opt
                                                                    .clone()
                                                                    .unwrap_or_else(|| {
                                                                        field_name.clone()
                                                                    }),
                                                                range: origin,
                                                                role: OccurrenceRole::UseImportAlias,
                                                                kind: member_kind,
                                                                is_exported: is_pub_use,
                                                                is_builtin: false,
                                                                target_path: None,
                                                                target_range: Some(origin),
                                                            });
                                                        }
                                                    } else {
                                                        occurrences.push(SymbolOccurrence {
                                                            key: anchored,
                                                            name: field_name.clone(),
                                                            range: origin,
                                                            role: OccurrenceRole::UseImport,
                                                            kind: member_kind,
                                                            is_exported: true,
                                                            is_builtin: false,
                                                            target_path: target_path.clone(),
                                                            target_range: Some(target),
                                                        });
                                                    }
                                                }
                                                if let Some(local_sym) = local_sym_opt {
                                                    if !is_aliased {
                                                        index.sym_defs.insert(local_sym, target);
                                                        if rename_anchor != target {
                                                            index
                                                                .sym_rename_anchors
                                                                .insert(local_sym, rename_anchor);
                                                        }
                                                        index.sym_def_paths.insert(
                                                            local_sym,
                                                            target_path.clone().unwrap_or_else(
                                                                || index.self_path.clone(),
                                                            ),
                                                        );
                                                    } else if is_user_span(&fpat.span, user_source) {
                                                        index.sym_defs.insert(
                                                            local_sym,
                                                            span_to_text_range(&fpat.span),
                                                        );
                                                    }
                                                    index.sym_kinds.insert(local_sym, member_kind);
                                                    if let Some(ref d) = member_doc {
                                                        index.sym_docs.insert(local_sym, d.clone());
                                                    }
                                                    if let Some(&sub_mod) = index
                                                        .module_submodules
                                                        .get(&(mod_sym, field_name.clone()))
                                                    {
                                                        index
                                                            .module_aliases
                                                            .insert(local_sym, sub_mod);
                                                    }
                                                    // If this imported runtime symbol is a trait marker, also
                                                    // bring its trait def, rename anchor, & methods into local `DefIndex`.
                                                    if let Some((
                                                        ttarget,
                                                        tpath,
                                                        tdetail,
                                                        tdoc,
                                                        true,
                                                        _,
                                                    )) = index
                                                        .module_type_members
                                                        .get(&(mod_sym, field_name.clone()))
                                                        .cloned()
                                                    {
                                                        let bind_name = local_name_opt
                                                            .clone()
                                                            .unwrap_or_else(|| field_name.clone());
                                                        index.trait_defs.insert(
                                                            bind_name.clone(),
                                                            (
                                                                ttarget,
                                                                tpath.clone(),
                                                                tdetail,
                                                                tdoc,
                                                            ),
                                                        );
                                                        if !is_aliased {
                                                            let tr_anchor = index
                                                                .module_type_rename_anchors
                                                                .get(&(mod_sym, field_name.clone()))
                                                                .copied()
                                                                .unwrap_or(rename_anchor);
                                                            index.trait_rename_anchors.insert(
                                                                bind_name.clone(),
                                                                (tpath, tr_anchor, true),
                                                            );
                                                        } else if is_user_span(
                                                            &fpat.span,
                                                            user_source,
                                                        ) {
                                                            index.trait_rename_anchors.insert(
                                                                bind_name.clone(),
                                                                (
                                                                    None,
                                                                    span_to_text_range(&fpat.span),
                                                                    is_pub_use,
                                                                ),
                                                            );
                                                        }
                                                        if let Some(methods) = index
                                                            .module_trait_methods
                                                            .get(&(mod_sym, field_name.clone()))
                                                            .cloned()
                                                        {
                                                            for (mname, mrange, mpath) in methods {
                                                                index.trait_method_defs.insert(
                                                                    (bind_name.clone(), mname),
                                                                    (mrange, mpath),
                                                                );
                                                            }
                                                        }
                                                    }
                                                    if is_pub_use
                                                        && is_top_level
                                                        && is_user_span(&fpat.span, user_source)
                                                    {
                                                        let exp_name = local_name_opt
                                                            .unwrap_or_else(|| field_name.clone());
                                                        let sym_doc_kind = match member_kind {
                                                            SymbolKindTag::Function => {
                                                                DocumentSymbolKind::Function
                                                            }
                                                            SymbolKindTag::Module => {
                                                                DocumentSymbolKind::Module
                                                            }
                                                            SymbolKindTag::Trait => {
                                                                DocumentSymbolKind::Trait
                                                            }
                                                            SymbolKindTag::Type
                                                            | SymbolKindTag::Record => {
                                                                DocumentSymbolKind::Type
                                                            }
                                                            SymbolKindTag::Effect => {
                                                                DocumentSymbolKind::Effect
                                                            }
                                                            _ => DocumentSymbolKind::Variable,
                                                        };
                                                        let sel = span_to_text_range(&fpat.span);
                                                        active_symbols.push(DocumentSymbolInfo {
                                                            name: exp_name,
                                                            kind: sym_doc_kind,
                                                            detail: detail.or_else(|| {
                                                                schemes
                                                                    .get(&local_sym)
                                                                    .map(format_user_scheme)
                                                            }),
                                                            doc: member_doc,
                                                            range: span_to_text_range(&node.span),
                                                            selection_range: sel,
                                                            children: Vec::new(),
                                                            is_public: true,
                                                            exported_names: Vec::new(),
                                                        });
                                                    }
                                                }
                                            } else {
                                                collect_pattern_defs(
                                                    fpat,
                                                    false,
                                                    None,
                                                    user_source,
                                                    names,
                                                    index,
                                                    None,
                                                    occurrences,
                                                );
                                            }
                                        }
                                        continue;
                                    }
                                }
                                if let (Some(lhs_sym), Some(rhs_mod)) = (
                                    pattern_primary_sym(&pat.item),
                                    resolve_module_sym(rhs, index),
                                ) {
                                    index.module_aliases.insert(lhs_sym, rhs_mod);
                                    index.sym_kinds.insert(lhs_sym, SymbolKindTag::Module);
                                    if let Some(&target) = index.sym_defs.get(&rhs_mod) {
                                        index.sym_defs.insert(lhs_sym, target);
                                    }
                                    if let Some(tpath) = index.sym_def_paths.get(&rhs_mod).cloned() {
                                        index.sym_def_paths.insert(lhs_sym, tpath);
                                    }
                                }
                                collect_pattern_defs(
                                    pat,
                                    false,
                                    None,
                                    user_source,
                                    names,
                                    index,
                                    None,
                                    occurrences,
                                );
                                continue;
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
                            let sym_kind_tag = match &rhs.item {
                                SST::ScopedLambda(_) => SymbolKindTag::Function,
                                SST::ScopedModule(_) => SymbolKindTag::Module,
                                _ => {
                                    let is_fn_val = pattern_primary_sym(&pat.item)
                                        .and_then(|s| schemes.get(&s))
                                        .is_some_and(|sch| sch.to_string().contains("->"));
                                    if is_fn_val {
                                        SymbolKindTag::Function
                                    } else {
                                        SymbolKindTag::Value
                                    }
                                }
                            };

                            // Collect nested `mod { ... }` member symbols before emitting the parent.
                            if let SST::ScopedModule(sm) = &rhs.item {
                                let mod_sym = pattern_primary_sym(&pat.item);
                                nested_symbols.push(Vec::new());
                                work.push(DefWork::FinishScopedModule {
                                    node,
                                    pat,
                                    sm,
                                    is_top_level,
                                    owner_mod,
                                    kind,
                                    sym_kind_tag,
                                });
                                work.push(DefWork::Visit {
                                    node: &sm.body,
                                    is_top_level: true,
                                    owner_mod: mod_sym,
                                });
                            } else {
                                if is_top_level && is_user_span(&node.span, user_source) {
                                    let full_range = span_to_text_range(&node.span);
                                    let doc =
                                        index.doc_by_target_line.get(&full_range.start_line).cloned();
                                    let mut sink = SymbolSink {
                                        names,
                                        schemes,
                                        kind,
                                        sym_kind_tag,
                                        full_range,
                                        doc,
                                        owner_mod,
                                        is_exported_top: true,
                                        children: Vec::new(),
                                        out: active_symbols,
                                    };
                                    collect_pattern_defs(
                                        pat,
                                        false,
                                        None,
                                        user_source,
                                        names,
                                        index,
                                        Some(&mut sink),
                                        occurrences,
                                    );
                                } else {
                                    collect_pattern_defs(
                                        pat,
                                        false,
                                        None,
                                        user_source,
                                        names,
                                        index,
                                        None,
                                        occurrences,
                                    );
                                }
                                if matches!(base, Base::Assign(_, _)) {
                                    collect_recited_multi_head_occurrences(
                                        &node.span,
                                        pat,
                                        user_source,
                                        user_tokens,
                                        names,
                                        index,
                                        occurrences,
                                    );
                                }
                                work.push(DefWork::Visit {
                                    node: rhs,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                        }
                        Base::TypeUse(tu) => {
                            if is_user_span(&node.span, user_source) {
                                if let Some(mod_sym) = resolve_module_sym(&tu.0, index) {
                                    if is_user_span(&tu.0.span, user_source) {
                                        if let Some(&mod_target) = index.sym_defs.get(&mod_sym) {
                                            definitions.push(DefinitionLink {
                                                origin: span_to_text_range(&tu.0.span),
                                                target: mod_target,
                                                target_path: index
                                                    .sym_def_paths
                                                    .get(&mod_sym)
                                                    .cloned(),
                                            });
                                        }
                                    }
                                    let is_pub_use = node
                                        .span
                                        .source()
                                        .contents
                                        .get(node.span.start()..node.span.end())
                                        .is_some_and(|s| s.trim_start().starts_with("@pub"));
                                    for (exported_name, local_name) in &tu.1 {
                                        if let Some((
                                            target,
                                            target_path,
                                            detail,
                                            doc,
                                            is_trait,
                                            is_record,
                                        )) = index
                                            .module_type_members
                                            .get(&(mod_sym, exported_name.clone()))
                                            .cloned()
                                        {
                                            let (origin, alias_origin) = find_use_list_item_ranges(
                                                &node.span,
                                                exported_name,
                                                local_name,
                                            );
                                            let rename_anchor = index
                                                .module_type_rename_anchors
                                                .get(&(mod_sym, exported_name.clone()))
                                                .copied()
                                                .unwrap_or(target);
                                            definitions.push(DefinitionLink {
                                                origin,
                                                target,
                                                target_path: target_path.clone(),
                                            });
                                            hovers.push(HoverEntry {
                                                range: origin,
                                                contents: format_sig_hover(
                                                    exported_name,
                                                    &detail,
                                                    doc.as_deref(),
                                                ),
                                            });
                                            let kind_tag = if is_trait {
                                                SymbolKindTag::Trait
                                            } else if is_record {
                                                SymbolKindTag::Record
                                            } else {
                                                SymbolKindTag::Type
                                            };
                                            let anchored = index.anchored_key(
                                                target_path.as_deref(),
                                                rename_anchor,
                                                kind_tag,
                                            );
                                            let is_local_alias = local_name != exported_name;
                                            occurrences.push(SymbolOccurrence {
                                                key: anchored,
                                                name: exported_name.clone(),
                                                range: origin,
                                                role: if is_local_alias {
                                                    OccurrenceRole::UseImportSource
                                                } else {
                                                    OccurrenceRole::UseImport
                                                },
                                                kind: kind_tag,
                                                is_exported: true,
                                                is_builtin: false,
                                                target_path: target_path.clone(),
                                                target_range: Some(target),
                                            });
                                            if let Some(ar) = alias_origin {
                                                if is_local_alias {
                                                    definitions.push(DefinitionLink {
                                                        origin: ar,
                                                        target,
                                                        target_path: target_path.clone(),
                                                    });
                                                    hovers.push(HoverEntry {
                                                        range: ar,
                                                        contents: format_sig_hover(
                                                            local_name,
                                                            &detail,
                                                            doc.as_deref(),
                                                        ),
                                                    });
                                                    occurrences.push(SymbolOccurrence {
                                                        key: index.anchored_key(None, ar, kind_tag),
                                                        name: local_name.clone(),
                                                        range: ar,
                                                        role: OccurrenceRole::UseImportAlias,
                                                        kind: kind_tag,
                                                        is_exported: is_pub_use,
                                                        is_builtin: false,
                                                        target_path: None,
                                                        target_range: Some(ar),
                                                    });
                                                }
                                            }
                                            let local_anchor_entry = if is_local_alias {
                                                alias_origin.map(|ar| (None, ar, is_pub_use))
                                            } else {
                                                Some((target_path.clone(), rename_anchor, true))
                                            };
                                            if is_trait {
                                                index.trait_defs.insert(
                                                    local_name.clone(),
                                                    (
                                                        target,
                                                        target_path.clone(),
                                                        detail.clone(),
                                                        doc.clone(),
                                                    ),
                                                );
                                                if let Some(entry) = local_anchor_entry {
                                                    index
                                                        .trait_rename_anchors
                                                        .insert(local_name.clone(), entry);
                                                }
                                                if let Some(methods) = index
                                                    .module_trait_methods
                                                    .get(&(mod_sym, exported_name.clone()))
                                                    .cloned()
                                                {
                                                    for (mname, mrange, mpath) in methods {
                                                        index.trait_method_defs.insert(
                                                            (local_name.clone(), mname),
                                                            (mrange, mpath),
                                                        );
                                                    }
                                                }
                                            } else {
                                                index.type_defs.insert(
                                                    local_name.clone(),
                                                    (
                                                        target,
                                                        target_path.clone(),
                                                        detail.clone(),
                                                        doc.clone(),
                                                        is_record,
                                                    ),
                                                );
                                                if let Some(entry) = local_anchor_entry {
                                                    index
                                                        .type_rename_anchors
                                                        .insert(local_name.clone(), entry);
                                                }
                                                if let Some(ctors) = index
                                                    .module_ctors
                                                    .get(&(mod_sym, exported_name.clone()))
                                                    .cloned()
                                                {
                                                    for (cname, centry) in ctors {
                                                        index.ctor_defs.insert(cname, centry);
                                                    }
                                                }
                                            }
                                            if is_pub_use && is_top_level {
                                                active_symbols.push(DocumentSymbolInfo {
                                                    name: local_name.clone(),
                                                    kind: if is_trait {
                                                        DocumentSymbolKind::Trait
                                                    } else {
                                                        DocumentSymbolKind::Type
                                                    },
                                                    detail: Some(detail),
                                                    doc,
                                                    range: span_to_text_range(&node.span),
                                                    selection_range: alias_origin.unwrap_or(origin),
                                                    children: Vec::new(),
                                                    is_public: true,
                                                    exported_names: Vec::new(),
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        Base::MutAssign(_, rhs) => {
                            work.push(DefWork::Visit {
                                node: rhs,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Effect(sym, name) => {
                            if is_top_level
                                && owner_mod.is_none()
                                && !is_user_span(&node.span, user_source)
                                && is_std_source_path(&node.span.source().path_display())
                            {
                                index.std_top_level_syms.insert(*sym);
                            }
                            if is_user_span(&node.span, user_source) {
                                let range = span_to_text_range(&node.span);
                                let sel = find_ident_subrange(&node.span, name);
                                let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                                index.sym_defs.entry(*sym).or_insert(sel);
                                index.sym_kinds.insert(*sym, SymbolKindTag::Effect);
                                let is_exp = is_top_level
                                    && (owner_mod.is_some()
                                        || !index.root_has_pub
                                        || (index.root_pub_locals.contains(name)
                                            && !index.root_pub_aliased_only_locals.contains(name)));
                                if is_exp {
                                    index.sym_is_exported.insert(*sym);
                                }
                                if is_top_level && owner_mod.is_none() {
                                    index.top_level_syms.entry(name.clone()).or_insert(*sym);
                                }
                                if let Some(ref d) = doc {
                                    index.sym_docs.entry(*sym).or_insert_with(|| d.clone());
                                }
                                let detail = schemes.get(sym).map(format_user_scheme);
                                if let Some(mod_sym) = owner_mod {
                                    index.module_members.insert(
                                        (mod_sym, name.clone()),
                                        (sel, detail.clone(), doc.clone()),
                                    );
                                    index
                                        .module_member_kinds
                                        .insert((mod_sym, name.clone()), SymbolKindTag::Effect);
                                }
                                let key = index.key_for_sym(*sym, SymbolKindTag::Effect);
                                occurrences.push(SymbolOccurrence {
                                    key,
                                    name: name.clone(),
                                    range: sel,
                                    role: OccurrenceRole::Declaration,
                                    kind: SymbolKindTag::Effect,
                                    is_exported: is_exp,
                                    is_builtin: false,
                                    target_path: None,
                                    target_range: Some(sel),
                                });
                                if is_top_level {
                                    active_symbols.push(DocumentSymbolInfo {
                                        name: name.clone(),
                                        kind: DocumentSymbolKind::Effect,
                                        detail,
                                        doc,
                                        range,
                                        selection_range: sel,
                                        children: Vec::new(),
                                        is_public: true,
                                        exported_names: Vec::new(),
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
                                    index.module_members.insert(
                                        (mod_sym, name.clone()),
                                        (sel, detail.clone(), doc.clone()),
                                    );
                                    index
                                        .module_member_kinds
                                        .insert((mod_sym, name.clone()), SymbolKindTag::Effect);
                                }
                                let is_exp = is_top_level
                                    && (owner_mod.is_some()
                                        || !index.root_has_pub
                                        || (index.root_pub_locals.contains(name)
                                            && !index.root_pub_aliased_only_locals.contains(name)));
                                let key = index.anchored_key(None, sel, SymbolKindTag::Effect);
                                occurrences.push(SymbolOccurrence {
                                    key,
                                    name: name.clone(),
                                    range: sel,
                                    role: OccurrenceRole::Declaration,
                                    kind: SymbolKindTag::Effect,
                                    is_exported: is_exp,
                                    is_builtin: false,
                                    target_path: None,
                                    target_range: Some(sel),
                                });
                                if is_top_level {
                                    active_symbols.push(DocumentSymbolInfo {
                                        name: name.clone(),
                                        kind: DocumentSymbolKind::Effect,
                                        detail,
                                        doc,
                                        range,
                                        selection_range: sel,
                                        children: Vec::new(),
                                        is_public: true,
                                        exported_names: Vec::new(),
                                    });
                                }
                            }
                        }
                        Base::TypeDecl(td) => {
                            if is_user_span(&node.span, user_source) {
                                let range = span_to_text_range(&node.span);
                                let sel = find_ident_subrange(&node.span, &td.name);
                                let doc = index.doc_by_target_line.get(&range.start_line).cloned();
                                let is_record = matches!(td.body, TypeDeclBody::Record { .. });
                                let detail = if td.is_opaque {
                                    format_opaque_type_header(
                                        &node.span,
                                        &td.name,
                                        td.params.len(),
                                        is_record,
                                    )
                                } else {
                                    let snippet = compact_source_snippet(&node.span, 140);
                                    if snippet.is_empty() {
                                        format!(
                                            "{} {}",
                                            if is_record { "record" } else { "type" },
                                            td.name
                                        )
                                    } else {
                                        snippet
                                    }
                                };
                                let kind_tag = if is_record {
                                    SymbolKindTag::Record
                                } else {
                                    SymbolKindTag::Type
                                };
                                index.type_defs.entry(td.name.clone()).or_insert((
                                    sel,
                                    None,
                                    detail.clone(),
                                    doc.clone(),
                                    is_record,
                                ));
                                if let TypeDeclBody::Adt(variants) = &td.body {
                                    let mut ctors = Vec::with_capacity(variants.len());
                                    for v in variants {
                                        let crange = find_ident_subrange(&v.span, &v.name);
                                        let centry = (crange, None, detail.clone(), doc.clone());
                                        index
                                            .ctor_defs
                                            .entry(v.name.clone())
                                            .or_insert_with(|| centry.clone());
                                        occurrences.push(SymbolOccurrence {
                                            key: index.anchored_key(
                                                None,
                                                crange,
                                                SymbolKindTag::Constructor,
                                            ),
                                            name: v.name.clone(),
                                            range: crange,
                                            role: OccurrenceRole::Declaration,
                                            kind: SymbolKindTag::Constructor,
                                            is_exported: is_top_level && !td.is_opaque,
                                            is_builtin: false,
                                            target_path: None,
                                            target_range: Some(crange),
                                        });
                                        ctors.push((v.name.clone(), centry));
                                    }
                                    if let Some(mod_sym) = owner_mod {
                                        if !td.is_opaque {
                                            index
                                                .module_ctors
                                                .insert((mod_sym, td.name.clone()), ctors);
                                        }
                                    }
                                }
                                if let Some(mod_sym) = owner_mod {
                                    index.module_members.insert(
                                        (mod_sym, td.name.clone()),
                                        (sel, Some(detail.clone()), doc.clone()),
                                    );
                                    index
                                        .module_member_kinds
                                        .insert((mod_sym, td.name.clone()), kind_tag);
                                    index.module_type_members.insert(
                                        (mod_sym, td.name.clone()),
                                        (sel, None, detail.clone(), doc.clone(), false, is_record),
                                    );
                                }
                                let is_exp = is_top_level
                                    && owner_mod.is_none()
                                    && (!index.root_has_pub
                                        || (index.root_pub_locals.contains(&td.name)
                                            && !index
                                                .root_pub_aliased_only_locals
                                                .contains(&td.name)));
                                occurrences.push(SymbolOccurrence {
                                    key: index.anchored_key(None, sel, kind_tag),
                                    name: td.name.clone(),
                                    range: sel,
                                    role: OccurrenceRole::Declaration,
                                    kind: kind_tag,
                                    is_exported: is_exp,
                                    is_builtin: false,
                                    target_path: None,
                                    target_range: Some(sel),
                                });
                                if is_top_level {
                                    active_symbols.push(DocumentSymbolInfo {
                                        name: td.name.clone(),
                                        kind: DocumentSymbolKind::Type,
                                        detail: Some(detail),
                                        doc,
                                        range,
                                        selection_range: sel,
                                        children: Vec::new(),
                                        is_public: true,
                                        exported_names: Vec::new(),
                                    });
                                }
                            }
                            match &td.body {
                                TypeDeclBody::Contract { predicate, .. } => {
                                    work.push(DefWork::Visit {
                                        node: predicate,
                                        is_top_level: false,
                                        owner_mod: None,
                                    });
                                }
                                TypeDeclBody::Record {
                                    defaults,
                                    contract,
                                    ..
                                } => {
                                    if let Some(c) = contract {
                                        work.push(DefWork::Visit {
                                            node: &c.predicate,
                                            is_top_level: false,
                                            owner_mod: None,
                                        });
                                    }
                                    for (_, def_expr) in defaults.iter().rev() {
                                        work.push(DefWork::Visit {
                                            node: def_expr,
                                            is_top_level: false,
                                            owner_mod: None,
                                        });
                                    }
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
                                        .join(", ");
                                    if let Some((_, eff_name)) = &tr.effect_param {
                                        format!(
                                            "trait {}[{}] can {}",
                                            tr.name, params_str, eff_name
                                        )
                                    } else {
                                        format!("trait {}[{}]", tr.name, params_str)
                                    }
                                } else {
                                    snippet
                                };
                                let is_exp = is_top_level
                                    && (owner_mod.is_some()
                                        || !index.root_has_pub
                                        || (index.root_pub_locals.contains(&tr.name)
                                            && !index
                                                .root_pub_aliased_only_locals
                                                .contains(&tr.name)));
                                let mut method_children = Vec::new();
                                let mut mod_methods = Vec::new();
                                for m in &tr.methods {
                                    if is_user_span(&m.sym.span, user_source) {
                                        let mrange = span_to_text_range(&m.sym.span);
                                        let mdoc =
                                            index.doc_by_target_line.get(&mrange.start_line).cloned();
                                        index.sym_defs.entry(m.sym.item).or_insert(mrange);
                                        index
                                            .sym_kinds
                                            .insert(m.sym.item, SymbolKindTag::Function);
                                        // Always anchor trait methods so `impl` methods and
                                        // call sites share the exact same SymbolTargetKey.
                                        index.sym_is_exported.insert(m.sym.item);
                                        if is_top_level && owner_mod.is_none() {
                                            index
                                                .top_level_syms
                                                .entry(m.name.clone())
                                                .or_insert(m.sym.item);
                                        }
                                        if let Some(ref d) = mdoc {
                                            index
                                                .sym_docs
                                                .entry(m.sym.item)
                                                .or_insert_with(|| d.clone());
                                        }
                                        index
                                            .trait_method_defs
                                            .insert((tr.name.clone(), m.name.clone()), (mrange, None));
                                        mod_methods.push((m.name.clone(), mrange, None));
                                        let mdetail = schemes
                                            .get(&m.sym.item)
                                            .map(|s| s.to_string())
                                            .or_else(|| {
                                                Some(compact_source_snippet(&m.ty.span, 100))
                                            });
                                        if let Some(mod_sym) = owner_mod {
                                            index.module_members.insert(
                                                (mod_sym, m.name.clone()),
                                                (mrange, mdetail.clone(), mdoc.clone()),
                                            );
                                            index.module_member_kinds.insert(
                                                (mod_sym, m.name.clone()),
                                                SymbolKindTag::Function,
                                            );
                                        }
                                        occurrences.push(SymbolOccurrence {
                                            key: index
                                                .key_for_sym(m.sym.item, SymbolKindTag::Function),
                                            name: m.name.clone(),
                                            range: mrange,
                                            role: OccurrenceRole::Declaration,
                                            kind: SymbolKindTag::Function,
                                            is_exported: is_exp,
                                            is_builtin: false,
                                            target_path: None,
                                            target_range: Some(mrange),
                                        });
                                        method_children.push(DocumentSymbolInfo {
                                            name: m.name.clone(),
                                            kind: DocumentSymbolKind::Function,
                                            detail: mdetail,
                                            doc: mdoc,
                                            range: mrange,
                                            selection_range: mrange,
                                            children: Vec::new(),
                                            is_public: true,
                                            exported_names: Vec::new(),
                                        });
                                    }
                                }
                                index.trait_defs.entry(tr.name.clone()).or_insert((
                                    sel,
                                    None,
                                    detail.clone(),
                                    doc.clone(),
                                ));
                                if let Some(mod_sym) = owner_mod {
                                    index.module_members.insert(
                                        (mod_sym, tr.name.clone()),
                                        (sel, Some(detail.clone()), doc.clone()),
                                    );
                                    index
                                        .module_member_kinds
                                        .insert((mod_sym, tr.name.clone()), SymbolKindTag::Trait);
                                    index.module_type_members.insert(
                                        (mod_sym, tr.name.clone()),
                                        (sel, None, detail.clone(), doc.clone(), true, false),
                                    );
                                    index
                                        .module_trait_methods
                                        .insert((mod_sym, tr.name.clone()), mod_methods);
                                }
                                occurrences.push(SymbolOccurrence {
                                    key: index.anchored_key(None, sel, SymbolKindTag::Trait),
                                    name: tr.name.clone(),
                                    range: sel,
                                    role: OccurrenceRole::Declaration,
                                    kind: SymbolKindTag::Trait,
                                    is_exported: is_exp,
                                    is_builtin: false,
                                    target_path: None,
                                    target_range: Some(sel),
                                });
                                if is_top_level {
                                    active_symbols.push(DocumentSymbolInfo {
                                        name: tr.name.clone(),
                                        kind: DocumentSymbolKind::Trait,
                                        detail: Some(detail),
                                        doc,
                                        range,
                                        selection_range: sel,
                                        children: method_children,
                                        is_public: true,
                                        exported_names: Vec::new(),
                                    });
                                }
                            }
                        }
                        Base::Impl(imp) => {
                            for (_, _, body) in imp.methods.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: body,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                        }
                        Base::Tuple(xs) | Base::List(xs) => {
                            for x in xs.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: x,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                        }
                        Base::Record(fs)
                        | Base::NominalRecord(_, fs)
                        | Base::NominalRecordDefaults(_, fs) => {
                            for (_, v) in fs.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: v,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                        }
                        Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                            for (_, v) in fs.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: v,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                            work.push(DefWork::Visit {
                                node: b,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Field(r, _)
                        | Base::UnaryOp(_, r)
                        | Base::Module(r, _)
                        | Base::Raise(r)
                        | Base::Warn(r)
                        | Base::Defer(r)
                        | Base::TypeAscribe(r, _) => {
                            work.push(DefWork::Visit {
                                node: r,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::BinOp(_, l, r) | Base::Call(l, r) => {
                            work.push(DefWork::Visit {
                                node: r,
                                is_top_level: false,
                                owner_mod: None,
                            });
                            work.push(DefWork::Visit {
                                node: l,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::If(c, t, e) => {
                            work.push(DefWork::Visit {
                                node: e,
                                is_top_level: false,
                                owner_mod: None,
                            });
                            work.push(DefWork::Visit {
                                node: t,
                                is_top_level: false,
                                owner_mod: None,
                            });
                            work.push(DefWork::Visit {
                                node: c,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Match(s, arms) => {
                            for arm in arms.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: &arm.body,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                                if let Some(g) = &arm.guard {
                                    work.push(DefWork::Visit {
                                        node: g,
                                        is_top_level: false,
                                        owner_mod: None,
                                    });
                                }
                                work.push(DefWork::PatDefs {
                                    pat: &arm.pattern,
                                    is_param: false,
                                });
                            }
                            work.push(DefWork::Visit {
                                node: s,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Handle { body, arms, .. } => {
                            for arm in arms.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: &arm.body,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                                if let Some(g) = &arm.guard {
                                    work.push(DefWork::Visit {
                                        node: g,
                                        is_top_level: false,
                                        owner_mod: None,
                                    });
                                }
                            }
                            work.push(DefWork::Visit {
                                node: body,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Restart { body, arms } => {
                            for arm in arms.iter().rev() {
                                work.push(DefWork::Visit {
                                    node: &arm.body,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                            work.push(DefWork::Visit {
                                node: body,
                                is_top_level: false,
                                owner_mod: None,
                            });
                        }
                        Base::Pub(items) => {
                            if is_user_span(&node.span, user_source) {
                                let public_items: Vec<_> = items
                                    .iter()
                                    .filter(|(_, exp)| !exp.item.ends_with("#mh"))
                                    .cloned()
                                    .collect();
                                if !public_items.is_empty() {
                                    index.pub_decls.push((owner_mod, public_items));
                                }
                            }
                        }
                        Base::Lit(_)
                        | Base::Wildcard
                        | Base::Symbol(_)
                        | Base::Builtin(_)
                        | Base::Label(_, _)
                        | Base::Use(_) => {}
                    },
                    SST::ScopedLambda(sl) => {
                        collect_pattern_defs(
                            &sl.arg,
                            true,
                            None,
                            user_source,
                            names,
                            index,
                            None,
                            occurrences,
                        );
                        work.push(DefWork::Visit {
                            node: &sl.body,
                            is_top_level: false,
                            owner_mod: None,
                        });
                    }
                    SST::ScopedModule(sm) => {
                        work.push(DefWork::Visit {
                            node: &sm.body,
                            is_top_level: false,
                            owner_mod: None,
                        });
                    }
                    SST::ScopedHandle(sh) => {
                        if let Some(cap_sym) = sh.cap_sym {
                            if is_user_span(&node.span, user_source) {
                                let cap_name = names.get(&cap_sym).map(String::as_str).unwrap_or("");
                                if !cap_name.is_empty() {
                                    if let Some(range) = find_handle_cap_range(&node.span, cap_name) {
                                        index.sym_defs.entry(cap_sym).or_insert(range);
                                        index
                                            .sym_kinds
                                            .entry(cap_sym)
                                            .or_insert(SymbolKindTag::Parameter);
                                        occurrences.push(SymbolOccurrence {
                                            key: SymbolTargetKey::Local(cap_sym.0),
                                            name: cap_name.to_string(),
                                            range,
                                            role: OccurrenceRole::Declaration,
                                            kind: SymbolKindTag::Parameter,
                                            is_exported: false,
                                            is_builtin: false,
                                            target_path: None,
                                            target_range: Some(range),
                                        });
                                    }
                                }
                            }
                        }
                        for arm in sh.arms.iter().rev() {
                            work.push(DefWork::Visit {
                                node: &arm.body,
                                is_top_level: false,
                                owner_mod: None,
                            });
                            if let Some(g) = &arm.guard {
                                work.push(DefWork::Visit {
                                    node: g,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                            work.push(DefWork::PatDefs {
                                pat: &arm.pattern,
                                is_param: true,
                            });
                            if let HandleArmMatch::Effect(eff_expr) = &arm.matcher {
                                work.push(DefWork::Visit {
                                    node: eff_expr,
                                    is_top_level: false,
                                    owner_mod: None,
                                });
                            }
                        }
                        work.push(DefWork::Visit {
                            node: &sh.body,
                            is_top_level: false,
                            owner_mod: None,
                        });
                    }
                    SST::ScopedRestart(sr) => {
                        for arm in sr.arms.iter().rev() {
                            work.push(DefWork::Visit {
                                node: &arm.body,
                                is_top_level: false,
                                owner_mod: None,
                            });
                            work.push(DefWork::PatDefs {
                                pat: &arm.pattern,
                                is_param: true,
                            });
                        }
                        work.push(DefWork::Visit {
                            node: &sr.body,
                            is_top_level: false,
                            owner_mod: None,
                        });
                    }
                    SST::ScopedDefer(sd) => {
                        work.push(DefWork::Visit {
                            node: &sd.body,
                            is_top_level: false,
                            owner_mod: None,
                        });
                    }
                }
            }
        }
    }
}

/// Resolves `@pub { local [as exported] }` entries recorded during
/// [`collect_defs_and_symbols`], attaching go-to-definition links and
/// rename occurrences to each `@pub` entry.
pub(super) fn collect_pub_decl_refs(
    user_source: &Arc<Source>,
    _names: &HashMap<UniqueSymbol, String>,
    macro_def_map: &HashMap<String, (TextRange, Option<String>, Option<String>)>,
    index: &DefIndex,
    definitions: &mut Vec<DefinitionLink>,
    occurrences: &mut Vec<SymbolOccurrence>,
) {
    for (owner_mod, items) in &index.pub_decls {
        for (local_spanned, export_spanned) in items {
            if !is_user_span(&local_spanned.span, user_source) {
                continue;
            }
            let local_name = &local_spanned.item;
            let origin = span_to_text_range(&local_spanned.span);
            let is_aliased = local_spanned.span != export_spanned.span;

            let resolved: Option<(TextRange, Option<String>, SymbolKindTag, SymbolTargetKey)> =
                if let Some(mod_sym) = owner_mod {
                    if let Some((target, _, _)) =
                        index.module_members.get(&(*mod_sym, local_name.clone()))
                    {
                        let kind = index
                            .module_member_kinds
                            .get(&(*mod_sym, local_name.clone()))
                            .copied()
                            .unwrap_or(SymbolKindTag::Value);
                        let tpath = index
                            .module_member_paths
                            .get(&(*mod_sym, local_name.clone()))
                            .cloned();
                        let key = index.anchored_key(tpath.as_deref(), *target, kind);
                        Some((*target, tpath, kind, key))
                    } else if let Some((target, tpath, _, _, is_trait, is_rec)) =
                        index.module_type_members.get(&(*mod_sym, local_name.clone()))
                    {
                        let kind = if *is_trait {
                            SymbolKindTag::Trait
                        } else if *is_rec {
                            SymbolKindTag::Record
                        } else {
                            SymbolKindTag::Type
                        };
                        let key = index.anchored_key(tpath.as_deref(), *target, kind);
                        Some((*target, tpath.clone(), kind, key))
                    } else {
                        None
                    }
                } else if let Some(&sym) = index.top_level_syms.get(local_name) {
                    index.sym_defs.get(&sym).map(|&target| {
                        let kind = index
                            .sym_kinds
                            .get(&sym)
                            .copied()
                            .unwrap_or(SymbolKindTag::Value);
                        let tpath = index.sym_def_paths.get(&sym).cloned();
                        let key = index.key_for_sym(sym, kind);
                        (target, tpath, kind, key)
                    })
                } else if let Some((target, tpath, _, _, is_rec)) = index.type_defs.get(local_name)
                {
                    let kind = if *is_rec {
                        SymbolKindTag::Record
                    } else {
                        SymbolKindTag::Type
                    };
                    let (key, _) =
                        index.type_rename_key(local_name, tpath.as_deref(), *target, kind);
                    Some((*target, tpath.clone(), kind, key))
                } else if let Some((target, tpath, _, _)) = index.trait_defs.get(local_name) {
                    let (key, _) =
                        index.trait_rename_key(local_name, tpath.as_deref(), *target);
                    Some((*target, tpath.clone(), SymbolKindTag::Trait, key))
                } else if let Some((target, tpath, _)) = macro_def_map.get(local_name) {
                    let key = index.anchored_key(tpath.as_deref(), *target, SymbolKindTag::Macro);
                    Some((*target, tpath.clone(), SymbolKindTag::Macro, key))
                } else {
                    None
                };

            if let Some((target, target_path, kind, key)) = resolved {
                definitions.push(DefinitionLink {
                    origin,
                    target,
                    target_path: target_path.clone(),
                });
                occurrences.push(SymbolOccurrence {
                    key,
                    name: local_name.clone(),
                    range: origin,
                    role: if is_aliased {
                        OccurrenceRole::Reference
                    } else {
                        OccurrenceRole::UseImport
                    },
                    kind,
                    is_exported: !is_aliased,
                    is_builtin: false,
                    target_path: target_path.clone(),
                    target_range: Some(target),
                });
                // For aliased `@pub { local as exported }`, anchor the public
                // exported alias directly on `export_spanned.span` so renaming
                // the exported name from consumers updates the alias cleanly
                // without corrupting the private local binding (and vice versa).
                if is_aliased && is_user_span(&export_spanned.span, user_source) {
                    let exp_range = span_to_text_range(&export_spanned.span);
                    let exp_key = index.anchored_key(None, exp_range, kind);
                    definitions.push(DefinitionLink {
                        origin: exp_range,
                        target,
                        target_path,
                    });
                    occurrences.push(SymbolOccurrence {
                        key: exp_key,
                        name: export_spanned.item.clone(),
                        range: exp_range,
                        role: OccurrenceRole::Declaration,
                        kind,
                        is_exported: true,
                        is_builtin: false,
                        target_path: None,
                        target_range: Some(exp_range),
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        compiler::{Lexer, Reader},
        inspect::analyze_document,
    };

    #[test]
    fn extract_raw_macro_symbols_skips_private_dunder_macros() {
        let src = Source::source(
            r#";;; Private helper macro that must stay hidden.
macro __private-helper = [n] -> quote do Lit $n end

;;; Public macro visible in docs and completions.
macro public-const = [] -> __private-helper 42

res = public-const
"#,
        );
        let (_, docs) = partition_doc_comments(&src.contents);
        let toks = Lexer::lex(Arc::clone(&src)).expect("source should lex");
        let tree = Reader::read(toks).expect("tokens should read");

        let (symbols, defs) = extract_raw_macro_symbols(&tree, &src, &docs);
        let sym_names: Vec<&str> = symbols.iter().map(|s| s.name.as_str()).collect();
        let def_names: Vec<&str> = defs.iter().map(|(n, _, _)| n.as_str()).collect();
        assert_eq!(sym_names, vec!["public-const"]);
        assert_eq!(def_names, vec!["public-const"]);

        let analysis = analyze_document(src);
        assert!(
            analysis.symbols.iter().any(|s| s.name == "public-const"),
            "public macro should remain present in document symbols"
        );
        assert!(
            !analysis.symbols.iter().any(|s| s.name == "__private-helper"),
            "private __* macro must not appear in document symbols"
        );
        assert!(
            analysis.completions.iter().any(|c| c.label == "public-const"),
            "public macro should remain present in completions"
        );
        assert!(
            !analysis
                .completions
                .iter()
                .any(|c| c.label == "__private-helper"),
            "private __* macro must not appear in completions"
        );
    }
}
