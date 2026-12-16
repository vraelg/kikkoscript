use crate::{
    common::{span::Span, Module, Source, Spanned},
    compat::*,
    compiler::{Desugarer, Hoister},
    construct::{
        symbol::UniqueSymbol,
        tree::{Base, HandleArmMatch, Pattern, TypeDeclBody, SST},
    },
    prelude::{build_module_ast_with_options, is_std_source_path},
};

use super::{
    is_user_span, span_to_text_range,
    symbols::{find_ident_subrange, pattern_intersects_sym_set},
    DiagnosticInfo, TextRange,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum LintScope {
    /// Top-level statements in a script/REPL file without `@pub`.
    TopScript,
    /// Top-level statements in a file containing `@pub` directives.
    TopPubModule,
    /// Top-level statements inside a `@pub`-encapsulated `ScopedModule`.
    PubModBody,
    /// Top-level statements inside an open inline `mod do ... end`.
    OpenModBody,
    /// Local lexical scope (function body, `do ... end`, arm body, `impl`, `defer`).
    Local,
}

struct CandidateBinding {
    sym: UniqueSymbol,
    name: String,
    file: String,
    range: TextRange,
    is_record_punning: bool,
}


fn should_skip_lint_name(name: &str) -> bool {
    name.is_empty() || name.starts_with('_') || name.contains('#')
}

fn is_ident_boundary_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '-'
}

fn find_cap_ident_subrange(span: &Span, ident: &str) -> TextRange {
    let contents = &span.source().contents;
    let start = span.start().min(contents.len());
    let end = span.end().min(contents.len());
    if let Some(slice) = contents.get(start..end) {
        for kw in ["on-raise", "on-warn", "on-effect", "handler", "with"] {
            let mut search_from = 0usize;
            while let Some(pos) = slice[search_from..].find(kw) {
                let kw_abs = search_from + pos;
                let before_ok = kw_abs == 0
                    || !slice[..kw_abs]
                        .chars()
                        .next_back()
                        .is_some_and(is_ident_boundary_char);
                let after_kw = kw_abs + kw.len();
                let rest = &slice[after_kw..];
                let ws_len = rest
                    .bytes()
                    .take_while(|b| *b == b' ' || *b == b'\t')
                    .count();
                if before_ok && ws_len > 0 {
                    let candidate_start = after_kw + ws_len;
                    let after_ws = &slice[candidate_start..];
                    if after_ws.starts_with(ident) {
                        let after_ident = &after_ws[ident.len()..];
                        let after_ok = !after_ident
                            .chars()
                            .next()
                            .is_some_and(is_ident_boundary_char);
                        if after_ok {
                            let sub =
                                Span::new(span.source(), start + candidate_start, ident.len());
                            return span_to_text_range(&sub);
                        }
                    }
                }
                search_from = after_kw;
            }
        }
    }
    find_ident_subrange(span, ident)
}

fn collect_used_symbols(node: &Spanned<SST>, used: &mut HashSet<UniqueSymbol>) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Symbol(sym) => {
                used.insert(*sym);
            }
            Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_used_symbols(x, used);
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_used_symbols(v, used);
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_used_symbols(b, used);
                for (_, v) in fs {
                    collect_used_symbols(v, used);
                }
            }
            Base::Assign(_, rhs)
            | Base::DeclareMut(_, rhs)
            | Base::MutAssign(_, rhs)
            | Base::Field(rhs, _)
            | Base::UnaryOp(_, rhs)
            | Base::Module(rhs, _)
            | Base::Raise(rhs)
            | Base::Warn(rhs)
            | Base::Defer(rhs)
            | Base::TypeAscribe(rhs, _) => {
                collect_used_symbols(rhs, used);
            }
            Base::TypeUse(tu) => {
                collect_used_symbols(&tu.0, used);
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_used_symbols(l, used);
                collect_used_symbols(r, used);
            }
            Base::If(c, t, e) => {
                collect_used_symbols(c, used);
                collect_used_symbols(t, used);
                collect_used_symbols(e, used);
            }
            Base::Match(s, arms) => {
                collect_used_symbols(s, used);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        collect_used_symbols(g, used);
                    }
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_used_symbols(body, used);
                for arm in arms {
                    if let crate::construct::tree::HandleArmKind::Effect(eff) = &arm.kind {
                        collect_used_symbols(eff, used);
                    }
                    if let Some(g) = &arm.guard {
                        collect_used_symbols(g, used);
                    }
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::Restart { body, arms } => {
                collect_used_symbols(body, used);
                for arm in arms {
                    collect_used_symbols(&arm.body, used);
                }
            }
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    collect_used_symbols(predicate, used);
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_used_symbols(&c.predicate, used);
                }
                _ => {}
            },
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_used_symbols(body, used);
                }
            }
            Base::Wildcard
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_) => {}
        },
        SST::ScopedLambda(sl) => {
            collect_used_symbols(&sl.body, used);
        }
        SST::ScopedModule(sm) => {
            for (_, sym) in &sm.exports {
                used.insert(*sym);
            }
            collect_used_symbols(&sm.body, used);
        }
        SST::ScopedHandle(sh) => {
            collect_used_symbols(&sh.body, used);
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_used_symbols(eff, used);
                }
                if let Some(g) = &arm.guard {
                    collect_used_symbols(g, used);
                }
                collect_used_symbols(&arm.body, used);
            }
        }
        SST::ScopedRestart(sr) => {
            collect_used_symbols(&sr.body, used);
            for arm in &sr.arms {
                collect_used_symbols(&arm.body, used);
            }
        }
        SST::ScopedDefer(sd) => {
            collect_used_symbols(&sd.body, used);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_pattern_candidates(
    pat: &Spanned<Pattern<UniqueSymbol>>,
    in_nominal_record_field: Option<&str>,
    skip_capitalized: bool,
    skip_names: Option<&HashSet<String>>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    match &pat.item {
        Pattern::Symbol(sym) => {
            if !source_filter(&pat.span) {
                return;
            }
            let Some(name) = names.get(sym) else {
                return;
            };
            if should_skip_lint_name(name) {
                return;
            }
            if skip_capitalized && name.chars().next().is_some_and(|c| c.is_uppercase()) {
                return;
            }
            if skip_names.is_some_and(|s| s.contains(name)) {
                return;
            }
            let is_record_punning = in_nominal_record_field == Some(name.as_str());
            out.push(CandidateBinding {
                sym: *sym,
                name: name.clone(),
                file: pat.span.source().path_display(),
                range: span_to_text_range(&pat.span),
                is_record_punning,
            });
        }
        Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
            record_pattern_candidates(
                inner,
                None,
                skip_capitalized,
                skip_names,
                source_filter,
                names,
                out,
            );
        }
        Pattern::As(alias, inner) => {
            if source_filter(&alias.span) {
                if let Some(name) = names.get(&alias.item) {
                    if !should_skip_lint_name(name)
                        && !(skip_capitalized
                            && name.chars().next().is_some_and(|c| c.is_uppercase()))
                        && !skip_names.is_some_and(|s| s.contains(name))
                    {
                        out.push(CandidateBinding {
                            sym: alias.item,
                            name: name.clone(),
                            file: alias.span.source().path_display(),
                            range: span_to_text_range(&alias.span),
                            is_record_punning: false,
                        });
                    }
                }
            }
            record_pattern_candidates(
                inner,
                None,
                skip_capitalized,
                skip_names,
                source_filter,
                names,
                out,
            );
        }
        Pattern::Tuple(items) => {
            for item in items {
                record_pattern_candidates(
                    item,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::List { head, rest } => {
            for item in head {
                record_pattern_candidates(
                    item,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
            if let Some(r) = rest {
                record_pattern_candidates(
                    r,
                    None,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::Record {
            name: rec_name,
            fields,
        } => {
            for (fname, fpat) in fields {
                let pun_field = if rec_name.is_some() {
                    Some(fname.as_str())
                } else {
                    None
                };
                record_pattern_candidates(
                    fpat,
                    pun_field,
                    skip_capitalized,
                    skip_names,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn is_wildcard_use_pattern(pat: &Spanned<Pattern<UniqueSymbol>>, stmt_span: &Span) -> bool {
    if let Pattern::Record {
        name: None, fields, ..
    } = &pat.item
    {
        !fields.is_empty() && fields.iter().all(|(_, fpat)| fpat.span == *stmt_span)
    } else {
        false
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_candidate_bindings(
    node: &Spanned<SST>,
    scope_mode: LintScope,
    is_root_block: bool,
    doc_pub_locals: &HashSet<String>,
    use_import_syms: &HashSet<UniqueSymbol>,
    pub_use_import_syms: &HashSet<UniqueSymbol>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    match &node.item {
        SST::Base(base) => match base {
            Base::Block(stmts) => {
                let is_use_block = stmts.len() == 2
                    && matches!(stmts[1].item, SST::Base(Base::TypeUse(_)));
                let child_scope = if is_root_block || is_use_block {
                    scope_mode
                } else {
                    LintScope::Local
                };
                for stmt in stmts {
                    collect_candidate_bindings(
                        stmt,
                        child_scope,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                // Walk RHS first (scoped modules establish their own top-level scope).
                collect_candidate_bindings(
                    rhs,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );

                if pattern_intersects_sym_set(&pat.item, pub_use_import_syms) {
                    return;
                }
                let is_use = pattern_intersects_sym_set(&pat.item, use_import_syms);
                if is_use && is_wildcard_use_pattern(pat, &node.span) {
                    return;
                }

                match scope_mode {
                    LintScope::TopScript | LintScope::OpenModBody => {}
                    LintScope::TopPubModule => {
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            Some(doc_pub_locals),
                            source_filter,
                            names,
                            out,
                        );
                    }
                    LintScope::PubModBody | LintScope::Local => {
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            None,
                            source_filter,
                            names,
                            out,
                        );
                    }
                }
            }
            Base::MutAssign(_, rhs)
            | Base::Field(rhs, _)
            | Base::UnaryOp(_, rhs)
            | Base::Module(rhs, _)
            | Base::Raise(rhs)
            | Base::Warn(rhs)
            | Base::Defer(rhs)
            | Base::TypeAscribe(rhs, _) => {
                collect_candidate_bindings(
                    rhs,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::Tuple(xs) | Base::List(xs) => {
                for x in xs {
                    collect_candidate_bindings(
                        x,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Record(fs) | Base::NominalRecord(_, fs) => {
                for (_, v) in fs {
                    collect_candidate_bindings(
                        v,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                collect_candidate_bindings(
                    b,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                for (_, v) in fs {
                    collect_candidate_bindings(
                        v,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::BinOp(_, l, r) | Base::Call(l, r) => {
                collect_candidate_bindings(
                    l,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    r,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::If(c, t, e) => {
                collect_candidate_bindings(
                    c,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    t,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    e,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
            }
            Base::Match(s, arms) => {
                collect_candidate_bindings(
                    s,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    if let Some(g) = &arm.guard {
                        collect_candidate_bindings(
                            g,
                            LintScope::Local,
                            false,
                            doc_pub_locals,
                            use_import_syms,
                            pub_use_import_syms,
                            source_filter,
                            names,
                            out,
                        );
                    }
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Handle { body, arms, .. } => {
                collect_candidate_bindings(
                    body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    if let Some(g) = &arm.guard {
                        collect_candidate_bindings(
                            g,
                            LintScope::Local,
                            false,
                            doc_pub_locals,
                            use_import_syms,
                            pub_use_import_syms,
                            source_filter,
                            names,
                            out,
                        );
                    }
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Restart { body, arms } => {
                collect_candidate_bindings(
                    body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
                for arm in arms {
                    record_pattern_candidates(
                        &arm.pattern,
                        None,
                        false,
                        None,
                        source_filter,
                        names,
                        out,
                    );
                    collect_candidate_bindings(
                        &arm.body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::TypeDecl(td) => match &td.body {
                TypeDeclBody::Contract { predicate, .. } => {
                    collect_candidate_bindings(
                        predicate,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
                TypeDeclBody::Record {
                    contract: Some(c), ..
                } => {
                    collect_candidate_bindings(
                        &c.predicate,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
                _ => {}
            },
            Base::Impl(imp) => {
                for (_, _, body) in &imp.methods {
                    collect_candidate_bindings(
                        body,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
            }
            Base::Wildcard
            | Base::Symbol(_)
            | Base::Label(_, _)
            | Base::Lit(_)
            | Base::Effect(_, _)
            | Base::EffectAlias(_, _)
            | Base::Builtin(_)
            | Base::Trait(_)
            | Base::Use(_)
            | Base::Pub(_)
            | Base::TypeUse(_) => {}
        },
        SST::ScopedLambda(sl) => {
            record_pattern_candidates(&sl.arg, None, false, None, source_filter, names, out);
            collect_candidate_bindings(
                &sl.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                use_import_syms,
                pub_use_import_syms,
                source_filter,
                names,
                out,
            );
        }
        SST::ScopedModule(sm) => {
            let mod_scope = if sm.type_exports.is_some() {
                LintScope::PubModBody
            } else {
                LintScope::OpenModBody
            };
            collect_candidate_bindings(
                &sm.body,
                mod_scope,
                true,
                doc_pub_locals,
                use_import_syms,
                pub_use_import_syms,
                source_filter,
                names,
                out,
            );
        }
        SST::ScopedHandle(sh) => {
            if let Some(cap_sym) = sh.cap_sym {
                if source_filter(&node.span) {
                    if let Some(cap_name) = names.get(&cap_sym) {
                        if !should_skip_lint_name(cap_name) {
                            out.push(CandidateBinding {
                                sym: cap_sym,
                                name: cap_name.clone(),
                                file: node.span.source().path_display(),
                                range: find_cap_ident_subrange(&node.span, cap_name),
                                is_record_punning: false,
                            });
                        }
                    }
                }
            }
            collect_candidate_bindings(
                &sh.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                use_import_syms,
                pub_use_import_syms,
                source_filter,
                names,
                out,
            );
            for arm in &sh.arms {
                if let HandleArmMatch::Effect(eff) = &arm.matcher {
                    collect_candidate_bindings(
                        eff,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
                record_pattern_candidates(
                    &arm.pattern,
                    None,
                    false,
                    None,
                    source_filter,
                    names,
                    out,
                );
                if let Some(g) = &arm.guard {
                    collect_candidate_bindings(
                        g,
                        LintScope::Local,
                        false,
                        doc_pub_locals,
                        use_import_syms,
                        pub_use_import_syms,
                        source_filter,
                        names,
                        out,
                    );
                }
                collect_candidate_bindings(
                    &arm.body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        SST::ScopedRestart(sr) => {
            collect_candidate_bindings(
                &sr.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                use_import_syms,
                pub_use_import_syms,
                source_filter,
                names,
                out,
            );
            for arm in &sr.arms {
                record_pattern_candidates(
                    &arm.pattern,
                    None,
                    false,
                    None,
                    source_filter,
                    names,
                    out,
                );
                collect_candidate_bindings(
                    &arm.body,
                    LintScope::Local,
                    false,
                    doc_pub_locals,
                    use_import_syms,
                    pub_use_import_syms,
                    source_filter,
                    names,
                    out,
                );
            }
        }
        SST::ScopedDefer(sd) => {
            collect_candidate_bindings(
                &sd.body,
                LintScope::Local,
                false,
                doc_pub_locals,
                use_import_syms,
                pub_use_import_syms,
                source_filter,
                names,
                out,
            );
        }
    }
}

#[inline(never)]
fn collect_unused_binding_warnings_with_filter(
    sst: &Spanned<SST>,
    meta: &crate::compiler::HoistMeta,
    source_filter: &dyn Fn(&Span) -> bool,
) -> Vec<(String, DiagnosticInfo)> {
    let mut used: HashSet<UniqueSymbol> = HashSet::new();
    collect_used_symbols(sst, &mut used);

    let initial_scope = if meta.root_has_pub {
        LintScope::TopPubModule
    } else {
        LintScope::TopScript
    };
    let mut candidates = Vec::new();
    collect_candidate_bindings(
        sst,
        initial_scope,
        true,
        &meta.root_pub_locals,
        &meta.use_import_syms,
        &meta.pub_use_import_syms,
        source_filter,
        &meta.symbol_names,
        &mut candidates,
    );

    let mut seen: HashSet<UniqueSymbol> = HashSet::new();
    let mut warnings = Vec::new();
    for cand in candidates {
        if used.contains(&cand.sym) || !seen.insert(cand.sym) {
            continue;
        }
        let hint = if cand.is_record_punning {
            format!(
                "Replace `{}` with `{} = _` to discard it, or bind `{} = _{}`",
                cand.name, cand.name, cand.name, cand.name
            )
        } else {
            format!("Prefix with `_{}` or replace with `_`", cand.name)
        };
        warnings.push((
            cand.file,
            DiagnosticInfo {
                message: format!("Unused variable `{}`", cand.name),
                range: cand.range,
                hint: Some(hint),
                macro_trace: Vec::new(),
            },
        ));
    }

    warnings.sort_by(|(fa, da), (fb, db)| {
        fa.cmp(fb)
            .then_with(|| da.range.start_byte.cmp(&db.range.start_byte))
            .then_with(|| da.range.end_byte.cmp(&db.range.end_byte))
    });
    warnings
}

pub(super) fn collect_unused_binding_warnings_for_source(
    sst: &Spanned<SST>,
    user_source: &Arc<Source>,
    meta: &crate::compiler::HoistMeta,
) -> Vec<DiagnosticInfo> {
    let filter = |span: &Span| is_user_span(span, user_source);
    collect_unused_binding_warnings_with_filter(sst, meta, &filter)
        .into_iter()
        .map(|(_, diag)| diag)
        .collect()
}

/// Runs the unused lexical binding linter across an entire multi-file
/// [`Module`] package, returning `(file_path, DiagnosticInfo)` warning pairs.
pub fn lint_module_with_prelude(module: &Module) -> Vec<(String, DiagnosticInfo)> {
    let Ok((ast, symbols)) = build_module_ast_with_options(module, true, &[]) else {
        return Vec::new();
    };
    let Ok(cst) = Desugarer::desugar(ast) else {
        return Vec::new();
    };
    let Ok((sst, _, meta)) = Hoister::hoist_with_meta(cst, symbols) else {
        return Vec::new();
    };

    let filter = |span: &Span| {
        if span.macro_origin().is_some() {
            return false;
        }
        let path = span.source().path_display();
        path != "<prelude>" && !is_std_source_path(&path)
    };
    collect_unused_binding_warnings_with_filter(&sst, &meta, &filter)
}
