use crate::{
    common::{Span, Module, Source, Spanned},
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
    is_module_level: bool,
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
                    if let Some(after_ident) = after_ws.strip_prefix(ident) {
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

fn collect_used_symbols(root: &Spanned<SST>, used: &mut HashSet<UniqueSymbol>) {
    let mut stack: Vec<&Spanned<SST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            SST::Base(base) => match base {
                Base::Symbol(sym) => {
                    used.insert(*sym);
                }
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs.iter().rev() {
                        stack.push(x);
                    }
                }
                Base::Record(fs) | Base::NominalRecord(_, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                    stack.push(b);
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
                    stack.push(rhs);
                }
                Base::TypeUse(tu) => {
                    stack.push(&tu.0);
                }
                Base::BinOp(_, l, r) | Base::Call(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                Base::If(c, t, e) => {
                    stack.push(e);
                    stack.push(t);
                    stack.push(c);
                }
                Base::Match(s, arms) => {
                    for arm in arms.iter().rev() {
                        stack.push(&arm.body);
                        if let Some(g) = &arm.guard {
                            stack.push(g);
                        }
                    }
                    stack.push(s);
                }
                Base::Handle { body, arms, .. } => {
                    for arm in arms.iter().rev() {
                        stack.push(&arm.body);
                        if let Some(g) = &arm.guard {
                            stack.push(g);
                        }
                        if let crate::construct::tree::HandleArmKind::Effect(eff) = &arm.kind {
                            stack.push(eff);
                        }
                    }
                    stack.push(body);
                }
                Base::Restart { body, arms } => {
                    for arm in arms.iter().rev() {
                        stack.push(&arm.body);
                    }
                    stack.push(body);
                }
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
                Base::Impl(imp) => {
                    for (_, _, body) in imp.methods.iter().rev() {
                        stack.push(body);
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
                stack.push(&sl.body);
            }
            SST::ScopedModule(sm) => {
                for (exp_name, sym) in &sm.exports {
                    if !exp_name.ends_with("#mh") {
                        used.insert(*sym);
                    }
                }
                stack.push(&sm.body);
            }
            SST::ScopedHandle(sh) => {
                for arm in sh.arms.iter().rev() {
                    stack.push(&arm.body);
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                    if let HandleArmMatch::Effect(eff) = &arm.matcher {
                        stack.push(eff);
                    }
                }
                stack.push(&sh.body);
            }
            SST::ScopedRestart(sr) => {
                for arm in sr.arms.iter().rev() {
                    stack.push(&arm.body);
                }
                stack.push(&sr.body);
            }
            SST::ScopedDefer(sd) => {
                stack.push(&sd.body);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_pattern_candidates(
    root: &Spanned<Pattern<UniqueSymbol>>,
    in_nominal_record_field: Option<&str>,
    skip_capitalized: bool,
    skip_names: Option<&HashSet<String>>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    let mut stack: Vec<(&Spanned<Pattern<UniqueSymbol>>, Option<&str>)> =
        vec![(root, in_nominal_record_field)];
    while let Some((pat, pun_field)) = stack.pop() {
        match &pat.item {
            Pattern::Symbol(sym) => {
                if !source_filter(&pat.span) {
                    continue;
                }
                let Some(name) = names.get(sym) else {
                    continue;
                };
                if should_skip_lint_name(name) {
                    continue;
                }
                if skip_capitalized && name.chars().next().is_some_and(|c| c.is_uppercase()) {
                    continue;
                }
                if skip_names.is_some_and(|s| s.contains(name)) {
                    continue;
                }
                let is_record_punning = pun_field == Some(name.as_str());
                out.push(CandidateBinding {
                    sym: *sym,
                    name: name.clone(),
                    file: pat.span.source().path_display(),
                    range: span_to_text_range(&pat.span),
                    is_record_punning,
                    is_module_level: false,
                });
            }
            Pattern::Typed(inner, _) | Pattern::Label(_, inner) => {
                stack.push((inner, None));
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
                                is_module_level: false,
                            });
                        }
                    }
                }
                stack.push((inner, None));
            }
            Pattern::Tuple(items) => {
                for item in items.iter().rev() {
                    stack.push((item, None));
                }
            }
            Pattern::List { head, rest } => {
                if let Some(r) = rest {
                    stack.push((r, None));
                }
                for item in head.iter().rev() {
                    stack.push((item, None));
                }
            }
            Pattern::Record {
                name: rec_name,
                fields,
                ..
            } => {
                for (fname, fpat) in fields.iter().rev() {
                    let pf = if rec_name.is_some() {
                        Some(fname.as_str())
                    } else {
                        None
                    };
                    stack.push((fpat, pf));
                }
            }
            Pattern::Or(alts) => {
                if let Some(first) = alts.first() {
                    stack.push((first, None));
                }
            }
            Pattern::Wildcard | Pattern::Lit(_) => {}
        }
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
    root: &Spanned<SST>,
    root_scope_mode: LintScope,
    root_is_root_block: bool,
    doc_pub_locals: &HashSet<String>,
    use_import_syms: &HashSet<UniqueSymbol>,
    pub_use_import_syms: &HashSet<UniqueSymbol>,
    source_filter: &dyn Fn(&Span) -> bool,
    names: &HashMap<UniqueSymbol, String>,
    out: &mut Vec<CandidateBinding>,
) {
    enum CandWork<'a> {
        Node(&'a Spanned<SST>, LintScope, bool),
        AssignPat(&'a Spanned<Pattern<UniqueSymbol>>, &'a Span, LintScope),
        Pat(&'a Spanned<Pattern<UniqueSymbol>>),
    }

    let mut stack: Vec<CandWork<'_>> = vec![CandWork::Node(
        root,
        root_scope_mode,
        root_is_root_block,
    )];
    while let Some(item) = stack.pop() {
        match item {
            CandWork::Pat(pat) => {
                record_pattern_candidates(pat, None, false, None, source_filter, names, out);
            }
            CandWork::AssignPat(pat, stmt_span, scope_mode) => {
                if pattern_intersects_sym_set(&pat.item, pub_use_import_syms) {
                    continue;
                }
                let is_use = pattern_intersects_sym_set(&pat.item, use_import_syms);
                if is_use && is_wildcard_use_pattern(pat, stmt_span) {
                    continue;
                }
                match scope_mode {
                    LintScope::TopScript | LintScope::OpenModBody => {}
                    LintScope::TopPubModule => {
                        let before = out.len();
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            Some(doc_pub_locals),
                            source_filter,
                            names,
                            out,
                        );
                        for cand in &mut out[before..] {
                            cand.is_module_level = true;
                        }
                    }
                    LintScope::PubModBody => {
                        let before = out.len();
                        record_pattern_candidates(
                            pat,
                            None,
                            is_use,
                            None,
                            source_filter,
                            names,
                            out,
                        );
                        for cand in &mut out[before..] {
                            cand.is_module_level = true;
                        }
                    }
                    LintScope::Local => {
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
            CandWork::Node(node, scope_mode, is_root_block) => match &node.item {
                SST::Base(base) => match base {
                    Base::Block(stmts) => {
                        let is_use_block = stmts.len() == 2
                            && matches!(stmts[1].item, SST::Base(Base::TypeUse(_)));
                        let child_scope = if is_root_block || is_use_block {
                            scope_mode
                        } else {
                            LintScope::Local
                        };
                        for stmt in stmts.iter().rev() {
                            stack.push(CandWork::Node(stmt, child_scope, false));
                        }
                    }
                    Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                        // Walk RHS first (scoped modules establish their own top-level scope).
                        stack.push(CandWork::AssignPat(pat, &node.span, scope_mode));
                        stack.push(CandWork::Node(rhs, LintScope::Local, false));
                    }
                    Base::MutAssign(_, rhs)
                    | Base::Field(rhs, _)
                    | Base::UnaryOp(_, rhs)
                    | Base::Module(rhs, _)
                    | Base::Raise(rhs)
                    | Base::Warn(rhs)
                    | Base::Defer(rhs)
                    | Base::TypeAscribe(rhs, _) => {
                        stack.push(CandWork::Node(rhs, LintScope::Local, false));
                    }
                    Base::Tuple(xs) | Base::List(xs) => {
                        for x in xs.iter().rev() {
                            stack.push(CandWork::Node(x, LintScope::Local, false));
                        }
                    }
                    Base::Record(fs) | Base::NominalRecord(_, fs) => {
                        for (_, v) in fs.iter().rev() {
                            stack.push(CandWork::Node(v, LintScope::Local, false));
                        }
                    }
                    Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                        for (_, v) in fs.iter().rev() {
                            stack.push(CandWork::Node(v, LintScope::Local, false));
                        }
                        stack.push(CandWork::Node(b, LintScope::Local, false));
                    }
                    Base::BinOp(_, l, r) | Base::Call(l, r) => {
                        stack.push(CandWork::Node(r, LintScope::Local, false));
                        stack.push(CandWork::Node(l, LintScope::Local, false));
                    }
                    Base::If(c, t, e) => {
                        stack.push(CandWork::Node(e, LintScope::Local, false));
                        stack.push(CandWork::Node(t, LintScope::Local, false));
                        stack.push(CandWork::Node(c, LintScope::Local, false));
                    }
                    Base::Match(s, arms) => {
                        for arm in arms.iter().rev() {
                            stack.push(CandWork::Node(&arm.body, LintScope::Local, false));
                            if let Some(g) = &arm.guard {
                                stack.push(CandWork::Node(g, LintScope::Local, false));
                            }
                            stack.push(CandWork::Pat(&arm.pattern));
                        }
                        stack.push(CandWork::Node(s, LintScope::Local, false));
                    }
                    Base::Handle { body, arms, .. } => {
                        for arm in arms.iter().rev() {
                            stack.push(CandWork::Node(&arm.body, LintScope::Local, false));
                            if let Some(g) = &arm.guard {
                                stack.push(CandWork::Node(g, LintScope::Local, false));
                            }
                            stack.push(CandWork::Pat(&arm.pattern));
                        }
                        stack.push(CandWork::Node(body, LintScope::Local, false));
                    }
                    Base::Restart { body, arms } => {
                        for arm in arms.iter().rev() {
                            stack.push(CandWork::Node(&arm.body, LintScope::Local, false));
                            stack.push(CandWork::Pat(&arm.pattern));
                        }
                        stack.push(CandWork::Node(body, LintScope::Local, false));
                    }
                    Base::TypeDecl(td) => match &td.body {
                        TypeDeclBody::Contract { predicate, .. } => {
                            stack.push(CandWork::Node(predicate, LintScope::Local, false));
                        }
                        TypeDeclBody::Record {
                            contract: Some(c), ..
                        } => {
                            stack.push(CandWork::Node(&c.predicate, LintScope::Local, false));
                        }
                        _ => {}
                    },
                    Base::Impl(imp) => {
                        for (_, _, body) in imp.methods.iter().rev() {
                            stack.push(CandWork::Node(body, LintScope::Local, false));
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
                    stack.push(CandWork::Node(&sl.body, LintScope::Local, false));
                    stack.push(CandWork::Pat(&sl.arg));
                }
                SST::ScopedModule(sm) => {
                    let mod_scope = if sm.type_exports.is_some() {
                        LintScope::PubModBody
                    } else {
                        LintScope::OpenModBody
                    };
                    stack.push(CandWork::Node(&sm.body, mod_scope, true));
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
                                        is_module_level: false,
                                    });
                                }
                            }
                        }
                    }
                    for arm in sh.arms.iter().rev() {
                        stack.push(CandWork::Node(&arm.body, LintScope::Local, false));
                        if let Some(g) = &arm.guard {
                            stack.push(CandWork::Node(g, LintScope::Local, false));
                        }
                        stack.push(CandWork::Pat(&arm.pattern));
                        if let HandleArmMatch::Effect(eff) = &arm.matcher {
                            stack.push(CandWork::Node(eff, LintScope::Local, false));
                        }
                    }
                    stack.push(CandWork::Node(&sh.body, LintScope::Local, false));
                }
                SST::ScopedRestart(sr) => {
                    for arm in sr.arms.iter().rev() {
                        stack.push(CandWork::Node(&arm.body, LintScope::Local, false));
                        stack.push(CandWork::Pat(&arm.pattern));
                    }
                    stack.push(CandWork::Node(&sr.body, LintScope::Local, false));
                }
                SST::ScopedDefer(sd) => {
                    stack.push(CandWork::Node(&sd.body, LintScope::Local, false));
                }
            },
        }
    }
}

fn collect_direct_defer_spans<'a>(root: &'a Spanned<SST>, out: &mut Vec<&'a Span>) {
    let mut stack: Vec<&'a Spanned<SST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            SST::ScopedDefer(_) => out.push(&node.span),
            SST::ScopedLambda(_)
            | SST::ScopedModule(_)
            | SST::ScopedHandle(_)
            | SST::ScopedRestart(_) => {}
            SST::Base(base) => match base {
                Base::Defer(_) => out.push(&node.span),
                Base::Block(_) => {}
                Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs.iter().rev() {
                        stack.push(x);
                    }
                }
                Base::Record(fs) | Base::NominalRecord(_, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                    stack.push(b);
                }
                Base::Assign(_, e)
                | Base::DeclareMut(_, e)
                | Base::MutAssign(_, e)
                | Base::Field(e, _)
                | Base::UnaryOp(_, e)
                | Base::Module(e, _)
                | Base::Raise(e)
                | Base::Warn(e)
                | Base::TypeAscribe(e, _) => stack.push(e),
                Base::BinOp(_, l, r) | Base::Call(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                Base::If(c, t, e) => {
                    stack.push(e);
                    stack.push(t);
                    stack.push(c);
                }
                Base::Match(scrut, arms) => {
                    for arm in arms.iter().rev() {
                        stack.push(&arm.body);
                        if let Some(g) = &arm.guard {
                            stack.push(g);
                        }
                    }
                    stack.push(scrut);
                }
                _ => {}
            },
        }
    }
}

fn call_callee_symbol(mut node: &SST) -> Option<UniqueSymbol> {
    loop {
        match node {
            SST::Base(Base::Symbol(sym)) => return Some(*sym),
            SST::Base(Base::Call(fun, _)) => node = &fun.item,
            SST::Base(Base::TypeAscribe(inner, _)) => node = &inner.item,
            _ => return None,
        }
    }
}

fn has_tail_self_call(root: &Spanned<SST>, self_sym: UniqueSymbol) -> bool {
    let mut stack: Vec<&Spanned<SST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            SST::Base(Base::Call(_, _)) => {
                if call_callee_symbol(&node.item) == Some(self_sym) {
                    return true;
                }
            }
            SST::Base(Base::Block(stmts)) => {
                if let Some(last) = stmts.last() {
                    stack.push(last);
                }
            }
            SST::Base(Base::If(_, t, e)) => {
                stack.push(e);
                stack.push(t);
            }
            SST::Base(Base::Match(_, arms)) => {
                for arm in arms.iter().rev() {
                    stack.push(&arm.body);
                }
            }
            SST::Base(Base::TypeAscribe(inner, _)) => stack.push(inner),
            _ => {}
        }
    }
    false
}

fn check_tail_defer_in_fn<'a>(
    root: &'a Spanned<SST>,
    self_sym: UniqueSymbol,
    fn_name: &str,
    source_filter: &dyn Fn(&Span) -> bool,
    warnings: &mut Vec<(String, DiagnosticInfo)>,
) {
    let mut stack: Vec<&'a Spanned<SST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            SST::Base(Base::Block(stmts)) => {
                let mut defer_spans = Vec::new();
                for s in stmts {
                    collect_direct_defer_spans(s, &mut defer_spans);
                }
                if !defer_spans.is_empty()
                    && stmts
                        .last()
                        .is_some_and(|last| has_tail_self_call(last, self_sym))
                {
                    for span in defer_spans {
                        if source_filter(span) {
                            warnings.push((
                                span.source().path_display(),
                                DiagnosticInfo {
                                    message: format!(
                                        "`defer` in the same block as a tail-recursive call to `{}` disables tail-call optimization",
                                        fn_name
                                    ),
                                    range: span_to_text_range(span),
                                    hint: Some(
                                        "Wrap resource work and `defer` in an inner `do ... end` block before the recursive call to preserve tail-call optimization"
                                            .to_string(),
                                    ),
                                    macro_trace: Vec::new(),
                                },
                            ));
                        }
                    }
                } else if let Some(last) = stmts.last() {
                    stack.push(last);
                }
            }
            SST::Base(Base::If(_, t, e)) => {
                stack.push(e);
                stack.push(t);
            }
            SST::Base(Base::Match(_, arms)) => {
                for arm in arms.iter().rev() {
                    stack.push(&arm.body);
                }
            }
            SST::Base(Base::TypeAscribe(inner, _)) => {
                stack.push(inner);
            }
            _ => {}
        }
    }
}

fn pattern_single_symbol(mut pat: &Pattern<UniqueSymbol>) -> Option<UniqueSymbol> {
    loop {
        match pat {
            Pattern::Symbol(sym) => return Some(*sym),
            Pattern::Typed(inner, _) => pat = &inner.item,
            Pattern::As(alias, _) => return Some(alias.item),
            _ => return None,
        }
    }
}

fn unwrap_curried_lambda_body(mut node: &Spanned<SST>) -> Option<&Spanned<SST>> {
    let mut found = false;
    loop {
        match &node.item {
            SST::ScopedLambda(sl) => {
                found = true;
                node = &sl.body;
            }
            SST::Base(Base::TypeAscribe(inner, _)) => node = inner,
            _ => break,
        }
    }
    if found { Some(node) } else { None }
}

fn collect_defer_tco_warnings(
    root: &Spanned<SST>,
    names: &HashMap<UniqueSymbol, String>,
    source_filter: &dyn Fn(&Span) -> bool,
    warnings: &mut Vec<(String, DiagnosticInfo)>,
) {
    let mut stack: Vec<&Spanned<SST>> = vec![root];
    while let Some(node) = stack.pop() {
        match &node.item {
            SST::Base(base) => match base {
                Base::Block(xs) | Base::Tuple(xs) | Base::List(xs) => {
                    for x in xs.iter().rev() {
                        stack.push(x);
                    }
                }
                Base::Assign(pat, rhs) | Base::DeclareMut(pat, rhs) => {
                    if let (Some(sym), Some(body)) = (
                        pattern_single_symbol(&pat.item),
                        unwrap_curried_lambda_body(rhs),
                    ) {
                        let fn_name = names.get(&sym).map(|s| s.as_str()).unwrap_or("function");
                        check_tail_defer_in_fn(body, sym, fn_name, source_filter, warnings);
                    }
                    stack.push(rhs);
                }
                Base::MutAssign(_, rhs)
                | Base::Field(rhs, _)
                | Base::UnaryOp(_, rhs)
                | Base::Module(rhs, _)
                | Base::Raise(rhs)
                | Base::Warn(rhs)
                | Base::Defer(rhs)
                | Base::TypeAscribe(rhs, _) => {
                    stack.push(rhs);
                }
                Base::Record(fs) | Base::NominalRecord(_, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                }
                Base::RecordUpdate(b, fs) | Base::NominalRecordUpdate(_, b, fs) => {
                    for (_, v) in fs.iter().rev() {
                        stack.push(v);
                    }
                    stack.push(b);
                }
                Base::BinOp(_, l, r) | Base::Call(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                Base::If(c, t, e) => {
                    stack.push(e);
                    stack.push(t);
                    stack.push(c);
                }
                Base::Match(scrut, arms) => {
                    for arm in arms.iter().rev() {
                        stack.push(&arm.body);
                        if let Some(g) = &arm.guard {
                            stack.push(g);
                        }
                    }
                    stack.push(scrut);
                }
                Base::Impl(imp) => {
                    for (_, _, e) in imp.methods.iter().rev() {
                        stack.push(e);
                    }
                }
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
                _ => {}
            },
            SST::ScopedLambda(sl) => {
                stack.push(&sl.body);
            }
            SST::ScopedModule(sm) => {
                stack.push(&sm.body);
            }
            SST::ScopedHandle(sh) => {
                for arm in sh.arms.iter().rev() {
                    stack.push(&arm.body);
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                    if let HandleArmMatch::Effect(eff) = &arm.matcher {
                        stack.push(eff);
                    }
                }
                stack.push(&sh.body);
            }
            SST::ScopedRestart(sr) => {
                for arm in sr.arms.iter().rev() {
                    stack.push(&arm.body);
                }
                stack.push(&sr.body);
            }
            SST::ScopedDefer(sd) => {
                stack.push(&sd.body);
            }
        }
    }
}

#[inline(never)]
fn collect_unused_binding_warnings_with_filter(
    sst: &Spanned<SST>,
    meta: &crate::compiler::HoistMeta,
    macro_refs_by_file: &HashMap<String, HashSet<String>>,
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
        let suppressed_by_macro = cand.is_module_level
            && macro_refs_by_file
                .get(&cand.file)
                .is_some_and(|refs| refs.contains(&cand.name));
        if used.contains(&cand.sym) || suppressed_by_macro || !seen.insert(cand.sym) {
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

    collect_defer_tco_warnings(sst, &meta.symbol_names, source_filter, &mut warnings);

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
    macro_referenced_names: &HashSet<String>,
) -> Vec<DiagnosticInfo> {
    let mut macro_refs_by_file = HashMap::new();
    if !macro_referenced_names.is_empty() {
        macro_refs_by_file.insert(user_source.path_display(), macro_referenced_names.clone());
    }
    let filter = |span: &Span| is_user_span(span, user_source);
    collect_unused_binding_warnings_with_filter(sst, meta, &macro_refs_by_file, &filter)
        .into_iter()
        .map(|(_, diag)| diag)
        .collect()
}

fn collect_module_macro_refs(module: &Module, out: &mut HashMap<String, HashSet<String>>) {
    let src = module.source();
    let path = src.path_display();
    if let Ok(toks) = crate::compiler::Lexer::lex(Arc::clone(src)) {
        if let Ok(tree) = crate::compiler::Reader::read(toks) {
            let refs = super::symbols::collect_macro_body_referenced_idents(&tree);
            if !refs.is_empty() {
                out.entry(path).or_default().extend(refs);
            }
        }
    }
    for child in module.children() {
        collect_module_macro_refs(child, out);
    }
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
    let mut macro_refs_by_file = HashMap::new();
    collect_module_macro_refs(module, &mut macro_refs_by_file);
    collect_unused_binding_warnings_with_filter(&sst, &meta, &macro_refs_by_file, &filter)
}
