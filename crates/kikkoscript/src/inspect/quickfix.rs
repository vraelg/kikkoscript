//! Structured LSP quick-fix code actions (`textDocument/codeAction`).
//!
//! Computes safe, exact text edits from compiler diagnostics, unused-binding
//! warnings, and resolved symbol definitions. Works under `#![no_std] + alloc`.

use crate::{
    common::Source,
    compat::*,
    compiler::Lexer,
    construct::token::{Delim, DoEndElseTracker, Token},
};

use super::{
    byte_to_utf16_line_col, DiagnosticInfo, DocumentAnalysis, OccurrenceRole, SymbolTargetKey,
    TextRange,
};

/// A single text replacement edit inside the active document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuickFixEdit {
    pub range: TextRange,
    pub new_text: String,
}

/// A ready-to-apply LSP `quickfix` code action.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuickFix {
    pub title: String,
    pub edits: Vec<QuickFixEdit>,
    pub diagnostic_message: String,
    pub diagnostic_range: TextRange,
    pub is_preferred: bool,
}

fn ranges_intersect(a: TextRange, b: TextRange) -> bool {
    let a_before_b = a.end_line < b.start_line
        || (a.end_line == b.start_line && a.end_col < b.start_col);
    let b_before_a = b.end_line < a.start_line
        || (b.end_line == a.start_line && b.end_col < a.start_col);
    !a_before_b && !b_before_a
}

fn byte_range_to_text_range(text: &str, start_byte: usize, end_byte: usize) -> TextRange {
    let s = start_byte.min(text.len());
    let e = end_byte.min(text.len());
    let (start_line, start_col) = byte_to_utf16_line_col(text, s);
    let (end_line, end_col) = byte_to_utf16_line_col(text, e);
    TextRange {
        start_line,
        start_col,
        end_line,
        end_col,
        start_byte: s,
        end_byte: e,
    }
}

/// Extracts `<ident>` from a `"did you mean \`<ident>\`?"` snippet anywhere in `s`.
fn extract_did_you_mean(s: &str) -> Option<&str> {
    let needle = "did you mean `";
    let start = s.find(needle)? + needle.len();
    let rest = &s[start..];
    let end = rest.find('`')?;
    let cand = &rest[..end];
    if cand.is_empty() {
        None
    } else {
        Some(cand)
    }
}

/// Extracts the first backtick-quoted identifier from `s`.
fn extract_first_backtick(s: &str) -> Option<&str> {
    let start = s.find('`')? + 1;
    let rest = &s[start..];
    let end = rest.find('`')?;
    Some(&rest[..end])
}

fn is_single_ident_token(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'?')
}

/// Computes quick-fix code actions for all diagnostics and warnings overlapping
/// `selection` inside `text`.
pub(super) fn compute_quick_fixes(
    analysis: &DocumentAnalysis,
    text: &str,
    selection: TextRange,
) -> Vec<QuickFix> {
    let mut out = Vec::new();

    // 1. Unused-binding warnings -> prefix with `_` (or `field = _` for punning),
    //    synchronizing all occurrences that share the same `SymbolTargetKey`
    //    (such as `Pattern::Or` alternatives `| Ok x | Err x -> 0` or punned
    //    `| Rec-A { x } | Rec-B { x } -> 0`).
    for w in &analysis.warnings {
        if !ranges_intersect(w.range, selection) {
            continue;
        }
        if let Some(name) = w
            .message
            .strip_prefix("Unused variable `")
            .or_else(|| w.message.strip_prefix("Unused binding `"))
            .and_then(|s| s.split('`').next())
        {
            let target_occ = analysis
                .occurrences
                .iter()
                .find(|o| o.range == w.range && o.name == name)
                .or_else(|| {
                    analysis
                        .occurrence_at(w.range.start_line, w.range.start_col)
                        .filter(|o| o.name == name)
                });
            let mut linked_occs: Vec<&super::SymbolOccurrence> = match target_occ {
                Some(occ) if occ.role == OccurrenceRole::UseImport => vec![occ],
                Some(occ)
                    if matches!(occ.key, SymbolTargetKey::Local(id) if id != usize::MAX) =>
                {
                    analysis
                        .occurrences
                        .iter()
                        .filter(|o| o.key == occ.key)
                        .collect()
                }
                _ => Vec::new(),
            };
            linked_occs.sort_by_key(|o| (o.range.start_byte, o.range.end_byte));
            linked_occs.dedup_by_key(|o| (o.range.start_byte, o.range.end_byte));

            if !linked_occs.is_empty() {
                let all_punned = linked_occs
                    .iter()
                    .all(|o| o.role == OccurrenceRole::PunnedFieldPat);
                if all_punned {
                    let edits = linked_occs
                        .iter()
                        .map(|o| QuickFixEdit {
                            range: o.range,
                            new_text: format!("{} = _", name),
                        })
                        .collect();
                    out.push(QuickFix {
                        title: format!("Ignore unused field (`{} = _`)", name),
                        edits,
                        diagnostic_message: w.message.clone(),
                        diagnostic_range: w.range,
                        is_preferred: true,
                    });
                } else {
                    let edits = linked_occs
                        .iter()
                        .map(|o| match o.role {
                            OccurrenceRole::PunnedFieldPat | OccurrenceRole::PunnedFieldVal => {
                                QuickFixEdit {
                                    range: o.range,
                                    new_text: format!("{} = _{}", name, name),
                                }
                            }
                            OccurrenceRole::UseImport => QuickFixEdit {
                                range: o.range,
                                new_text: format!("{} as _{}", name, name),
                            },
                            _ => {
                                let insert_pos = byte_range_to_text_range(
                                    text,
                                    o.range.start_byte,
                                    o.range.start_byte,
                                );
                                QuickFixEdit {
                                    range: insert_pos,
                                    new_text: "_".to_string(),
                                }
                            }
                        })
                        .collect();
                    out.push(QuickFix {
                        title: format!("Prefix unused binding with `_` (`_{}`)", name),
                        edits,
                        diagnostic_message: w.message.clone(),
                        diagnostic_range: w.range,
                        is_preferred: true,
                    });
                }
            } else if w.hint.as_deref().is_some_and(|h| h.contains("= _")) {
                out.push(QuickFix {
                    title: format!("Ignore unused field (`{} = _`)", name),
                    edits: vec![QuickFixEdit {
                        range: w.range,
                        new_text: format!("{} = _", name),
                    }],
                    diagnostic_message: w.message.clone(),
                    diagnostic_range: w.range,
                    is_preferred: true,
                });
            } else {
                let insert_pos = byte_range_to_text_range(text, w.range.start_byte, w.range.start_byte);
                out.push(QuickFix {
                    title: format!("Prefix unused binding with `_` (`_{}`)", name),
                    edits: vec![QuickFixEdit {
                        range: insert_pos,
                        new_text: "_".to_string(),
                    }],
                    diagnostic_message: w.message.clone(),
                    diagnostic_range: w.range,
                    is_preferred: true,
                });
            }
        }
    }

    // 2. Compiler error diagnostics.
    for d in &analysis.diagnostics {
        if !ranges_intersect(d.range, selection) {
            continue;
        }
        collect_diag_quick_fixes(analysis, text, d, &mut out);
    }

    out
}

fn collect_diag_quick_fixes(
    analysis: &DocumentAnalysis,
    text: &str,
    d: &DiagnosticInfo,
    out: &mut Vec<QuickFix>,
) {
    let msg = d.message.as_str();

    // A. `did you mean \`...\`` (covers typos in unbound vars, missing
    //    record/module fields, `use` imports, and unknown trait impl methods).
    if let Some(suggestion) = extract_did_you_mean(msg)
        .or_else(|| d.hint.as_deref().and_then(extract_did_you_mean))
    {
        let slice_opt = text.get(d.range.start_byte..d.range.end_byte);
        let has_dot = slice_opt.is_some_and(|s| s.contains('.'));
        let target_range = if let Some(slice) = slice_opt {
            if let Some(dot_pos) = slice.rfind('.') {
                let field_start = d.range.start_byte + dot_pos + 1;
                byte_range_to_text_range(text, field_start, d.range.end_byte)
            } else {
                d.range
            }
        } else {
            d.range
        };
        let old_text = text
            .get(target_range.start_byte..target_range.end_byte)
            .unwrap_or("");
        let matches_export_name = if let Some(after) = msg.split("does not export `").nth(1) {
            after
                .split('`')
                .next()
                .is_none_or(|missing| missing == old_text)
        } else {
            true
        };
        // For missing record/module field errors, only offer a field-name typo
        // replacement when the diagnostic span is actually a `.field` projection
        // whose missing field matches `old_text` (never replace a whole variable
        // passed to a function expecting a different record field).
        let matches_missing_field = if let Some(after) =
            msg.split("is missing required field(s): ").nth(1)
        {
            let missing_field = after.lines().next().unwrap_or("").trim();
            has_dot && missing_field == old_text
        } else {
            true
        };
        if is_single_ident_token(old_text)
            && matches_export_name
            && matches_missing_field
            && old_text != suggestion
        {
            let title = if old_text.len() <= 40 {
                format!("Replace `{}` with `{}`", old_text, suggestion)
            } else {
                format!("Replace with `{}`", suggestion)
            };
            out.push(QuickFix {
                title,
                edits: vec![QuickFixEdit {
                    range: target_range,
                    new_text: suggestion.to_string(),
                }],
                diagnostic_message: d.message.clone(),
                diagnostic_range: d.range,
                is_preferred: true,
            });
        }
    }

    // B. String `+` -> `~` or Sequence `+` -> `++`.
    if msg.contains("use `~` for string concatenation")
        || msg.contains("use `++` for sequence concatenation")
    {
        let replacement = if msg.contains("use `~`") { "~" } else { "++" };
        if let Some(after) = text.get(d.range.end_byte..) {
            let ws_len = after
                .bytes()
                .take_while(|b| *b == b' ' || *b == b'\t')
                .count();
            if after.as_bytes().get(ws_len) == Some(&b'+')
                && after.as_bytes().get(ws_len + 1) != Some(&b'+')
            {
                let op_start = d.range.end_byte + ws_len;
                let op_range = byte_range_to_text_range(text, op_start, op_start + 1);
                out.push(QuickFix {
                    title: format!("Replace `+` with `{}`", replacement),
                    edits: vec![QuickFixEdit {
                        range: op_range,
                        new_text: replacement.to_string(),
                    }],
                    diagnostic_message: d.message.clone(),
                    diagnostic_range: d.range,
                    is_preferred: true,
                });
            }
        }
    }

    // C. Asymmetric whitespace around binary operator (`a ~b`, `a+ b`).
    if msg.starts_with("Asymmetric whitespace around `") {
        if let Some(op) = extract_first_backtick(msg) {
            let s = d.range.start_byte;
            let e = d.range.end_byte;
            if text.get(s..e) == Some(op) {
                let prev_ws = s == 0
                    || text[..s]
                        .chars()
                        .next_back()
                        .is_some_and(|c| c.is_whitespace() || matches!(c, '(' | '[' | '{'));
                let next_ws = e >= text.len()
                    || text[e..]
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_whitespace() || matches!(c, ')' | ']' | '}'));
                if prev_ws != next_ws {
                    let new_text = match (prev_ws, next_ws) {
                        (true, false) => format!("{} ", op),
                        (false, true) => format!(" {}", op),
                        _ => op.to_string(),
                    };
                    out.push(QuickFix {
                        title: format!("Add space around `{}`", op),
                        edits: vec![QuickFixEdit {
                            range: d.range,
                            new_text,
                        }],
                        diagnostic_message: d.message.clone(),
                        diagnostic_range: d.range,
                        is_preferred: true,
                    });
                }
            }
        }
    }

    // D. Immutable variable reassignment (`Cannot mutate immutable variable \`x\``).
    if let Some(var_name) = msg
        .strip_prefix("Cannot mutate immutable variable `")
        .and_then(|s| s.split('`').next())
    {
        let mut decl_start_opt = analysis
            .definition_at(d.range.start_line, d.range.start_col)
            .filter(|link| link.target_path.is_none())
            .map(|link| link.target.start_byte);
        if decl_start_opt.is_none() {
            // Hoisting aborts before definition links are populated, so use the
            // real lexer to find the nearest enclosing statement-level binding
            // `<var_name> [= | :: ... =]` (skipping strings, comments, record
            // literals `{ ... }`, and unrelated nested blocks).
            decl_start_opt = find_enclosing_immutable_binding_start(text, var_name, d.range.start_byte);
        }
        if let Some(decl_start) = decl_start_opt {
            let already_mut = text
                .get(..decl_start)
                .is_some_and(|before| before.trim_end().ends_with("mut"));
            if !already_mut {
                let insert_range = byte_range_to_text_range(text, decl_start, decl_start);
                out.push(QuickFix {
                    title: format!("Declare `{}` as `mut`", var_name),
                    edits: vec![QuickFixEdit {
                        range: insert_range,
                        new_text: "mut ".to_string(),
                    }],
                    diagnostic_message: d.message.clone(),
                    diagnostic_range: d.range,
                    is_preferred: true,
                });
            }
        }
    }

    // E. Unhandled effects on a `can ()` annotation line (`Effect mismatch: unhandled effect(s) \`<...>\``).
    if let Some(eff_list) = msg
        .strip_prefix("Effect mismatch: unhandled effect(s) `<")
        .and_then(|s| s.split(">`").next())
    {
        if let Some((can_start, can_end)) = find_outer_can_unit_span_on_line(text, d.range.start_byte) {
            let can_range = byte_range_to_text_range(text, can_start, can_end);
            let replacement = if eff_list.contains(',') {
                format!("can ({})", eff_list)
            } else {
                format!("can {}", eff_list)
            };
            out.push(QuickFix {
                title: format!("Replace `can ()` with `{}`", replacement),
                edits: vec![QuickFixEdit {
                    range: can_range,
                    new_text: replacement,
                }],
                diagnostic_message: d.message.clone(),
                diagnostic_range: d.range,
                is_preferred: true,
            });
        }
    }
}

fn is_do_or_end_keyword(toks: &[crate::common::Spanned<Token>], idx: usize, kw: &str) -> bool {
    if !matches!(&toks[idx].item, Token::Iden(s) if s == kw) {
        return false;
    }
    let prev_is_dot = idx > 0 && matches!(&toks[idx - 1].item, Token::Op(op, _) if op == ".");
    if prev_is_dot {
        return false;
    }
    let next_is_field_op = toks
        .get(idx + 1)
        .is_some_and(|t| matches!(&t.item, Token::Op(op, _) if op == "=" || op == "::"));
    !next_is_field_op
}

fn is_do_opener(toks: &[crate::common::Spanned<Token>], idx: usize) -> bool {
    matches!(toks.get(idx).map(|t| &t.item), Some(Token::Open(Delim::DoEnd)))
        || (idx < toks.len() && is_do_or_end_keyword(toks, idx, "do"))
}

fn is_end_closer(toks: &[crate::common::Spanned<Token>], idx: usize) -> bool {
    matches!(toks.get(idx).map(|t| &t.item), Some(Token::Close(Delim::DoEnd)))
        || (idx < toks.len() && is_do_or_end_keyword(toks, idx, "end"))
}

/// Token-aware lookup for the nearest enclosing immutable binding
/// (`<var_name> = ...` or `<var_name> :: T = ...`) preceding `before_byte`,
/// never matching fields inside `{ ... }`, strings, comments, or sibling blocks,
/// and stopping when `var_name` is shadowed by an immutable lambda, match-arm,
/// or handler parameter.
fn find_enclosing_immutable_binding_start(
    text: &str,
    var_name: &str,
    before_byte: usize,
) -> Option<usize> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ScopeKind {
        Root,
        DoBlock,
        Paren,
        LineArrow,
    }
    struct ScopeFrame {
        kind: ScopeKind,
        /// `Some(Some(pos))` = immutable `var_name = ...` binding at `pos`;
        /// `Some(None)` = non-mutable shadowing binder (lambda/arm/handler param).
        binding: Option<Option<usize>>,
        else_tracker: DoEndElseTracker,
    }

    let toks = Lexer::lex(Source::named(text, "<quickfix>")).ok()?.item;
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut scopes: Vec<ScopeFrame> = vec![ScopeFrame {
        kind: ScopeKind::Root,
        binding: None,
        else_tracker: DoEndElseTracker::default(),
    }];
    let mut pending_do_shadow = false;
    let mut at_stmt_start = true;
    let mut i = 0usize;
    while i < toks.len() {
        let tok = &toks[i];
        if tok.span.start() >= before_byte {
            break;
        }
        let in_top_do = brace_depth == 0
            && bracket_depth == 0
            && scopes.last().is_some_and(|s| s.kind == ScopeKind::DoBlock);
        if is_do_opener(&toks, i) {
            let is_chain = in_top_do
                && scopes
                    .last_mut()
                    .is_some_and(|s| s.else_tracker.on_do());
            if is_chain {
                if let Some(frame) = scopes.last_mut() {
                    frame.binding = None;
                }
            } else {
                scopes.push(ScopeFrame {
                    kind: ScopeKind::DoBlock,
                    binding: pending_do_shadow.then_some(None),
                    else_tracker: DoEndElseTracker::default(),
                });
            }
            pending_do_shadow = false;
            at_stmt_start = true;
            i += 1;
            continue;
        }
        if is_end_closer(&toks, i) {
            let mut closed_started_with_bar = false;
            while scopes.len() > 1 {
                match scopes.last().map(|s| s.kind) {
                    Some(ScopeKind::LineArrow | ScopeKind::Paren) => {
                        scopes.pop();
                    }
                    Some(ScopeKind::DoBlock) => {
                        if let Some(popped) = scopes.pop() {
                            closed_started_with_bar = popped.else_tracker.started_with_bar();
                        }
                        break;
                    }
                    _ => break,
                }
            }
            if brace_depth == 0 && bracket_depth == 0 {
                if let Some(frame) = scopes.last_mut() {
                    if frame.kind == ScopeKind::DoBlock {
                        frame
                            .else_tracker
                            .on_nested_do_end_complete(closed_started_with_bar);
                    }
                }
            }
            at_stmt_start = false;
            i += 1;
            continue;
        }
        if in_top_do {
            let prev_is_dot = i > 0
                && matches!(&toks[i - 1].item, Token::Op(op, _) if op == ".");
            let next_is_field_op = toks
                .get(i + 1)
                .is_some_and(|t| matches!(&t.item, Token::Op(op, _) if op == "=" || op == "::"));
            if !prev_is_dot && matches!(&tok.item, Token::Iden(s) if s == "else") {
                if let Some(frame) = scopes.last_mut() {
                    frame.binding = None;
                }
            }
            if let Some(frame) = scopes.last_mut() {
                frame.else_tracker.on_token(&tok.item, prev_is_dot, next_is_field_op);
            }
        }
        match &tok.item {
            Token::Sep => {
                while scopes.last().is_some_and(|s| s.kind == ScopeKind::LineArrow) {
                    scopes.pop();
                }
                pending_do_shadow = false;
                at_stmt_start = true;
            }
            Token::Open(Delim::Curly | Delim::Set | Delim::NsCurly(_)) => {
                brace_depth += 1;
                at_stmt_start = false;
            }
            Token::Close(Delim::Curly | Delim::Set | Delim::NsCurly(_)) => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 && bracket_depth == 0 {
                    if let Some(frame) = scopes.last_mut() {
                        if frame.kind == ScopeKind::DoBlock {
                            frame.else_tracker.on_nested_group_complete();
                        }
                    }
                }
                at_stmt_start = false;
            }
            Token::Open(Delim::Paren) => {
                paren_depth += 1;
                scopes.push(ScopeFrame {
                    kind: ScopeKind::Paren,
                    binding: None,
                    else_tracker: DoEndElseTracker::default(),
                });
                at_stmt_start = false;
            }
            Token::Close(Delim::Paren) => {
                paren_depth = paren_depth.saturating_sub(1);
                while scopes.len() > 1 {
                    match scopes.last().map(|s| s.kind) {
                        Some(ScopeKind::LineArrow) => {
                            scopes.pop();
                        }
                        Some(ScopeKind::Paren) => {
                            scopes.pop();
                            break;
                        }
                        _ => break,
                    }
                }
                if brace_depth == 0 && bracket_depth == 0 {
                    if let Some(frame) = scopes.last_mut() {
                        if frame.kind == ScopeKind::DoBlock {
                            frame.else_tracker.on_nested_group_complete();
                        }
                    }
                }
                at_stmt_start = false;
            }
            Token::Open(Delim::Square) => {
                bracket_depth += 1;
                at_stmt_start = false;
            }
            Token::Close(Delim::Square) => {
                bracket_depth = bracket_depth.saturating_sub(1);
                if brace_depth == 0 && bracket_depth == 0 {
                    if let Some(frame) = scopes.last_mut() {
                        if frame.kind == ScopeKind::DoBlock {
                            frame.else_tracker.on_nested_group_complete();
                        }
                    }
                }
                at_stmt_start = false;
            }
            Token::Op(op, _) if op == "|" => {
                while scopes.last().is_some_and(|s| s.kind == ScopeKind::LineArrow) {
                    scopes.pop();
                }
                at_stmt_start = false;
            }
            Token::Op(op, _) if op == "->" => {
                if arrow_header_binds_var(&toks, i, var_name) {
                    if is_do_opener(&toks, i + 1) {
                        pending_do_shadow = true;
                    } else {
                        scopes.push(ScopeFrame {
                            kind: ScopeKind::LineArrow,
                            binding: Some(None),
                            else_tracker: DoEndElseTracker::default(),
                        });
                    }
                }
                at_stmt_start = false;
            }
            Token::Op(op, _)
                if op == "="
                    && brace_depth == 0
                    && paren_depth == 0
                    && bracket_depth == 0 =>
            {
                if fn_eq_header_binds_var(&toks, i, var_name) {
                    if is_do_opener(&toks, i + 1) {
                        pending_do_shadow = true;
                    } else {
                        scopes.push(ScopeFrame {
                            kind: ScopeKind::LineArrow,
                            binding: Some(None),
                            else_tracker: DoEndElseTracker::default(),
                        });
                    }
                }
                at_stmt_start = false;
            }
            Token::Iden(name) if name == var_name => {
                let is_handler_cap = is_do_opener(&toks, i + 1)
                    && i > 0
                    && matches!(
                        &toks[i - 1].item,
                        Token::Iden(kw)
                            if matches!(
                                kw.as_str(),
                                "with" | "handler" | "on-raise" | "on-warn" | "on-effect"
                            )
                    );
                if is_handler_cap {
                    pending_do_shadow = true;
                } else if at_stmt_start
                    && brace_depth == 0
                    && paren_depth == 0
                    && bracket_depth == 0
                {
                    let next_op = toks.get(i + 1).map(|t| &t.item);
                    let is_direct_assign =
                        matches!(next_op, Some(Token::Op(op, _)) if op == "=");
                    let is_inline_typed_assign =
                        if matches!(next_op, Some(Token::Op(op, _)) if op == "::") {
                            // Check whether `=` appears on the same line (not a standalone sig line).
                            let mut j = i + 2;
                            let mut found_eq = false;
                            while let Some(t) = toks.get(j) {
                                if matches!(t.item, Token::Sep) {
                                    break;
                                }
                                if matches!(&t.item, Token::Op(op, _) if op == "=") {
                                    found_eq = true;
                                    break;
                                }
                                j += 1;
                            }
                            found_eq
                        } else {
                            false
                        };
                    if is_direct_assign || is_inline_typed_assign {
                        if let Some(frame) = scopes.last_mut() {
                            frame.binding = Some(Some(tok.span.start()));
                        }
                    }
                }
                at_stmt_start = false;
            }
            _ => {
                at_stmt_start = false;
            }
        }
        i += 1;
    }
    for frame in scopes.iter().rev() {
        if let Some(binding) = frame.binding {
            return binding;
        }
    }
    None
}

/// Checks whether the lambda or match-arm parameter header immediately before
/// `->` at `arrow_idx` binds `var_name` (ignoring type annotations after `::`).
fn arrow_header_binds_var(
    toks: &[crate::common::Spanned<Token>],
    arrow_idx: usize,
    var_name: &str,
) -> bool {
    let mut start = arrow_idx;
    let mut depth = 0usize;
    while start > 0 {
        if is_do_opener(toks, start - 1) || is_end_closer(toks, start - 1) {
            break;
        }
        let prev = &toks[start - 1].item;
        match prev {
            Token::Close(Delim::Paren | Delim::Curly | Delim::Square) => {
                depth += 1;
                start -= 1;
            }
            Token::Open(Delim::Paren | Delim::Curly | Delim::Square) => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                start -= 1;
            }
            Token::Sep => break,
            Token::Op(op, _) if depth == 0 && matches!(op.as_str(), "=" | "|" | "->" | ",") => {
                break;
            }
            _ => {
                start -= 1;
            }
        }
    }
    pattern_tokens_bind_var(toks, start, arrow_idx, var_name)
}

/// Checks whether a statement-start function-equation clause
/// (`f pat1 pat2 [if|where guard] = ...`) whose `=` sits at `eq_idx` binds
/// `var_name` in its parameter patterns.
fn fn_eq_header_binds_var(
    toks: &[crate::common::Spanned<Token>],
    eq_idx: usize,
    var_name: &str,
) -> bool {
    let mut stmt_start = eq_idx;
    let mut depth = 0usize;
    while stmt_start > 0 {
        if depth == 0 && (is_do_opener(toks, stmt_start - 1) || is_end_closer(toks, stmt_start - 1))
        {
            break;
        }
        match &toks[stmt_start - 1].item {
            Token::Close(Delim::Paren | Delim::Curly | Delim::Square) => {
                depth += 1;
                stmt_start -= 1;
            }
            Token::Open(Delim::Paren | Delim::Curly | Delim::Square) => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
                stmt_start -= 1;
            }
            Token::Sep if depth == 0 => break,
            Token::Op(op, _) if depth == 0 && matches!(op.as_str(), "=" | "|" | "->") => break,
            _ => {
                stmt_start -= 1;
            }
        }
    }
    if stmt_start + 1 >= eq_idx {
        return false;
    }
    let Some(Token::Iden(fn_name)) = toks.get(stmt_start).map(|t| &t.item) else {
        return false;
    };
    if matches!(
        fn_name.as_str(),
        "mut"
            | "type"
            | "record"
            | "opaque"
            | "trait"
            | "impl"
            | "effect"
            | "use"
            | "macro"
            | "if"
            | "else"
            | "match"
            | "handle"
            | "handler"
            | "restart"
            | "on-raise"
            | "on-warn"
            | "on-effect"
            | "on-restart"
            | "when"
            | "unless"
            | "when-match"
            | "if-let"
            | "return"
            | "raise"
            | "warn"
            | "defer"
            | "for"
            | "while"
            | "mod"
            | "quote"
    ) {
        return false;
    }
    if matches!(
        toks.get(stmt_start + 1).map(|t| &t.item),
        Some(Token::Op(op, _)) if op == "::"
    ) {
        return false;
    }
    pattern_tokens_bind_var(toks, stmt_start + 1, eq_idx, var_name)
}

/// Scans pattern tokens in `start..end`, skipping `:: Type` annotations,
/// stopping at `if` / `where` guard clauses at depth 0, and skipping explicit
/// record field labels (`{ field = pat }`).
fn pattern_tokens_bind_var(
    toks: &[crate::common::Spanned<Token>],
    start: usize,
    end: usize,
    var_name: &str,
) -> bool {
    let mut j = start;
    let mut in_type_ann = false;
    let mut ann_depth = 0usize;
    let mut pat_depth = 0usize;
    while j < end {
        match &toks[j].item {
            Token::Op(op, _) if op == "::" => {
                in_type_ann = true;
                ann_depth = 0;
            }
            Token::Open(_) if in_type_ann => {
                ann_depth += 1;
            }
            Token::Close(_) if in_type_ann => {
                if ann_depth == 0 {
                    in_type_ann = false;
                    pat_depth = pat_depth.saturating_sub(1);
                } else {
                    ann_depth -= 1;
                }
            }
            Token::Op(op, _) if in_type_ann && ann_depth == 0 && op == "," => {
                in_type_ann = false;
            }
            Token::Open(_) if !in_type_ann => {
                pat_depth += 1;
            }
            Token::Close(_) if !in_type_ann => {
                pat_depth = pat_depth.saturating_sub(1);
            }
            Token::Iden(kw)
                if ann_depth == 0 && pat_depth == 0 && matches!(kw.as_str(), "if" | "where") =>
            {
                // Everything after `if` / `where` is a guard expression, not a pattern binder.
                break;
            }
            Token::Iden(name) if !in_type_ann && name == var_name => {
                // Skip explicit record-pattern field labels (`{ x = y }`); punned `{ x }` still binds `x`.
                let is_field_label = pat_depth > 0
                    && j + 1 < end
                    && matches!(&toks[j + 1].item, Token::Op(op, _) if op == "=");
                if !is_field_label {
                    return true;
                }
            }
            _ => {}
        }
        j += 1;
    }
    false
}

/// Token-aware lookup for the outermost (paren-depth 0) `can ()` on the line
/// containing `anchor_byte`, ignoring strings, comments, and parenthesized
/// higher-order parameter `can ()` clauses.
fn find_outer_can_unit_span_on_line(text: &str, anchor_byte: usize) -> Option<(usize, usize)> {
    let line_start = text
        .get(..anchor_byte)
        .and_then(|p| p.rfind('\n'))
        .map(|i| i + 1)
        .unwrap_or(0);
    let line_end = text
        .get(anchor_byte..)
        .and_then(|p| p.find('\n'))
        .map(|i| anchor_byte + i)
        .unwrap_or(text.len());
    let line_slice = text.get(line_start..line_end)?;
    let toks = Lexer::lex(Source::named(line_slice, "<quickfix-line>")).ok()?.item;
    let mut paren_depth = 0usize;
    let mut best: Option<(usize, usize)> = None;
    let mut i = 0usize;
    while i < toks.len() {
        match &toks[i].item {
            Token::Open(Delim::Paren) => paren_depth += 1,
            Token::Close(Delim::Paren) => paren_depth = paren_depth.saturating_sub(1),
            Token::Iden(kw) if kw == "can" && paren_depth == 0 => {
                if let Some(t1) = toks.get(i + 1) {
                    if matches!(t1.item, Token::Lit(crate::common::Lit::Unit)) {
                        best = Some((line_start + toks[i].span.start(), line_start + t1.span.end()));
                    } else if let Some(t2) = toks.get(i + 2) {
                        if matches!(t1.item, Token::Open(Delim::Paren))
                            && matches!(t2.item, Token::Close(Delim::Paren))
                        {
                            best = Some((
                                line_start + toks[i].span.start(),
                                line_start + t2.span.end(),
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    best
}
