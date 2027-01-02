//! Incremental persistent evaluation [`Session`] for REPLs and interactive
//! Rust hosts.
//!
//! Unlike naive source-replay REPLs, [`Session`] evaluates each definition
//! **once**, persists its resulting [`Data`] values, mutable binding flags,
//! algebraic effect handles (preserving generative [`EffectId`](crate::common::effect::EffectId)s),
//! and compiled compile-time macros across prompts, and
//! supports Lisp-style interactive condition & restart recovery via
//! [`ResumeSignal`].

use core::fmt;

use crate::{
    common::{
        Closure,
        Data,
        effect::Effect as RaisedEffect,
        Lit,
        FieldRow, InferredType, Scheme, Ty, TyVarId,
        Source, Spanned,
    },
    compat::*,
    compiler::{
        ast_any, ast_contains_effect_or_signal, compile_session_wrapper, typecheck_ast,
        interface::{
            ExternalModuleGrammars, GrammarRuleSchemas, ModuleGrammarSchemas, PortableTypeDef,
            PortableTypeExpr,
        },
        unify::{
            has_std_map_path_exports, opaque_session_value_ty, std_map_path_module_ty,
            SessionModuleSchemes, SessionProvenance, MAX_SESSION_CANONICAL_TYPE_DEFS,
            REPL_STD_MAP_PATH_SOURCE,
        },
        Expander, Lexer, MacroModule, Parser, Reader, Syntax,
    },
    construct::{
        symbol::SharedSymbol,
        tree::{Base, Pattern, TypeDeclBody, UseItems, AST},
    },
    prelude::{
        build_combined_std_source, is_std_source_path, prelude_source, tokens_std_needs, StdNeeds,
    },
    vm::{
        fiber::{Fiber, ResumeSignal, Step},
        trace::Trace,
    },
};

/// Error produced while compiling or evaluating a snippet inside a [`Session`].
#[non_exhaustive]
#[derive(Debug, Clone)]
pub enum SessionError {
    Syntax(Syntax),
    Trace(Trace),
}

const _: () = assert!(core::mem::size_of::<SessionError>() <= 16);

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SessionError::Syntax(s) => write!(f, "{}", s),
            SessionError::Trace(t) => write!(f, "{}", t),
        }
    }
}

impl core::error::Error for SessionError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            SessionError::Syntax(s) => Some(s),
            SessionError::Trace(t) => Some(t),
        }
    }
}

impl From<Syntax> for SessionError {
    fn from(s: Syntax) -> Self {
        SessionError::Syntax(s)
    }
}

impl From<Trace> for SessionError {
    fn from(t: Trace) -> Self {
        SessionError::Trace(t)
    }
}

/// Returns `true` when all delimiters, quotes, grammar blocks, and `do ... end`
/// blocks in `input` are balanced (useful for multi-line REPL prompt continuations).
pub fn is_balanced_input(input: &str) -> bool {
    use crate::{
        compiler::lex::{
            scan_ad_hoc_regex_span, scan_double_quoted_string_end,
            scan_grammar_rule_body_end, scan_single_quoted_string_end,
        },
        construct::token::{DoEndElseTracker, SrcLookaheadCache},
    };

    enum BalanceFrame {
        Paren,
        Other,
        Curly {
            is_nominal: bool,
            at_entry_start: bool,
            after_comma: bool,
        },
        DoEnd(DoEndElseTracker),
    }

    struct DiscardState<'a> {
        base_depth: usize,
        remaining: usize,
        saved_prev_op: Option<&'a str>,
        saved_prev_was_label: bool,
        saved_prev_word: Option<&'a str>,
        saved_expect_grammar_body: bool,
    }

    fn is_op_byte(b: u8) -> bool {
        matches!(
            b,
            b'!' | b'$'
                | b'&'
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'/'
                | b':'
                | b'<'
                | b'='
                | b'>'
                | b'?'
                | b'@'
                | b'^'
                | b'|'
                | b'~'
        )
    }

    fn skip_ws_and_comments(mut s: &str) -> &str {
        loop {
            s = s.trim_start_matches([' ', '\t', '\r', '\n']);
            if s.starts_with(";;") {
                if let Some(nl) = s.find('\n') {
                    s = &s[nl + 1..];
                } else {
                    return "";
                }
            } else {
                return s;
            }
        }
    }

    fn starts_with_tight_field(s: &str) -> bool {
        let Some(after_dot) = s.strip_prefix('.') else {
            return false;
        };
        if after_dot.starts_with('.') {
            return false;
        }
        after_dot
            .chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_' || c.is_ascii_digit())
    }

    fn mark_curly_entry_non_start(delim_stack: &mut [BalanceFrame]) {
        if let Some(BalanceFrame::Curly {
            at_entry_start,
            after_comma,
            ..
        }) = delim_stack.last_mut()
        {
            *at_entry_start = false;
            *after_comma = false;
        }
    }

    fn complete_discard_at_base<'a>(
        discard_stack: &mut Vec<DiscardState<'a>>,
        delim_len: usize,
        rest_after: &str,
        prev_op: &mut Option<&'a str>,
        prev_was_label: &mut bool,
        prev_word: &mut Option<&'a str>,
        expect_grammar_body: &mut bool,
    ) {
        if starts_with_tight_field(rest_after) {
            return;
        }
        if let Some(top) = discard_stack.last_mut() {
            if top.base_depth == delim_len {
                top.remaining = top.remaining.saturating_sub(1);
                if top.remaining == 0 {
                    let done = discard_stack.pop().unwrap();
                    *prev_op = done.saved_prev_op;
                    *prev_was_label = done.saved_prev_was_label;
                    *prev_word = done.saved_prev_word;
                    *expect_grammar_body = done.saved_expect_grammar_body;
                } else {
                    *prev_op = None;
                    *prev_was_label = false;
                    *prev_word = None;
                    *expect_grammar_body = false;
                }
            }
        }
    }

    let bytes = input.as_bytes();
    let mut delim_stack: Vec<BalanceFrame> = Vec::new();
    let mut discard_stack: Vec<DiscardState<'_>> = Vec::new();
    let mut src_lookahead_cache = SrcLookaheadCache::default();
    let mut overall_depth: isize = 0;
    let mut i = 0usize;
    let mut prev_op: Option<&str> = None;
    let mut prev_was_label = false;
    let mut prev_word: Option<&str> = None;
    let mut expect_grammar_body = false;

    // Skip a POSIX `#!...` executable script shebang on line 1.
    if input.starts_with("#!") {
        if let Some(nl_off) = input.find('\n') {
            i = nl_off + 1;
        } else {
            return true;
        }
    }

    while let Some(ch) = input[i..].chars().next() {
        let cl = ch.len_utf8();
        let at_discard_base = discard_stack
            .last()
            .is_some_and(|d| d.base_depth == delim_stack.len());

        if ch == '\n' {
            expect_grammar_body = false;
            if !at_discard_base && !matches!(delim_stack.last(), Some(BalanceFrame::Paren)) {
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
            }
            if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                tracker.on_sep();
            }
            i += cl;
            continue;
        }
        if ch == ';' {
            if input[i..].starts_with(";;") {
                expect_grammar_body = false;
                if !at_discard_base && !matches!(delim_stack.last(), Some(BalanceFrame::Paren)) {
                    prev_op = None;
                    prev_was_label = false;
                    prev_word = None;
                }
                if let Some(nl_off) = input[i..].find('\n') {
                    if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_sep();
                    }
                    i += nl_off + 1;
                } else {
                    break;
                }
            } else {
                if at_discard_base {
                    return true;
                }
                expect_grammar_body = false;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_semi();
                }
                i += cl;
            }
            continue;
        }
        if ch == '{' && expect_grammar_body && !at_discard_base {
            match scan_grammar_rule_body_end(input, i) {
                Some(end_off) => {
                    i = end_off;
                    expect_grammar_body = false;
                    prev_op = None;
                    prev_was_label = false;
                    prev_word = None;
                    mark_curly_entry_non_start(&mut delim_stack);
                    if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                    continue;
                }
                None => return false,
            }
        }
        if expect_grammar_body && !at_discard_base && input[i..].starts_with(":sym<") {
            let mut sym_end = i + 5;
            while sym_end < bytes.len() && bytes[sym_end] != b'>' && bytes[sym_end] != b'\n' {
                sym_end += 1;
            }
            if sym_end < bytes.len() && bytes[sym_end] == b'>' {
                i = sym_end + 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                mark_curly_entry_non_start(&mut delim_stack);
                continue;
            }
        }
        if ch == '#' {
            if input[i..].starts_with("#_") {
                if let Some(top) = discard_stack.last_mut() {
                    if top.base_depth == delim_stack.len() {
                        top.remaining = top.remaining.saturating_add(1);
                    } else {
                        discard_stack.push(DiscardState {
                            base_depth: delim_stack.len(),
                            remaining: 1,
                            saved_prev_op: prev_op,
                            saved_prev_was_label: prev_was_label,
                            saved_prev_word: prev_word,
                            saved_expect_grammar_body: expect_grammar_body,
                        });
                    }
                } else {
                    discard_stack.push(DiscardState {
                        base_depth: delim_stack.len(),
                        remaining: 1,
                        saved_prev_op: prev_op,
                        saved_prev_was_label: prev_was_label,
                        saved_prev_word: prev_word,
                        saved_expect_grammar_body: expect_grammar_body,
                    });
                }
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                expect_grammar_body = false;
                i += 2;
                continue;
            }
            if input[i..].starts_with("#{") {
                if !at_discard_base {
                    mark_curly_entry_non_start(&mut delim_stack);
                }
                delim_stack.push(BalanceFrame::Other);
                overall_depth += 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                i += 2;
                continue;
            }
            if input[i..].starts_with("#(") {
                if !at_discard_base {
                    mark_curly_entry_non_start(&mut delim_stack);
                }
                delim_stack.push(BalanceFrame::Paren);
                overall_depth += 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                i += 2;
                continue;
            }
            // Any other `#` (including `#;` or bare `#`) is an immediate lex
            // error in `Lexer`, so submit the buffer right away rather than
            // letting a following `;` swallow tokens such as `end` as a comment.
            return true;
        }
        if ch == '"' {
            match scan_double_quoted_string_end(input, i, bytes.len()) {
                Some(end_off) => {
                    i = end_off;
                    if at_discard_base {
                        complete_discard_at_base(
                            &mut discard_stack,
                            delim_stack.len(),
                            &input[i..],
                            &mut prev_op,
                            &mut prev_was_label,
                            &mut prev_word,
                            &mut expect_grammar_body,
                        );
                    } else {
                        prev_op = None;
                        prev_was_label = false;
                        prev_word = None;
                        mark_curly_entry_non_start(&mut delim_stack);
                        if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                            tracker.on_nested_group_complete();
                        }
                    }
                    continue;
                }
                None => return false,
            }
        }
        if ch == '\'' {
            match scan_single_quoted_string_end(input, i, bytes.len()) {
                Some(end_off) => {
                    i = end_off;
                    if at_discard_base {
                        complete_discard_at_base(
                            &mut discard_stack,
                            delim_stack.len(),
                            &input[i..],
                            &mut prev_op,
                            &mut prev_was_label,
                            &mut prev_word,
                            &mut expect_grammar_body,
                        );
                    } else {
                        prev_op = None;
                        prev_was_label = false;
                        prev_word = None;
                        mark_curly_entry_non_start(&mut delim_stack);
                        if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                            tracker.on_nested_group_complete();
                        }
                    }
                    continue;
                }
                None => return false,
            }
        }
        if ch == '/' {
            if let Some(end_opt) = scan_ad_hoc_regex_span(input, i) {
                match end_opt {
                    Some(end_off) => {
                        i = end_off;
                        if at_discard_base {
                            complete_discard_at_base(
                                &mut discard_stack,
                                delim_stack.len(),
                                &input[i..],
                                &mut prev_op,
                                &mut prev_was_label,
                                &mut prev_word,
                                &mut expect_grammar_body,
                            );
                        } else {
                            prev_op = None;
                            prev_was_label = false;
                            prev_word = None;
                            mark_curly_entry_non_start(&mut delim_stack);
                            if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                                tracker.on_nested_group_complete();
                            }
                        }
                        continue;
                    }
                    None => return false,
                }
            }
        }
        if ch == ':'
            && input[i + cl..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
        {
            i += cl;
            while let Some(c) = input[i..].chars().next() {
                if c.is_alphanumeric() || matches!(c, '_' | '-' | '/') {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            if at_discard_base {
                complete_discard_at_base(
                    &mut discard_stack,
                    delim_stack.len(),
                    &input[i..],
                    &mut prev_op,
                    &mut prev_was_label,
                    &mut prev_word,
                    &mut expect_grammar_body,
                );
            } else {
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                mark_curly_entry_non_start(&mut delim_stack);
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
            }
            continue;
        }
        if ch == '%' {
            i += cl;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if at_discard_base {
                complete_discard_at_base(
                    &mut discard_stack,
                    delim_stack.len(),
                    &input[i..],
                    &mut prev_op,
                    &mut prev_was_label,
                    &mut prev_word,
                    &mut expect_grammar_body,
                );
            } else {
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                mark_curly_entry_non_start(&mut delim_stack);
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
            }
            continue;
        }
        if ch.is_ascii_digit() {
            i += cl;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            if at_discard_base {
                complete_discard_at_base(
                    &mut discard_stack,
                    delim_stack.len(),
                    &input[i..],
                    &mut prev_op,
                    &mut prev_was_label,
                    &mut prev_word,
                    &mut expect_grammar_body,
                );
            } else {
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
                mark_curly_entry_non_start(&mut delim_stack);
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_nested_group_complete();
                }
            }
            continue;
        }
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += cl;
            while let Some(c) = input[i..].chars().next() {
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let word = &input[start..i];
            let after_dot = prev_op == Some(".");
            let rest = input[i..].trim_start_matches([' ', '\t', '\r']);
            let next_is_eq =
                rest.starts_with('=') && !rest.as_bytes().get(1).is_some_and(|&b| is_op_byte(b));
            let next_is_colon = rest.starts_with("::")
                && !rest.as_bytes().get(2).is_some_and(|&b| is_op_byte(b));
            let next_is_field_op = next_is_eq || next_is_colon;
            if at_discard_base {
                if word == "do" && !after_dot {
                    delim_stack.push(BalanceFrame::DoEnd(DoEndElseTracker::default()));
                    overall_depth += 1;
                    prev_op = None;
                    prev_was_label = false;
                    prev_word = None;
                    continue;
                }
                if word == "end" && !after_dot {
                    // Malformed `#_ end`: cancel discard so `end` still decrements balance.
                    let done = discard_stack.pop().unwrap();
                    prev_op = done.saved_prev_op;
                    prev_was_label = done.saved_prev_was_label;
                    prev_word = done.saved_prev_word;
                    expect_grammar_body = done.saved_expect_grammar_body;
                } else if word == "pub" && prev_op == Some("@") && rest.starts_with('{') {
                    prev_op = None;
                    prev_was_label = false;
                    prev_word = Some(word);
                    continue;
                } else if ch.is_uppercase() && rest.starts_with('{') {
                    // `#_ Name { ... }` discards both the label and its same-line record body.
                    prev_op = None;
                    prev_was_label = true;
                    prev_word = Some(word);
                    continue;
                } else {
                    complete_discard_at_base(
                        &mut discard_stack,
                        delim_stack.len(),
                        &input[i..],
                        &mut prev_op,
                        &mut prev_was_label,
                        &mut prev_word,
                        &mut expect_grammar_body,
                    );
                    continue;
                }
            }
            if !after_dot
                && matches!(word, "token" | "rule" | "regex")
                && !next_is_field_op
                && !rest.starts_with("->")
            {
                expect_grammar_body = true;
                while input[i..].starts_with(':') && !input[i..].starts_with(":sym") {
                    let mut j = i + 1;
                    while let Some(c) = input[j..].chars().next() {
                        if c.is_ascii_alphabetic() {
                            j += c.len_utf8();
                        } else {
                            break;
                        }
                    }
                    if j == i + 1 {
                        break;
                    }
                    i = j;
                }
            }
            let rest = input[i..].trim_start_matches([' ', '\t', '\r']);
            let next_is_eq =
                rest.starts_with('=') && !rest.as_bytes().get(1).is_some_and(|&b| is_op_byte(b));
            let next_is_colon = rest.starts_with("::")
                && !rest.as_bytes().get(2).is_some_and(|&b| is_op_byte(b));
            let next_is_comma = rest.starts_with(',');
            let next_is_close_curly = rest.starts_with('}');
            let next_is_sep = rest.starts_with('\n') || rest.starts_with(";;");
            let next_is_sep_or_eof = rest.is_empty() || next_is_sep;
            let next_is_field_op = next_is_eq || next_is_colon;
            if word == "do" || word == "end" {
                let after_rule_kw = matches!(prev_word, Some("token" | "rule" | "regex"))
                    && (rest.starts_with('{')
                        || rest.starts_with('(')
                        || rest.starts_with(":sym")
                        || (rest.starts_with('/') && scan_ad_hoc_regex_span(rest, 0).is_some()));
                // Mirror `Reader::is_do_opener` and `Reader::is_end_closer_at` so field
                // punning (`{ do, end }`, `Record { do }`, `Record { ..r, end }`), record
                // field bindings/types, dot access (`r.do`, `.end`), and `do = ...` / `end = ...`
                // never desynchronize REPL multi-line buffering.
                let curly_exempt = match delim_stack.last() {
                    Some(BalanceFrame::Curly {
                        is_nominal,
                        at_entry_start,
                        after_comma,
                    }) => {
                        next_is_colon
                            || (*at_entry_start && next_is_comma)
                            || ((*is_nominal || *after_comma)
                                && *at_entry_start
                                && if word == "do" {
                                    next_is_close_curly
                                        || (next_is_sep
                                            && skip_ws_and_comments(rest).starts_with('}'))
                                } else {
                                    next_is_close_curly || next_is_sep_or_eof
                                })
                    }
                    _ => false,
                };
                let is_exempt = after_dot || after_rule_kw || next_is_eq || curly_exempt;
                if !is_exempt {
                    if word == "do" {
                        let is_chain = match delim_stack.last_mut() {
                            Some(BalanceFrame::DoEnd(tracker)) => tracker.resolve_do_in_src(
                                input,
                                i,
                                input.len(),
                                &mut src_lookahead_cache,
                            ),
                            _ => false,
                        };
                        if !is_chain {
                            mark_curly_entry_non_start(&mut delim_stack);
                            delim_stack.push(BalanceFrame::DoEnd(DoEndElseTracker::default()));
                            overall_depth += 1;
                        }
                    } else {
                        let _ = delim_stack.pop();
                        overall_depth -= 1;
                        let closed_discard = discard_stack
                            .last()
                            .is_some_and(|d| d.base_depth == delim_stack.len());
                        if closed_discard {
                            complete_discard_at_base(
                                &mut discard_stack,
                                delim_stack.len(),
                                &input[i..],
                                &mut prev_op,
                                &mut prev_was_label,
                                &mut prev_word,
                                &mut expect_grammar_body,
                            );
                            continue;
                        }
                        if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                            tracker.on_nested_group_complete();
                        }
                    }
                } else {
                    mark_curly_entry_non_start(&mut delim_stack);
                    if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_word(word, after_dot, next_is_field_op);
                    }
                }
            } else {
                mark_curly_entry_non_start(&mut delim_stack);
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    if ch.is_uppercase() {
                        tracker.on_atom();
                    } else {
                        tracker.on_word(word, after_dot, next_is_field_op);
                    }
                }
            }
            prev_op = None;
            prev_was_label = ch.is_uppercase();
            prev_word = if !after_dot { Some(word) } else { None };
            continue;
        }
        match ch {
            '{' => {
                let is_nominal = prev_was_label;
                if !at_discard_base {
                    mark_curly_entry_non_start(&mut delim_stack);
                }
                delim_stack.push(BalanceFrame::Curly {
                    is_nominal,
                    at_entry_start: true,
                    after_comma: false,
                });
                overall_depth += 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
            }
            '(' => {
                if !at_discard_base {
                    mark_curly_entry_non_start(&mut delim_stack);
                }
                delim_stack.push(BalanceFrame::Paren);
                overall_depth += 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
            }
            '[' => {
                if !at_discard_base {
                    mark_curly_entry_non_start(&mut delim_stack);
                }
                delim_stack.push(BalanceFrame::Other);
                overall_depth += 1;
                prev_op = None;
                prev_was_label = false;
                prev_word = None;
            }
            ')' | '}' | ']' => {
                if at_discard_base {
                    // Malformed closing delimiter directly after `#_`: cancel discard.
                    let done = discard_stack.pop().unwrap();
                    prev_op = done.saved_prev_op;
                    prev_was_label = done.saved_prev_was_label;
                    prev_word = done.saved_prev_word;
                    expect_grammar_body = done.saved_expect_grammar_body;
                }
                delim_stack.pop();
                overall_depth -= 1;
                let closed_discard = discard_stack
                    .last()
                    .is_some_and(|d| d.base_depth == delim_stack.len());
                if closed_discard {
                    complete_discard_at_base(
                        &mut discard_stack,
                        delim_stack.len(),
                        &input[i + cl..],
                        &mut prev_op,
                        &mut prev_was_label,
                        &mut prev_word,
                        &mut expect_grammar_body,
                    );
                } else {
                    if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_nested_group_complete();
                    }
                    prev_op = None;
                    prev_was_label = false;
                    prev_word = None;
                }
            }
            ',' => {
                if at_discard_base {
                    complete_discard_at_base(
                        &mut discard_stack,
                        delim_stack.len(),
                        &input[i + cl..],
                        &mut prev_op,
                        &mut prev_was_label,
                        &mut prev_word,
                        &mut expect_grammar_body,
                    );
                } else {
                    if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                        tracker.on_op(",");
                    }
                    if let Some(BalanceFrame::Curly {
                        at_entry_start,
                        after_comma,
                        ..
                    }) = delim_stack.last_mut()
                    {
                        *at_entry_start = true;
                        *after_comma = true;
                    }
                    prev_op = Some(",");
                    prev_was_label = false;
                    prev_word = None;
                }
            }
            _ if ch.is_ascii() && is_op_byte(ch as u8) => {
                let start = i;
                i += 1;
                while i < bytes.len() && is_op_byte(bytes[i]) {
                    i += 1;
                }
                let op = &input[start..i];
                if at_discard_base {
                    let is_attached_prefix = matches!(op, "-" | "+" | "." | "..")
                        && input[i..]
                            .chars()
                            .next()
                            .is_some_and(|c| !c.is_whitespace() && c != ';');
                    let is_at_prefix = op == "@"
                        && input[i..]
                            .chars()
                            .next()
                            .is_some_and(|c| !c.is_whitespace() && c != ';');
                    if is_attached_prefix || is_at_prefix {
                        prev_op = Some(op);
                        prev_was_label = false;
                        prev_word = None;
                    } else {
                        complete_discard_at_base(
                            &mut discard_stack,
                            delim_stack.len(),
                            &input[i..],
                            &mut prev_op,
                            &mut prev_was_label,
                            &mut prev_word,
                            &mut expect_grammar_body,
                        );
                    }
                    continue;
                }
                mark_curly_entry_non_start(&mut delim_stack);
                if let Some(BalanceFrame::DoEnd(tracker)) = delim_stack.last_mut() {
                    tracker.on_op_with_spacing(
                        op,
                        crate::construct::token::src_op_spacing(input, 0, start, i, input.len()),
                    );
                }
                prev_op = Some(op);
                prev_was_label = false;
                prev_word = None;
                continue;
            }
            _ => {
                if !ch.is_whitespace() {
                    if at_discard_base {
                        complete_discard_at_base(
                            &mut discard_stack,
                            delim_stack.len(),
                            &input[i + cl..],
                            &mut prev_op,
                            &mut prev_was_label,
                            &mut prev_word,
                            &mut expect_grammar_body,
                        );
                    } else {
                        mark_curly_entry_non_start(&mut delim_stack);
                        prev_op = None;
                        prev_was_label = false;
                        prev_word = None;
                    }
                }
            }
        }
        i += cl;
    }

    overall_depth <= 0
}

/// Default VM instruction step budget used by [`Session::sandbox`].
pub const SESSION_SANDBOX_STEPS: usize = 5_000_000;

fn portable_type_def_qname(def: &PortableTypeDef) -> &str {
    match def {
        PortableTypeDef::Adt(adt) => &adt.qualified_name,
        PortableTypeDef::Record(rec) => &rec.qualified_name,
        PortableTypeDef::Alias { qualified_name, .. } => qualified_name,
        PortableTypeDef::Contract { qualified_name, .. } => qualified_name,
    }
}

fn portable_type_def_is_sealed(def: &PortableTypeDef) -> bool {
    match def {
        PortableTypeDef::Adt(adt) => adt.is_opaque && adt.sealed,
        PortableTypeDef::Record(rec) => rec.is_opaque && rec.sealed,
        PortableTypeDef::Alias { .. } | PortableTypeDef::Contract { .. } => false,
    }
}

fn seal_portable_type_def(def: &PortableTypeDef) -> Option<PortableTypeDef> {
    use crate::compiler::interface::{PortableAdtDef, PortableRecordDef};
    match def {
        PortableTypeDef::Record(rec) => Some(PortableTypeDef::Record(PortableRecordDef {
            name: rec.name.clone(),
            qualified_name: rec.qualified_name.clone(),
            param_count: rec.param_count,
            fields: Vec::new(),
            defaults: BTreeMap::new(),
            is_opaque: true,
            sealed: true,
            contract_field_name: None,
        })),
        PortableTypeDef::Adt(adt) => Some(PortableTypeDef::Adt(PortableAdtDef {
            name: adt.name.clone(),
            qualified_name: adt.qualified_name.clone(),
            param_count: adt.param_count,
            constructors: BTreeMap::new(),
            ctor_order: Vec::new(),
            is_opaque: true,
            sealed: true,
        })),
        PortableTypeDef::Alias { .. } | PortableTypeDef::Contract { .. } => None,
    }
}

/// Cumulative step budget shared across retirement/dangling-type-def fixpoint
/// sweeps so pathological alias/record chains fail closed in bounded time.
const MAX_SWEEP_STEPS: usize = 32_768;

/// Session-wide cap on persisted `env_type_defs` entries (aligned with
/// `MAX_SESSION_CANONICAL_TYPE_DEFS`) preventing unbounded growth across prompts.
const MAX_SESSION_ENV_TYPE_DEFS: usize = 512;

/// Session-wide cap on persisted grammar-schema entries across prompts.
const MAX_SESSION_GRAMMAR_SCHEMAS: usize = 512;

/// Session-wide aggregate structural cost cap across all persisted grammar and
/// module schemas (plus any defining-site snapshots pinned by `decl_sources`),
/// preventing unbounded retention across multi-prompt sessions.
const MAX_SESSION_GRAMMAR_SCHEMA_COST: usize =
    crate::compiler::interface::MAX_GRAMMAR_SCHEMA_BUDGET * 2;

/// Iteratively checks whether a post-expansion `TokenTree` contains any
/// `actions` identifier token (the only form whose parsed AST depends on
/// external grammar schemas).
fn token_tree_contains_actions(root: &Spanned<crate::construct::token::TokenTree>) -> bool {
    use crate::construct::token::TokenTree;
    let mut stack: Vec<&TokenTree> = vec![&root.item];
    while let Some(node) = stack.pop() {
        match node {
            TokenTree::Iden(s) if s == "actions" => return true,
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                for line in lines {
                    for tok in &line.item {
                        stack.push(&tok.item);
                    }
                }
            }
            TokenTree::Form(items)
            | TokenTree::FnForm(items)
            | TokenTree::List(items)
            | TokenTree::Set(items) => {
                for tok in items {
                    stack.push(&tok.item);
                }
            }
            TokenTree::Lit(_)
            | TokenTree::Iden(_)
            | TokenTree::Label(_)
            | TokenTree::Op(_, _)
            | TokenTree::Placeholder(_) => {}
        }
    }
    false
}

/// Iteratively collects all identifier and label names referenced in a
/// post-expansion `TokenTree` so defining-site declaration snapshots retain
/// only the top-level grammars and modules actually mentioned by that prompt.
fn collect_token_tree_idents(root: &Spanned<crate::construct::token::TokenTree>) -> HashSet<&str> {
    use crate::construct::token::TokenTree;
    let mut out = HashSet::new();
    let mut stack: Vec<&TokenTree> = vec![&root.item];
    while let Some(node) = stack.pop() {
        match node {
            TokenTree::Iden(s) | TokenTree::Label(s) => {
                out.insert(s.as_str());
            }
            TokenTree::Block(lines) | TokenTree::Brace(lines) => {
                for line in lines {
                    for tok in &line.item {
                        stack.push(&tok.item);
                    }
                }
            }
            TokenTree::Form(items)
            | TokenTree::FnForm(items)
            | TokenTree::List(items)
            | TokenTree::Set(items) => {
                for tok in items {
                    stack.push(&tok.item);
                }
            }
            TokenTree::Lit(_) | TokenTree::Op(_, _) | TokenTree::Placeholder(_) => {}
        }
    }
    out
}

fn is_canonical_builtin_type_def(qname: &str, ptdef: &PortableTypeDef) -> bool {
    !qname.contains(crate::common::NOMINAL_PROVENANCE_SEP)
        && !matches!(
            ptdef,
            PortableTypeDef::Contract { .. }
                | PortableTypeDef::Record(crate::compiler::interface::PortableRecordDef {
                    contract_field_name: Some(_),
                    ..
                })
        )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SweepCheck {
    Clean,
    Dangling,
    BudgetExceeded,
}

fn portable_type_def_has_missing_qname(
    def: &PortableTypeDef,
    live_qnames: &HashSet<&str>,
    steps: &mut usize,
    max_steps: usize,
) -> SweepCheck {
    *steps = steps.saturating_add(1);
    if *steps > max_steps {
        return SweepCheck::BudgetExceeded;
    }
    let mut stack: Vec<&PortableTypeExpr> = Vec::new();
    match def {
        PortableTypeDef::Adt(adt) => {
            if adt.is_opaque && adt.sealed {
                return SweepCheck::Clean;
            }
            for payload in adt.constructors.values().flatten() {
                *steps = steps.saturating_add(1);
                if *steps > max_steps {
                    return SweepCheck::BudgetExceeded;
                }
                stack.push(payload);
            }
        }
        PortableTypeDef::Record(rec) => {
            if rec.is_opaque && rec.sealed {
                return SweepCheck::Clean;
            }
            let next_steps = steps.saturating_add(rec.fields.len());
            if next_steps > max_steps {
                *steps = next_steps;
                return SweepCheck::BudgetExceeded;
            }
            *steps = next_steps;
            for (_, fte) in &rec.fields {
                stack.push(fte);
            }
        }
        PortableTypeDef::Alias { target, .. } => stack.push(target),
        PortableTypeDef::Contract { base, .. } => stack.push(base),
    }
    while let Some(cur) = stack.pop() {
        *steps = steps.saturating_add(1);
        if *steps > max_steps {
            return SweepCheck::BudgetExceeded;
        }
        match cur {
            PortableTypeExpr::Named(name, args) => {
                if name.contains(crate::common::NOMINAL_PROVENANCE_SEP)
                    && name != crate::compiler::unify::STD_MAP_PATH_MODULE_TY_NAME
                    && name != crate::compiler::unify::OPAQUE_SESSION_VALUE_TY_NAME
                    && !crate::common::is_reserved_builtin_type_name(
                        crate::common::nominal_display_name(name),
                    )
                    && !live_qnames.contains(name.as_str())
                {
                    return SweepCheck::Dangling;
                }
                let next_steps = steps.saturating_add(args.len());
                if next_steps > max_steps {
                    *steps = next_steps;
                    return SweepCheck::BudgetExceeded;
                }
                *steps = next_steps;
                for a in args {
                    stack.push(a);
                }
            }
            PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => stack.push(e),
            PortableTypeExpr::Tuple(xs)
            | PortableTypeExpr::Union(xs)
            | PortableTypeExpr::Intersection(xs) => {
                let next_steps = steps.saturating_add(xs.len());
                if next_steps > max_steps {
                    *steps = next_steps;
                    return SweepCheck::BudgetExceeded;
                }
                *steps = next_steps;
                for x in xs {
                    stack.push(x);
                }
            }
            PortableTypeExpr::Record { fields, .. } => {
                let next_steps = steps.saturating_add(fields.len());
                if next_steps > max_steps {
                    *steps = next_steps;
                    return SweepCheck::BudgetExceeded;
                }
                *steps = next_steps;
                for (_, fte) in fields {
                    stack.push(fte);
                }
            }
            PortableTypeExpr::Function { arg, ret, .. } => {
                stack.push(arg);
                stack.push(ret);
            }
            PortableTypeExpr::Constrained {
                constraints,
                has_fields,
                ty,
            } => {
                let next_steps = steps
                    .saturating_add(constraints.len())
                    .saturating_add(has_fields.len());
                if next_steps > max_steps {
                    *steps = next_steps;
                    return SweepCheck::BudgetExceeded;
                }
                *steps = next_steps;
                for hf in has_fields {
                    let f_steps = steps.saturating_add(hf.fields.len());
                    if f_steps > max_steps {
                        *steps = f_steps;
                        return SweepCheck::BudgetExceeded;
                    }
                    *steps = f_steps;
                    for (_, fte) in &hf.fields {
                        stack.push(fte);
                    }
                }
                stack.push(ty);
            }
            PortableTypeExpr::Unit
            | PortableTypeExpr::Int
            | PortableTypeExpr::Float
            | PortableTypeExpr::Bool
            | PortableTypeExpr::String
            | PortableTypeExpr::Wildcard
            | PortableTypeExpr::Var(_)
            | PortableTypeExpr::Never
            | PortableTypeExpr::LitBool(_)
            | PortableTypeExpr::LitInt(_)
            | PortableTypeExpr::LitString(_)
            | PortableTypeExpr::LitKeyword(_) => {}
        }
    }
    SweepCheck::Clean
}

fn fail_closed_seal_or_evict_type_defs(
    env_type_defs: &mut BTreeMap<String, PortableTypeDef>,
    env_canonical_type_defs: &mut BTreeMap<String, PortableTypeDef>,
) -> bool {
    let mut changed = false;
    let mut evict_env: Vec<(String, String)> = Vec::new();
    let mut seal_env: Vec<(String, String, PortableTypeDef)> = Vec::new();
    for (local_name, ptdef) in env_type_defs.iter() {
        if portable_type_def_is_sealed(ptdef) {
            continue;
        }
        let qname = portable_type_def_qname(ptdef).to_string();
        if let Some(stub) = seal_portable_type_def(ptdef) {
            seal_env.push((local_name.clone(), qname, stub));
        } else {
            evict_env.push((local_name.clone(), qname));
        }
    }
    for (local_name, qname) in evict_env {
        env_type_defs.remove(&local_name);
        env_canonical_type_defs.remove(&qname);
        changed = true;
    }
    for (local_name, qname, stub) in seal_env {
        env_type_defs.insert(local_name, stub.clone());
        if env_canonical_type_defs.contains_key(&qname) {
            env_canonical_type_defs.insert(qname, stub);
        }
        changed = true;
    }
    let mut evict_canon: Vec<String> = Vec::new();
    let mut seal_canon: Vec<(String, PortableTypeDef)> = Vec::new();
    for (qname, ptdef) in env_canonical_type_defs.iter() {
        if portable_type_def_is_sealed(ptdef) {
            continue;
        }
        if let Some(stub) = seal_portable_type_def(ptdef) {
            seal_canon.push((qname.clone(), stub));
        } else {
            evict_canon.push(qname.clone());
        }
    }
    for qname in evict_canon {
        env_canonical_type_defs.remove(&qname);
        changed = true;
    }
    for (qname, stub) in seal_canon {
        env_canonical_type_defs.insert(qname, stub);
        changed = true;
    }
    changed
}

fn sweep_dangling_type_defs_maps(
    active_contract_qnames: &[&str],
    env_type_defs: &mut BTreeMap<String, PortableTypeDef>,
    env_canonical_type_defs: &mut BTreeMap<String, PortableTypeDef>,
    steps: &mut usize,
    max_steps: usize,
) -> (bool, bool) {
    let mut changed = false;
    loop {
        let base_cost = 1usize
            .saturating_add(active_contract_qnames.len())
            .saturating_add(env_canonical_type_defs.len())
            .saturating_add(env_type_defs.len());
        *steps = steps.saturating_add(base_cost);
        if *steps > max_steps {
            let fc = fail_closed_seal_or_evict_type_defs(env_type_defs, env_canonical_type_defs);
            return (changed || fc, true);
        }

        let live_qnames: HashSet<&str> = active_contract_qnames
            .iter()
            .copied()
            .chain(env_canonical_type_defs.keys().map(String::as_str))
            .chain(env_type_defs.values().map(portable_type_def_qname))
            .collect();

        let mut evict_env: Vec<(String, String)> = Vec::new();
        let mut seal_env: Vec<(String, String, PortableTypeDef)> = Vec::new();
        for (local_name, ptdef) in env_type_defs.iter() {
            match portable_type_def_has_missing_qname(ptdef, &live_qnames, steps, max_steps) {
                SweepCheck::Clean => {}
                SweepCheck::Dangling => {
                    let qname = portable_type_def_qname(ptdef).to_string();
                    if let Some(stub) = seal_portable_type_def(ptdef) {
                        seal_env.push((local_name.clone(), qname, stub));
                    } else {
                        evict_env.push((local_name.clone(), qname));
                    }
                }
                SweepCheck::BudgetExceeded => {
                    let fc =
                        fail_closed_seal_or_evict_type_defs(env_type_defs, env_canonical_type_defs);
                    return (changed || fc, true);
                }
            }
        }

        let mut evict_canon: Vec<String> = Vec::new();
        let mut seal_canon: Vec<(String, PortableTypeDef)> = Vec::new();
        for (qname, ptdef) in env_canonical_type_defs.iter() {
            match portable_type_def_has_missing_qname(ptdef, &live_qnames, steps, max_steps) {
                SweepCheck::Clean => {}
                SweepCheck::Dangling => {
                    if let Some(stub) = seal_portable_type_def(ptdef) {
                        seal_canon.push((qname.clone(), stub));
                    } else {
                        evict_canon.push(qname.clone());
                    }
                }
                SweepCheck::BudgetExceeded => {
                    let fc =
                        fail_closed_seal_or_evict_type_defs(env_type_defs, env_canonical_type_defs);
                    return (changed || fc, true);
                }
            }
        }

        if evict_env.is_empty()
            && seal_env.is_empty()
            && evict_canon.is_empty()
            && seal_canon.is_empty()
        {
            break;
        }
        changed = true;
        for (local_name, qname) in evict_env {
            env_type_defs.remove(&local_name);
            env_canonical_type_defs.remove(&qname);
        }
        for (local_name, qname, stub) in seal_env {
            env_type_defs.insert(local_name, stub.clone());
            if env_canonical_type_defs.contains_key(&qname) {
                env_canonical_type_defs.insert(qname, stub);
            }
        }
        for qname in evict_canon {
            env_canonical_type_defs.remove(&qname);
        }
        for (qname, stub) in seal_canon {
            env_canonical_type_defs.insert(qname, stub);
        }
    }
    (changed, false)
}

#[derive(Debug, Clone)]
struct DeclSourceEntry {
    id: usize,
    expanded: Arc<Spanned<crate::construct::token::TokenTree>>,
    source_text: Arc<str>,
    has_trait: bool,
    constrained_fns: Vec<String>,
    /// Defining-site grammar and module schemas in scope when this declaration
    /// was originally parsed (O(1) `Arc`-shared), keeping historical replay
    /// immune to subsequent shadowing or redefinition of those grammars.
    defining_grammars: Arc<ExternalModuleGrammars>,
}

#[derive(Debug, Clone)]
struct ContractedDeclRecord {
    decl_src_id: usize,
    ordinal: usize,
    pinned_qname: String,
    dep_local_qnames: BTreeMap<String, (String, bool)>,
    ctor_deps: BTreeMap<String, String>,
    canonical_deps: BTreeMap<String, bool>,
    dep_value_names: BTreeSet<String>,
    sealed_stub: Option<PortableTypeDef>,
}

#[derive(Debug, Clone)]
struct ImplDeclRecord {
    decl_src_id: usize,
    ordinal: usize,
    dep_local_qnames: BTreeMap<String, (String, bool)>,
    ctor_deps: BTreeMap<String, String>,
    canonical_deps: BTreeMap<String, bool>,
    dep_value_names: BTreeSet<String>,
}

#[derive(Debug, Clone)]
struct ConstrainedFnRecord {
    decl_src_id: usize,
    ordinal: usize,
    dep_local_qnames: BTreeMap<String, (String, bool)>,
    ctor_deps: BTreeMap<String, String>,
    canonical_deps: BTreeMap<String, bool>,
    dep_value_names: BTreeSet<String>,
}

/// Persistent incremental evaluation environment holding evaluated top-level
/// bindings, explicit `mut` tracking, and compiled compile-time macros.
#[derive(Debug, Clone)]
pub struct Session {
    values: BTreeMap<String, Data>,
    mutable_names: HashSet<String>,
    macros: MacroModule,
    /// Committed declaration prompt sources containing `trait`, active `impl`,
    /// active contracted `TypeDecl`, or constrained polymorphic function
    /// definitions, replayed in chronological order when static checking runs.
    decl_sources: Vec<DeclSourceEntry>,
    /// Monotonic identifier assigned to each committed [`DeclSourceEntry`].
    next_decl_src_id: usize,
    /// Active top-level contracted `TypeDecl`s keyed by local type name,
    /// tracking their pinned canonical provenance, local type dependencies, and
    /// sealed fallback stub used upon retirement.
    active_contracted_decls: BTreeMap<String, ContractedDeclRecord>,
    /// Active top-level `impl` declarations tracked with their referenced local
    /// type provenances so shadowed target types retire stale `impl`s cleanly.
    active_impl_decls: Vec<ImplDeclRecord>,
    /// Active top-level constrained polymorphic functions tracked with their
    /// referenced local type, constructor, canonical type, and outer value
    /// dependencies so shadowed or retired dependencies suspend and retire
    /// stale constrained fns cleanly.
    active_constrained_fns: BTreeMap<String, ConstrainedFnRecord>,
    /// Maps declared ADT constructor names (`"Boxed-Val"`) to their ADT name (`"Boxed"`).
    adt_ctors: HashMap<String, String>,
    /// Trait and trait-method names currently declared in the session.
    trait_bound_names: HashSet<String>,
    /// Constrained polymorphic function names persisted across prompts.
    constrained_fn_names: HashSet<String>,
    /// Whether any boundary contract (`type T = Base where ...`) or `opaque type`
    /// has been declared in this session.
    has_persisted_contracts: bool,
    /// Polymorphic schemes for persisted prelude and session functions so
    /// static trait, contract, and escape-sink checking persists across turns.
    env_schemes: HashMap<String, Scheme>,
    /// Persisted module-export schemes (recursively across nested submodules)
    /// for user-defined `module do ... end` values in the session.
    env_module_schemes: HashMap<String, SessionModuleSchemes>,
    /// Static rule schemas for persisted top-level `grammar` bindings so
    /// subsequent REPL prompts can define `actions Name for Grammar do ... end`.
    env_grammar_schemas: BTreeMap<String, GrammarRuleSchemas>,
    /// Static grammar-schema trees for persisted top-level `mod` bindings so
    /// subsequent REPL prompts can define `actions Name for m.Grammar do ... end`
    /// or import grammars via `use m.{ Grammar }`.
    env_module_grammars: BTreeMap<String, Arc<ModuleGrammarSchemas>>,
    /// Per-binding structural cost cached for every entry in
    /// `env_grammar_schemas` and `env_module_grammars`.
    env_grammar_schema_costs: HashMap<String, usize>,
    /// Running aggregate structural cost across `env_grammar_schemas` and
    /// `env_module_grammars`, bounded by [`MAX_SESSION_GRAMMAR_SCHEMA_COST`].
    env_grammar_total_cost: usize,
    /// Persisted resolved non-contracted top-level and imported types stored as
    /// immutable portable type definitions so subsequent prompts restore exact
    /// types without raw-AST `TypeDecl` replay.
    env_type_defs: BTreeMap<String, PortableTypeDef>,
    /// Supporting provenance-qualified canonical `PortableTypeDef`s referenced
    /// by `env_type_defs`, `env_schemes`, and `env_module_schemes`.
    env_canonical_type_defs: BTreeMap<String, PortableTypeDef>,
    /// Pinned canonical `PortableTypeDef`s for built-in prelude and loaded
    /// `std.*` types (bounded strictly by the fixed finite set of built-in
    /// types; zero user definitions ever enter this map). Always seeded into
    /// `canonical_type_defs` during type checking and immune to user-shadowing
    /// and canonical pruning eviction.
    pinned_builtin_canonical_defs: BTreeMap<String, PortableTypeDef>,
    /// Chronological constructor ownership map (`ctor_name -> winning_adt_qname`)
    /// so lexicographic `BTreeMap` iteration over `env_type_defs` never inverts
    /// constructor shadowing across prompts.
    env_ctor_owners: BTreeMap<String, String>,
    /// Bare unconstrained top-level `effect` declarations persisted across
    /// prompts so subsequent prompts allocate fresh monomorphic `EffectHandle`s
    /// registered in `effect_tag_handles` without polymorphic generalization.
    env_unconstrained_effects: HashSet<String>,
    /// Monotonic counter generating globally disjoint inline-module provenance
    /// tags (`root.m<N>`) across all prompts (reset only in [`Session::clear`]).
    next_local_mod_id: usize,
    /// Monotonic counter generating globally disjoint nested lexical
    /// declaration-scope provenance tags (`root.s<N>`) across all prompts
    /// (reset only in [`Session::clear`]).
    next_decl_scope_id: usize,
    /// Monotonic counter generating globally disjoint top-level REPL type
    /// provenance tags (`root.t<N>`) across all prompts (reset only in
    /// [`Session::clear`]).
    next_top_type_id: usize,
    /// Monotonic counter generating globally disjoint generative `EffectTag` IDs
    /// (`>= 100`) across all prompts (reset in [`Session::clear`] and
    /// [`Session::reset_with_prelude`]).
    next_effect_id: u64,
    /// Committed declaration sources kept purely for zero-execution static
    /// `:type` inference across prompts, paired with the live top-level
    /// function name when the prompt was a single pure function definition.
    type_history: Vec<(Option<String>, Arc<Source>)>,
    /// Names populated by the built-in prelude or lazy `std` modules (excluded
    /// from [`Session::user_bindings`] unless shadowed by user code).
    prelude_names: HashSet<String>,
    /// Unshadowed local names bound to `std.map` nested-path combinators
    /// (`1 = map-get-in`, `2 = map-assoc-in`, `3 = map-update-in`,
    /// `4 = deep-merge`), including renamed aliases (`use std.map.{ get-in as gi }`)
    /// and user module re-exports, so nested-map path typing persists across
    /// REPL prompts.
    std_map_path_names: HashMap<String, u8>,
    /// Ordered pure single-statement top-level user function definitions
    /// (`f = pat -> ...`) tracked so redefining `f` automatically rebinds
    /// dependent REPL functions without replaying any side effects.
    live_fn_defs: Vec<(String, Arc<Source>)>,
    /// Re-entrancy guard while rebinding dependent functions after a live
    /// function redefinition.
    rebind_in_progress: bool,
    /// Optional per-prompt VM instruction step budget.
    step_budget: Option<usize>,
    /// Optional per-prompt VM call-frame depth cap.
    max_frames: Option<usize>,
    /// Optional per-prompt VM heap allocation byte budget.
    memory_budget: Option<usize>,
    /// Whether user-defined compile-time `macro` declarations are permitted.
    allow_user_macros: bool,
}

impl Default for Session {
    fn default() -> Self {
        Session {
            values: BTreeMap::new(),
            mutable_names: HashSet::new(),
            macros: MacroModule::default(),
            decl_sources: Vec::new(),
            next_decl_src_id: 0,
            active_contracted_decls: BTreeMap::new(),
            active_impl_decls: Vec::new(),
            active_constrained_fns: BTreeMap::new(),
            adt_ctors: HashMap::new(),
            trait_bound_names: HashSet::new(),
            constrained_fn_names: HashSet::new(),
            has_persisted_contracts: false,
            env_schemes: HashMap::new(),
            env_module_schemes: HashMap::new(),
            env_grammar_schemas: BTreeMap::new(),
            env_module_grammars: BTreeMap::new(),
            env_grammar_schema_costs: HashMap::new(),
            env_grammar_total_cost: 0,
            env_type_defs: BTreeMap::new(),
            env_canonical_type_defs: BTreeMap::new(),
            pinned_builtin_canonical_defs: BTreeMap::new(),
            env_ctor_owners: BTreeMap::new(),
            env_unconstrained_effects: HashSet::new(),
            next_local_mod_id: 0,
            next_decl_scope_id: 0,
            next_top_type_id: 0,
            next_effect_id: 100,
            type_history: Vec::new(),
            prelude_names: HashSet::new(),
            std_map_path_names: HashMap::new(),
            live_fn_defs: Vec::new(),
            rebind_in_progress: false,
            step_budget: None,
            max_frames: None,
            memory_budget: None,
            allow_user_macros: true,
        }
    }
}

impl Session {
    /// Creates an empty [`Session`] without the standard prelude.
    pub fn new() -> Self {
        Session::default()
    }

    /// Creates a resource-bounded prelude [`Session`] suitable for sandboxed
    /// REPLs and interactive untrusted hosts, enforcing step, frame, and heap
    /// memory budgets while forbidding user-defined compile-time macros.
    pub fn sandbox() -> Result<Self, SessionError> {
        Ok(Session::with_prelude()?
            .with_step_budget(SESSION_SANDBOX_STEPS)
            .with_max_frames(crate::host::SANDBOX_MAX_FRAMES)
            .with_memory_budget(crate::host::SANDBOX_MEMORY_BUDGET)
            .with_macros(false))
    }

    /// Caps VM instruction steps executed per prompt evaluation.
    pub fn with_step_budget(mut self, steps: usize) -> Self {
        self.step_budget = Some(steps);
        self
    }

    /// Caps VM call-stack frame depth per prompt evaluation.
    pub fn with_max_frames(mut self, frames: usize) -> Self {
        self.max_frames = Some(frames);
        self
    }

    /// Caps VM heap allocation growth (in bytes) per prompt evaluation.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.memory_budget = Some(bytes);
        self
    }

    /// Controls whether user-defined compile-time `macro` declarations are
    /// allowed in subsequent prompts (built-in prelude macros remain usable).
    pub fn with_macros(mut self, allow: bool) -> Self {
        self.allow_user_macros = allow;
        self
    }

    /// Creates a [`Session`] with KikkoScript's built-in standard prelude
    /// compiled and evaluated once into the persistent environment.
    ///
    /// Under `feature = "std"`, clones an immutable `OnceLock`-cached post-prelude
    /// snapshot in microseconds instead of re-compiling and re-running `prelude.kk`.
    pub fn with_prelude() -> Result<Self, SessionError> {
        #[cfg(feature = "std")]
        {
            use std::sync::OnceLock;
            static PRELUDE_SESSION: OnceLock<Box<Session>> = OnceLock::new();
            let cached = PRELUDE_SESSION.get_or_init(|| {
                let mut session = Session::new();
                session
                    .eval_source(prelude_source(), |eff, _| {
                        if eff.is_warning() {
                            Ok(ResumeSignal::Value(Data::Unit))
                        } else {
                            Err(eff.format_unhandled())
                        }
                    })
                    .expect("built-in prelude.kk must evaluate cleanly into Session");
                session.env_schemes = crate::prelude::prelude_binding_schemes();
                session
                    .env_unconstrained_effects
                    .retain(|k| !session.env_schemes.contains_key(k));
                session.prelude_names = session.values.keys().cloned().collect();
                session.pin_own_builtin_canonical_defs();
                session.live_fn_defs.clear();
                Box::new(session)
            });
            Ok((**cached).clone())
        }

        #[cfg(not(feature = "std"))]
        {
            let mut session = Session::new();
            session.eval_source(prelude_source(), |eff, _| {
                if eff.is_warning() {
                    Ok(ResumeSignal::Value(Data::Unit))
                } else {
                    Err(eff.format_unhandled())
                }
            })?;
            session.env_schemes = crate::prelude::prelude_binding_schemes();
            session
                .env_unconstrained_effects
                .retain(|k| !session.env_schemes.contains_key(k));
            session.prelude_names = session.values.keys().cloned().collect();
            session.pin_own_builtin_canonical_defs();
            session.live_fn_defs.clear();
            Ok(session)
        }
    }

    #[cfg(feature = "std")]
    fn cached_std_session(needs: StdNeeds) -> Arc<Session> {
        use std::sync::{Mutex, OnceLock};
        static STD_SESSIONS: OnceLock<Mutex<BTreeMap<u32, Arc<Session>>>> = OnceLock::new();
        let cache = STD_SESSIONS.get_or_init(|| Mutex::new(BTreeMap::new()));
        let key = needs.cache_key();
        if let Some(hit) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
            return Arc::clone(hit);
        }
        let mut session = Session::with_prelude()
            .expect("built-in prelude.kk must evaluate cleanly into Session");
        if needs.any() {
            let std_src = build_combined_std_source(needs);
            let std_tokens = Lexer::lex(Arc::clone(&std_src))
                .expect("built-in std module must lex cleanly");
            let mut default_handler = |eff: RaisedEffect, _: &Session| {
                if eff.is_warning() {
                    Ok(ResumeSignal::Value(Data::Unit))
                } else {
                    Err(eff.format_unhandled())
                }
            };
            session
                .eval_tokens_inner(std_src, std_tokens, None, None, &mut default_handler)
                .expect("built-in std module must evaluate cleanly into Session");
        }
        let built = Arc::new(session);
        let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
        Arc::clone(guard.entry(key).or_insert(built))
    }

    fn loaded_std_needs(&self) -> StdNeeds {
        if !self.prelude_names.contains("std") {
            return StdNeeds::default();
        }
        match self.values.get("std") {
            Some(Data::Record(rec)) => StdNeeds {
                concurrency: rec.contains_key("concurrency"),
                json: rec.contains_key("json"),
                par: rec.contains_key("par"),
                os: rec.contains_key("os"),
                stream: rec.contains_key("stream"),
                ord: rec.contains_key("ord"),
                net: rec.contains_key("net"),
                grammar: rec.contains_key("grammar"),
                map: rec.contains_key("map"),
                supervisor: rec.contains_key("supervisor"),
                io: rec.contains_key("io"),
                cli: rec.contains_key("cli"),
                term: rec.contains_key("term"),
                path: rec.contains_key("path"),
                fmt: rec.contains_key("fmt"),
                pred: rec.contains_key("pred"),
                spec: rec.contains_key("spec"),
                ii: rec.contains_key("ii"),
                crypto: rec.contains_key("crypto"),
                queue: rec.contains_key("queue"),
            },
            _ => StdNeeds::default(),
        }
    }

    /// Clears all persisted values, mutable bindings, and macros.
    pub fn clear(&mut self) {
        self.values.clear();
        self.mutable_names.clear();
        self.macros = MacroModule::default();
        self.decl_sources.clear();
        self.next_decl_src_id = 0;
        self.active_contracted_decls.clear();
        self.active_impl_decls.clear();
        self.active_constrained_fns.clear();
        self.adt_ctors.clear();
        self.trait_bound_names.clear();
        self.constrained_fn_names.clear();
        self.has_persisted_contracts = false;
        self.env_schemes.clear();
        self.env_module_schemes.clear();
        self.env_grammar_schemas.clear();
        self.env_module_grammars.clear();
        self.env_grammar_schema_costs.clear();
        self.env_grammar_total_cost = 0;
        self.env_type_defs.clear();
        self.env_canonical_type_defs.clear();
        self.pinned_builtin_canonical_defs.clear();
        self.env_ctor_owners.clear();
        self.env_unconstrained_effects.clear();
        self.next_local_mod_id = 0;
        self.next_decl_scope_id = 0;
        self.next_top_type_id = 0;
        self.next_effect_id = 100;
        self.type_history.clear();
        self.prelude_names.clear();
        self.std_map_path_names.clear();
        self.live_fn_defs.clear();
        self.rebind_in_progress = false;
    }

    fn pin_own_builtin_canonical_defs(&mut self) {
        for ptdef in self.env_type_defs.values() {
            let qname = portable_type_def_qname(ptdef);
            if is_canonical_builtin_type_def(qname, ptdef) {
                self.pinned_builtin_canonical_defs
                    .entry(qname.to_string())
                    .or_insert_with(|| ptdef.clone());
            }
        }
        for (qname, ptdef) in &self.env_canonical_type_defs {
            if is_canonical_builtin_type_def(qname, ptdef) {
                self.pinned_builtin_canonical_defs
                    .entry(qname.clone())
                    .or_insert_with(|| ptdef.clone());
            }
        }
    }

    fn pin_builtin_canonical_defs_from(&mut self, source: &Session) {
        for ptdef in source.env_type_defs.values() {
            let qname = portable_type_def_qname(ptdef);
            if is_canonical_builtin_type_def(qname, ptdef) {
                self.pinned_builtin_canonical_defs
                    .entry(qname.to_string())
                    .or_insert_with(|| ptdef.clone());
            }
        }
        for (qname, ptdef) in &source.env_canonical_type_defs {
            if is_canonical_builtin_type_def(qname, ptdef) {
                self.pinned_builtin_canonical_defs
                    .entry(qname.clone())
                    .or_insert_with(|| ptdef.clone());
            }
        }
        for (qname, ptdef) in &source.pinned_builtin_canonical_defs {
            if is_canonical_builtin_type_def(qname, ptdef) {
                self.pinned_builtin_canonical_defs
                    .entry(qname.clone())
                    .or_insert_with(|| ptdef.clone());
            }
        }
    }

    fn current_local_type_state(&self, name: &str) -> Option<(&str, bool)> {
        if let Some(c) = self.active_contracted_decls.get(name) {
            Some((c.pinned_qname.as_str(), false))
        } else if let Some(ptdef) = self.env_type_defs.get(name) {
            Some((
                portable_type_def_qname(ptdef),
                portable_type_def_is_sealed(ptdef),
            ))
        } else {
            None
        }
    }

    fn current_ctor_owner(&self, ctor: &str) -> Option<&str> {
        let owner_qname = self.env_ctor_owners.get(ctor)?;
        let is_live_unsealed_adt = self.env_type_defs.values().any(|ptdef| {
            matches!(
                ptdef,
                PortableTypeDef::Adt(adt)
                    if adt.qualified_name == *owner_qname
                        && !(adt.is_opaque && adt.sealed)
                        && adt.constructors.contains_key(ctor)
            )
        });
        is_live_unsealed_adt.then_some(owner_qname.as_str())
    }

    fn current_local_type_is_record(&self, name: &str) -> bool {
        if let Some(crec) = self.active_contracted_decls.get(name) {
            matches!(crec.sealed_stub, Some(PortableTypeDef::Record(_)))
        } else {
            matches!(self.env_type_defs.get(name), Some(PortableTypeDef::Record(_)))
        }
    }

    fn current_canonical_type_sealed(&self, qname: &str) -> Option<bool> {
        if self
            .active_contracted_decls
            .values()
            .any(|crec| crec.pinned_qname == qname)
        {
            return Some(false);
        }
        if let Some(ptdef) = self.pinned_builtin_canonical_defs.get(qname) {
            return Some(portable_type_def_is_sealed(ptdef));
        }
        if let Some(ptdef) = self.env_canonical_type_defs.get(qname) {
            return Some(portable_type_def_is_sealed(ptdef));
        }
        self.env_type_defs
            .values()
            .find(|d| portable_type_def_qname(d) == qname)
            .map(portable_type_def_is_sealed)
    }

    fn sweep_dangling_env_type_defs_with_cap(
        &mut self,
        steps: &mut usize,
        max_steps: usize,
    ) -> (bool, bool) {
        let active_qnames: Vec<&str> = self
            .active_contracted_decls
            .values()
            .map(|c| c.pinned_qname.as_str())
            .collect();
        sweep_dangling_type_defs_maps(
            &active_qnames,
            &mut self.env_type_defs,
            &mut self.env_canonical_type_defs,
            steps,
            max_steps,
        )
    }

    #[cfg(test)]
    fn pre_sweep_suspended_type_defs_with_cap(
        &self,
        suspended_contract_names: &mut HashSet<String>,
        suspended_contract_qnames: &mut HashSet<String>,
        pre_swept_changed_names: &mut HashSet<String>,
        pre_swept_changed_qnames: &mut HashSet<String>,
        max_steps: usize,
    ) -> (
        BTreeMap<String, PortableTypeDef>,
        BTreeMap<String, PortableTypeDef>,
        bool,
    ) {
        let mut pre_sweep_steps = 0usize;
        self.pre_sweep_suspended_type_defs_with_steps(
            suspended_contract_names,
            suspended_contract_qnames,
            pre_swept_changed_names,
            pre_swept_changed_qnames,
            &mut pre_sweep_steps,
            max_steps,
        )
    }

    fn pre_sweep_suspended_type_defs_with_steps(
        &self,
        suspended_contract_names: &mut HashSet<String>,
        suspended_contract_qnames: &mut HashSet<String>,
        pre_swept_changed_names: &mut HashSet<String>,
        pre_swept_changed_qnames: &mut HashSet<String>,
        pre_sweep_steps: &mut usize,
        max_steps: usize,
    ) -> (
        BTreeMap<String, PortableTypeDef>,
        BTreeMap<String, PortableTypeDef>,
        bool,
    ) {
        loop {
            let mut imported_defs = self.env_type_defs.clone();
            let mut canonical_defs = self.env_canonical_type_defs.clone();
            for (cname, crec) in &self.active_contracted_decls {
                if suspended_contract_names.contains(cname) {
                    if let Some(ref stub) = crec.sealed_stub {
                        canonical_defs
                            .entry(crec.pinned_qname.clone())
                            .or_insert_with(|| stub.clone());
                    }
                }
            }
            let active_live_qnames: Vec<&str> = self
                .active_contracted_decls
                .values()
                .filter(|c| !suspended_contract_qnames.contains(c.pinned_qname.as_str()))
                .map(|c| c.pinned_qname.as_str())
                .collect();
            let (swept_any, overflowed) = sweep_dangling_type_defs_maps(
                &active_live_qnames,
                &mut imported_defs,
                &mut canonical_defs,
                pre_sweep_steps,
                max_steps,
            );
            let mut newly_suspended = false;
            let mut pre_sweep_overflowed = overflowed;
            if swept_any && !pre_sweep_overflowed {
                for (local_name, orig_def) in &self.env_type_defs {
                    *pre_sweep_steps = pre_sweep_steps.saturating_add(1);
                    if *pre_sweep_steps > max_steps {
                        pre_sweep_overflowed = true;
                        break;
                    }
                    let changed = match imported_defs.get(local_name) {
                        None => true,
                        Some(cur_def) => {
                            portable_type_def_is_sealed(cur_def)
                                != portable_type_def_is_sealed(orig_def)
                        }
                    };
                    if changed {
                        pre_swept_changed_names.insert(local_name.clone());
                        pre_swept_changed_qnames
                            .insert(portable_type_def_qname(orig_def).to_string());
                    }
                }
                if !pre_sweep_overflowed {
                    for (qname, orig_def) in &self.env_canonical_type_defs {
                        *pre_sweep_steps = pre_sweep_steps.saturating_add(1);
                        if *pre_sweep_steps > max_steps {
                            pre_sweep_overflowed = true;
                            break;
                        }
                        let changed = match canonical_defs.get(qname) {
                            None => true,
                            Some(cur_def) => {
                                portable_type_def_is_sealed(cur_def)
                                    != portable_type_def_is_sealed(orig_def)
                            }
                        };
                        if changed {
                            pre_swept_changed_qnames.insert(qname.clone());
                        }
                    }
                }
            }
            if !pre_sweep_overflowed {
                loop {
                    let mut added_closure = false;
                    *pre_sweep_steps = pre_sweep_steps
                        .saturating_add(self.active_contracted_decls.len().max(1));
                    if *pre_sweep_steps > max_steps {
                        pre_sweep_overflowed = true;
                        break;
                    }
                    for (cname, crec) in &self.active_contracted_decls {
                        if suspended_contract_names.contains(cname) {
                            continue;
                        }
                        *pre_sweep_steps = pre_sweep_steps.saturating_add(
                            1usize
                                .saturating_add(crec.dep_local_qnames.len())
                                .saturating_add(crec.canonical_deps.len()),
                        );
                        if *pre_sweep_steps > max_steps {
                            pre_sweep_overflowed = true;
                            break;
                        }
                        let hit = crec.dep_local_qnames.keys().any(|dep| {
                            pre_swept_changed_names.contains(dep)
                                || suspended_contract_names.contains(dep)
                        }) || crec.canonical_deps.keys().any(|qname| {
                            pre_swept_changed_qnames.contains(qname)
                                || suspended_contract_qnames.contains(qname)
                        });
                        if hit {
                            suspended_contract_names.insert(cname.clone());
                            suspended_contract_qnames.insert(crec.pinned_qname.clone());
                            added_closure = true;
                            newly_suspended = true;
                        }
                    }
                    if pre_sweep_overflowed || !added_closure {
                        break;
                    }
                }
            }
            if pre_sweep_overflowed {
                if !overflowed {
                    fail_closed_seal_or_evict_type_defs(&mut imported_defs, &mut canonical_defs);
                }
                for (cname, crec) in &self.active_contracted_decls {
                    suspended_contract_names.insert(cname.clone());
                    suspended_contract_qnames.insert(crec.pinned_qname.clone());
                }
                return (imported_defs, canonical_defs, true);
            }
            if !newly_suspended {
                return (imported_defs, canonical_defs, false);
            }
        }
    }

    fn remove_env_grammar_or_module(&mut self, name: &str) {
        self.env_grammar_schemas.remove(name);
        self.env_module_grammars.remove(name);
        if let Some(old_cost) = self.env_grammar_schema_costs.remove(name) {
            self.env_grammar_total_cost = self.env_grammar_total_cost.saturating_sub(old_cost);
        }
    }

    fn detached_decl_grammar_cost_capped(&self, cap: usize) -> usize {
        if self
            .decl_sources
            .iter()
            .all(|e| e.defining_grammars.is_empty())
        {
            return 0;
        }
        let mut seen_grammars: HashSet<usize> = self
            .env_grammar_schemas
            .values()
            .map(|g| Arc::as_ptr(g) as usize)
            .collect();
        let mut seen_modules: HashSet<usize> = self
            .env_module_grammars
            .values()
            .map(|m| Arc::as_ptr(m) as usize)
            .collect();
        let mut cost = 0usize;
        for entry in &self.decl_sources {
            for (gname, rules) in &entry.defining_grammars.open_grammars {
                if seen_grammars.insert(Arc::as_ptr(rules) as usize) {
                    let rem = cap.saturating_sub(cost).saturating_add(1);
                    cost = cost
                        .saturating_add(crate::compiler::interface::grammar_str_cost(gname))
                        .saturating_add(crate::compiler::interface::grammar_rules_cost_capped(
                            rules, rem,
                        ));
                    if cost > cap {
                        return cost;
                    }
                }
            }
            for (mname, ms) in &entry.defining_grammars.open_modules {
                if seen_modules.insert(Arc::as_ptr(ms) as usize) {
                    let rem = cap.saturating_sub(cost).saturating_add(1);
                    cost = cost
                        .saturating_add(crate::compiler::interface::grammar_str_cost(mname))
                        .saturating_add(ms.cost_capped(rem, 0).unwrap_or(rem));
                    if cost > cap {
                        return cost;
                    }
                }
            }
        }
        cost
    }

    fn try_insert_env_grammar(&mut self, name: String, rules: GrammarRuleSchemas) {
        let replacing = self.env_grammar_schemas.contains_key(&name);
        if !replacing && self.env_grammar_schemas.len() >= MAX_SESSION_GRAMMAR_SCHEMAS {
            return;
        }
        let prev_cost = self.env_grammar_schema_costs.get(&name).copied().unwrap_or(0);
        let env_base = self.env_grammar_total_cost.saturating_sub(prev_cost);
        let detached = self.detached_decl_grammar_cost_capped(MAX_SESSION_GRAMMAR_SCHEMA_COST);
        let remaining =
            MAX_SESSION_GRAMMAR_SCHEMA_COST.saturating_sub(env_base.saturating_add(detached));
        let cap = remaining.saturating_add(1);
        let new_cost = crate::compiler::interface::grammar_str_cost(&name)
            .saturating_add(crate::compiler::interface::grammar_rules_cost_capped(&rules, cap));
        if new_cost > remaining {
            return;
        }
        self.remove_env_grammar_or_module(&name);
        self.env_grammar_schemas.insert(name.clone(), rules);
        self.env_grammar_schema_costs.insert(name, new_cost);
        self.env_grammar_total_cost = env_base.saturating_add(new_cost);
    }

    fn try_insert_env_module_grammar(&mut self, name: String, ms: Arc<ModuleGrammarSchemas>) {
        if ms.is_empty() {
            return;
        }
        let replacing = self.env_module_grammars.contains_key(&name);
        if !replacing && self.env_module_grammars.len() >= MAX_SESSION_GRAMMAR_SCHEMAS {
            return;
        }
        let prev_cost = self.env_grammar_schema_costs.get(&name).copied().unwrap_or(0);
        let env_base = self.env_grammar_total_cost.saturating_sub(prev_cost);
        let detached = self.detached_decl_grammar_cost_capped(MAX_SESSION_GRAMMAR_SCHEMA_COST);
        let remaining =
            MAX_SESSION_GRAMMAR_SCHEMA_COST.saturating_sub(env_base.saturating_add(detached));
        let cap = remaining.saturating_add(1);
        let new_cost = crate::compiler::interface::grammar_str_cost(&name)
            .saturating_add(ms.cost_capped(cap, 0).unwrap_or(cap));
        if new_cost > remaining {
            return;
        }
        self.remove_env_grammar_or_module(&name);
        self.env_module_grammars.insert(name.clone(), ms);
        self.env_grammar_schema_costs.insert(name, new_cost);
        self.env_grammar_total_cost = env_base.saturating_add(new_cost);
    }

    fn snapshot_defining_grammars(
        &self,
        expanded: &Spanned<crate::construct::token::TokenTree>,
    ) -> Arc<ExternalModuleGrammars> {
        if (self.env_grammar_schemas.is_empty() && self.env_module_grammars.is_empty())
            || !token_tree_contains_actions(expanded)
        {
            return Arc::new(ExternalModuleGrammars::default());
        }
        let referenced = collect_token_tree_idents(expanded);
        let mut open_grammars = BTreeMap::new();
        for (k, v) in &self.env_grammar_schemas {
            if referenced.contains(k.as_str()) {
                open_grammars.insert(k.clone(), Arc::clone(v));
            }
        }
        let mut open_modules = BTreeMap::new();
        for (k, v) in &self.env_module_grammars {
            if referenced.contains(k.as_str()) {
                open_modules.insert(k.clone(), Arc::clone(v));
            }
        }
        Arc::new(ExternalModuleGrammars {
            open_grammars,
            open_modules,
            hidden_modules: BTreeMap::new(),
        })
    }

    fn merge_std_snapshot(
        &mut self,
        base_prelude: &Session,
        cached: &Session,
        merged_std_fields: &mut BTreeMap<String, Data>,
    ) {
        if let Some(Data::Record(std_rec)) = cached.values.get("std") {
            for (sub_k, sub_v) in std_rec.iter() {
                merged_std_fields
                    .entry(sub_k.clone())
                    .or_insert_with(|| sub_v.clone());
            }
        }
        let mut inserted_std_values: HashSet<String> = HashSet::new();
        for (k, v) in &cached.values {
            if k != "std"
                && !base_prelude.values.contains_key(k)
                && !self.values.contains_key(k)
            {
                self.values.insert(k.clone(), v.clone());
                self.prelude_names.insert(k.clone());
                inserted_std_values.insert(k.clone());
            }
        }
        self.next_local_mod_id = self.next_local_mod_id.max(cached.next_local_mod_id);
        self.next_decl_scope_id = self.next_decl_scope_id.max(cached.next_decl_scope_id);
        self.next_top_type_id = self.next_top_type_id.max(cached.next_top_type_id);
        self.next_effect_id = self.next_effect_id.max(cached.next_effect_id);
        self.pin_builtin_canonical_defs_from(cached);
        for (tname, ptdef) in &cached.env_type_defs {
            if !base_prelude.env_type_defs.contains_key(tname)
                && !self.env_type_defs.contains_key(tname)
                && !self.active_contracted_decls.contains_key(tname)
                && self.env_type_defs.len() < MAX_SESSION_ENV_TYPE_DEFS
            {
                self.env_type_defs.insert(tname.clone(), ptdef.clone());
            }
        }
        for (qname, ptdef) in &cached.env_canonical_type_defs {
            if !base_prelude.env_canonical_type_defs.contains_key(qname)
                && !self.pinned_builtin_canonical_defs.contains_key(qname)
            {
                self.env_canonical_type_defs
                    .entry(qname.clone())
                    .or_insert_with(|| ptdef.clone());
            }
        }
        for decl in &cached.decl_sources {
            let is_base = base_prelude
                .decl_sources
                .iter()
                .any(|b| b.source_text == decl.source_text);
            if !is_base
                && !self
                    .decl_sources
                    .iter()
                    .any(|d| d.source_text == decl.source_text)
            {
                let new_id = self.next_decl_src_id;
                self.next_decl_src_id = self.next_decl_src_id.wrapping_add(1);
                self.decl_sources.push(DeclSourceEntry {
                    id: new_id,
                    expanded: Arc::clone(&decl.expanded),
                    source_text: Arc::clone(&decl.source_text),
                    has_trait: decl.has_trait,
                    constrained_fns: decl.constrained_fns.clone(),
                    defining_grammars: Arc::clone(&decl.defining_grammars),
                });
                for (cname, crec) in &cached.active_contracted_decls {
                    if crec.decl_src_id == decl.id
                        && !self.active_contracted_decls.contains_key(cname)
                        && !self.env_type_defs.contains_key(cname)
                    {
                        let mut remapped = crec.clone();
                        remapped.decl_src_id = new_id;
                        self.active_contracted_decls.insert(cname.clone(), remapped);
                    }
                }
                for irec in &cached.active_impl_decls {
                    if irec.decl_src_id == decl.id {
                        let mut remapped = irec.clone();
                        remapped.decl_src_id = new_id;
                        self.active_impl_decls.push(remapped);
                    }
                }
                for (fname, crec) in &cached.active_constrained_fns {
                    if crec.decl_src_id == decl.id
                        && !self.active_constrained_fns.contains_key(fname)
                    {
                        let mut remapped = crec.clone();
                        remapped.decl_src_id = new_id;
                        self.active_constrained_fns.insert(fname.clone(), remapped);
                        self.constrained_fn_names.insert(fname.clone());
                    }
                }
            }
        }
        for (ctor, adt_name) in &cached.adt_ctors {
            if !base_prelude.adt_ctors.contains_key(ctor) {
                self.adt_ctors.insert(ctor.clone(), adt_name.clone());
            }
        }
        for (ctor, owner_qname) in &cached.env_ctor_owners {
            if !base_prelude.env_ctor_owners.contains_key(ctor)
                && !self.env_ctor_owners.contains_key(ctor)
                && self.env_type_defs.values().any(|ptdef| {
                    matches!(
                        ptdef,
                        PortableTypeDef::Adt(adt)
                            if adt.qualified_name == *owner_qname
                                && !(adt.is_opaque && adt.sealed)
                                && adt.constructors.contains_key(ctor)
                    )
                })
            {
                self.env_ctor_owners
                    .insert(ctor.clone(), owner_qname.clone());
            }
        }
        if let Some(std_macs) = cached.macros.submodules.get("std") {
            let entry = self
                .macros
                .submodules
                .entry("std".to_string())
                .or_default();
            merge_macro_module(entry, std_macs.clone());
        }
        for (gname, rules) in &cached.env_grammar_schemas {
            if !base_prelude.env_grammar_schemas.contains_key(gname)
                && inserted_std_values.contains(gname)
                && !self.env_grammar_schemas.contains_key(gname)
                && !self.env_module_grammars.contains_key(gname)
                && !self.mutable_names.contains(gname)
                && !self.constrained_fn_names.contains(gname)
                && !self.trait_bound_names.contains(gname)
            {
                self.try_insert_env_grammar(gname.clone(), Arc::clone(rules));
            }
        }
        let std_shadowed_by_user =
            self.values.contains_key("std") && !self.prelude_names.contains("std");
        for (mname, ms) in &cached.env_module_grammars {
            if mname != "std" && base_prelude.env_module_grammars.contains_key(mname) {
                continue;
            }
            if mname == "std" {
                if std_shadowed_by_user
                    || self.mutable_names.contains("std")
                    || self.constrained_fn_names.contains("std")
                    || self.trait_bound_names.contains("std")
                    || self.env_grammar_schemas.contains_key("std")
                {
                    continue;
                }
                if let Some(existing) = self.env_module_grammars.get("std").map(Arc::clone) {
                    let mut merged = (*existing).clone();
                    for (gk, gv) in &ms.grammars {
                        merged
                            .grammars
                            .entry(gk.clone())
                            .or_insert_with(|| Arc::clone(gv));
                    }
                    for (nk, nv) in &ms.nested {
                        if !nv.is_empty() {
                            merged
                                .nested
                                .entry(nk.clone())
                                .or_insert_with(|| Arc::clone(nv));
                        }
                    }
                    self.try_insert_env_module_grammar("std".to_string(), Arc::new(merged));
                } else {
                    self.try_insert_env_module_grammar("std".to_string(), Arc::clone(ms));
                }
                continue;
            }
            if inserted_std_values.contains(mname)
                && !self.env_module_grammars.contains_key(mname)
                && !self.env_grammar_schemas.contains_key(mname)
                && !self.mutable_names.contains(mname)
                && !self.constrained_fn_names.contains(mname)
                && !self.trait_bound_names.contains(mname)
            {
                self.try_insert_env_module_grammar(mname.clone(), Arc::clone(ms));
            }
        }
    }

    /// Resets this session back to a clean standard prelude environment while
    /// preserving any configured resource budgets and macro policy.
    pub fn reset_with_prelude(&mut self) -> Result<(), SessionError> {
        let step_budget = self.step_budget;
        let max_frames = self.max_frames;
        let memory_budget = self.memory_budget;
        let allow_user_macros = self.allow_user_macros;
        *self = Session::with_prelude()?;
        self.step_budget = step_budget;
        self.max_frames = max_frames;
        self.memory_budget = memory_budget;
        self.allow_user_macros = allow_user_macros;
        Ok(())
    }

    /// Returns the persisted top-level runtime bindings.
    pub fn values(&self) -> &BTreeMap<String, Data> {
        &self.values
    }

    /// Returns sorted user-defined top-level binding names (excluding built-in
    /// prelude and lazy `std` bindings unless shadowed by user code).
    pub fn user_bindings(&self) -> Vec<String> {
        self.values
            .keys()
            .filter(|name| !self.prelude_names.contains(*name))
            .cloned()
            .collect()
    }

    /// Returns `true` if `name` is currently bound as a mutable (`mut`) session
    /// binding.
    pub fn is_mutable(&self, name: &str) -> bool {
        self.mutable_names.contains(name)
    }

    /// Returns `true` when delimiter-balanced REPL input `input` ends with a
    /// standalone type signature (`f :: T` or an unfinished multi-line
    /// signature ending on `::`, `->`, `=>`, `|`, `&`, `,`, `can`, `has`, or
    /// `not`) awaiting its accompanying binding (`f = ...`) on a subsequent
    /// prompt line.
    ///
    /// Inline bindings (`x :: Int = 42`), inline expression ascriptions
    /// (`(1 + 2) :: Int`, `x + 1 :: Int`, or `x :: Int` when `x` is already
    /// bound and `T` is not a function/constrained signature), and typed value
    /// lambdas (`x :: Int -> x + 1`) all return `false` so they execute
    /// immediately.
    pub fn needs_signature_continuation(&self, input: &str) -> bool {
        use crate::construct::token::{is_valid_sig_binding_name, Token, TokenTree};
        let Ok(tokens) = Lexer::lex(Source::source(input)) else {
            return false;
        };
        if tokens
            .item
            .iter()
            .rev()
            .find(|t| !matches!(t.item, Token::Sep))
            .is_some_and(|t| matches!(t.item, Token::Semi))
        {
            return false;
        }
        let Ok(tree) = Reader::read(tokens) else {
            return false;
        };
        let TokenTree::Block(ref lines) = tree.item else {
            return false;
        };
        let Some(last_line) = lines.last() else {
            return false;
        };
        let toks = &last_line.item;
        if toks.len() < 2 {
            return false;
        }
        let TokenTree::Iden(name) = &toks[0].item else {
            return false;
        };
        if !is_valid_sig_binding_name(name) {
            return false;
        }
        let multi_clauses_need_cont = |clauses: &[Spanned<TokenTree>]| -> bool {
            let ranges = crate::compiler::parse::split_arm_ranges_with_cond_bind(clauses, true, true);
            if let Some(&(arm_start, arm_end)) = ranges.last() {
                let last_arm = &clauses[arm_start..arm_end];
                if !last_arm
                    .iter()
                    .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "->"))
                {
                    return true;
                }
            }
            match &clauses.last().unwrap().item {
                TokenTree::Op(op, _) => matches!(op.as_str(), "::" | "->" | "=>" | "|" | "&" | ","),
                TokenTree::Iden(kw) => matches!(kw.as_str(), "can" | "has" | "not"),
                _ => false,
            }
        };
        if let Some((rec_name, _, clause_toks)) = Parser::as_recited_multi_clause_line(toks) {
            let has_header = lines[..lines.len().saturating_sub(1)].iter().rev().any(|l| {
                Parser::as_multi_header_line(&l.item)
                    .is_some_and(|(hdr_name, _, inline)| hdr_name == rec_name && inline.is_empty())
            });
            if has_header {
                return multi_clauses_need_cont(clause_toks);
            }
        }
        if !matches!(&toks[1].item, TokenTree::Op(op, _) if op == "::") {
            return false;
        }
        if let Some((_, _, inline_clauses)) = Parser::as_multi_header_line(toks) {
            if inline_clauses.is_empty() {
                return true;
            }
            return multi_clauses_need_cont(inline_clauses);
        }
        if toks[2..]
            .iter()
            .any(|t| matches!(&t.item, TokenTree::Op(op, _) if op == "=" || op == ":="))
        {
            return false;
        }
        if toks.len() == 2 {
            return true;
        }
        let ends_with_type_cont = match &toks.last().unwrap().item {
            TokenTree::Op(op, _) => matches!(op.as_str(), "::" | "->" | "=>" | "|" | "&" | ","),
            TokenTree::Iden(kw) => matches!(kw.as_str(), "can" | "has" | "not"),
            _ => false,
        };
        if ends_with_type_cont {
            return true;
        }
        let Some((_, ty_tokens)) = Parser::as_standalone_sig_line(toks) else {
            return false;
        };
        if !Parser::is_valid_standalone_sig_type(ty_tokens) {
            return false;
        }
        let is_sig_only_shape = ty_tokens.iter().any(|t| match &t.item {
            TokenTree::Op(op, _) => matches!(op.as_str(), "->" | "=>"),
            TokenTree::Iden(kw) => matches!(kw.as_str(), "can" | "has"),
            _ => false,
        });
        if is_sig_only_shape {
            return true;
        }
        !self.values.contains_key(name)
    }

    /// Purely evaluates a snippet string, persisting any top-level bindings and
    /// macros. Advisory `warn` conditions auto-resume with `()`; unhandled
    /// effects or serious conditions return a [`SessionError::Trace`].
    pub fn eval_str(&mut self, code: &str) -> Result<Data, SessionError> {
        self.eval_source(Source::source(code), |eff, _| {
            if eff.is_warning() {
                Ok(ResumeSignal::Value(Data::Unit))
            } else {
                Err(eff.format_unhandled())
            }
        })
    }

    /// Evaluates an expression against this session's current bindings and
    /// macros **without** mutating the session state. Useful for evaluating
    /// interactive restart arguments inside a condition debugger prompt.
    pub fn eval_expr_readonly(&self, code: &str) -> Result<Data, SessionError> {
        let mut sandbox = self.clone();
        sandbox.eval_str(code)
    }

    /// Statically infers the Hindley-Milner + Rémy row + effect-row type of
    /// `expr` in the context of this session’s persisted bindings and macros
    /// **without** executing any runtime code.
    pub fn type_of(&self, expr: &str) -> Result<InferredType, SessionError> {
        self.typecheck_with_tail(None, Source::source(expr))
    }

    fn typecheck_with_tail(
        &self,
        replace_live_fn: Option<&str>,
        tail_src: Arc<Source>,
    ) -> Result<InferredType, SessionError> {
        let expr_toks = Lexer::lex(tail_src)?;
        let req_std = tokens_std_needs(&expr_toks);
        let cur_std = self.loaded_std_needs();
        let added_std = req_std.difference(cur_std);
        let combined_std = req_std.union(cur_std);

        let mut symbols: HashMap<String, SharedSymbol> = HashMap::new();
        let mut macro_env = MacroModule::default();
        let mut hist_grammars = ExternalModuleGrammars::default();
        let mut stmts: Vec<Spanned<AST>> = Vec::new();
        let mut shadow_id = 0usize;
        let mut injected_std = false;

        let update_hist_grammars = |acc: &mut ExternalModuleGrammars,
                                    parsed_stmts: &[Spanned<AST>],
                                    syms: &HashMap<String, SharedSymbol>,
                                    exported: ModuleGrammarSchemas| {
            if !acc.is_empty() {
                let sym_to_name: HashMap<SharedSymbol, String> =
                    syms.iter().map(|(k, v)| (*v, k.clone())).collect();
                let mut bound: BTreeMap<String, bool> = BTreeMap::new();
                for stmt in parsed_stmts {
                    match &stmt.item {
                        AST::Base(Base::Assign(_, _)) => {
                            let mut cur = stmt;
                            while let AST::Base(Base::Assign(pat, rhs)) = &cur.item {
                                collect_pattern_names(&pat.item, &sym_to_name, false, &mut bound);
                                cur = rhs;
                            }
                        }
                        AST::Base(Base::DeclareMut(pat, _)) => {
                            collect_pattern_names(&pat.item, &sym_to_name, true, &mut bound);
                        }
                        AST::Base(Base::Effect(_, name)) => {
                            bound.insert(name.clone(), false);
                        }
                        AST::Base(Base::Trait(decl)) => {
                            bound.insert(decl.name.clone(), false);
                            for m in &decl.methods {
                                bound.insert(m.name.clone(), false);
                            }
                        }
                        AST::Base(Base::Use(spec)) => match &spec.items {
                            UseItems::Whole(local_sym) => {
                                if let Some(n) = sym_to_name.get(&local_sym.item) {
                                    bound.insert(n.clone(), false);
                                }
                            }
                            UseItems::Named(entries) => {
                                for (_, local_sym) in entries {
                                    if let Some(n) = sym_to_name.get(&local_sym.item) {
                                        bound.insert(n.clone(), false);
                                    }
                                }
                            }
                            UseItems::Wildcard => {}
                        },
                        _ => {}
                    }
                }
                for name in bound.keys() {
                    acc.open_grammars.remove(name);
                    acc.open_modules.remove(name);
                }
            }
            for (k, v) in exported.grammars {
                acc.open_modules.remove(&k);
                acc.open_grammars.insert(k, v);
            }
            for (k, v) in exported.nested {
                if !v.is_empty() {
                    acc.open_grammars.remove(&k);
                    acc.open_modules.insert(k, v);
                }
            }
        };

        for (live_fn_name, hist_src) in &self.type_history {
            let is_std_hist = is_std_source_path(&hist_src.path_display());
            if added_std.any() && is_std_hist {
                if !injected_std {
                    injected_std = true;
                    let std_toks = Lexer::lex(build_combined_std_source(combined_std))?;
                    let std_tree = Reader::read(std_toks)?;
                    let (std_expanded, std_macs) = Expander::expand_with_env(std_tree, &macro_env)?;
                    merge_macro_module(&mut macro_env, std_macs);
                    let (std_parsed, std_grammars) = Parser::parse_with_symbols_and_grammars(
                        std_expanded,
                        &mut symbols,
                        hist_grammars.clone(),
                        false,
                    )?;
                    let std_stmts = AST::into_block_stmts(std_parsed);
                    update_hist_grammars(&mut hist_grammars, &std_stmts, &symbols, std_grammars);
                    stmts.extend(std_stmts);
                }
                continue;
            }
            if let Some(fname) = live_fn_name {
                // Redefining a top-level function in a REPL replaces the prior
                // function binding rather than closing over it recursively.
                // Retain a tombstone key so `symbols.len()` stays monotonic and
                // newly interned SharedSymbols never collide with earlier ones.
                if let Some(old_sym) = symbols.remove(fname) {
                    symbols.insert(format!("{}#shadow{}", fname, shadow_id), old_sym);
                    shadow_id += 1;
                }
            }
            let toks = Lexer::lex(Arc::clone(hist_src))?;
            let tree = Reader::read(toks)?;
            let (expanded, new_macs) = Expander::expand_with_env(tree, &macro_env)?;
            merge_macro_module(&mut macro_env, new_macs);
            let (parsed, exported_grammars) = Parser::parse_with_symbols_and_grammars(
                expanded,
                &mut symbols,
                hist_grammars.clone(),
                false,
            )?;
            let hist_stmts = AST::into_block_stmts(parsed);
            update_hist_grammars(&mut hist_grammars, &hist_stmts, &symbols, exported_grammars);
            stmts.extend(hist_stmts);
        }

        if let Some(fname) = replace_live_fn {
            if let Some(old_sym) = symbols.remove(fname) {
                symbols.insert(format!("{}#shadow{}", fname, shadow_id), old_sym);
            }
        }

        if added_std.any() && !injected_std {
            let std_toks = Lexer::lex(build_combined_std_source(combined_std))?;
            let std_tree = Reader::read(std_toks)?;
            let (std_expanded, std_macs) = Expander::expand_with_env(std_tree, &macro_env)?;
            merge_macro_module(&mut macro_env, std_macs);
            let (std_parsed, std_grammars) = Parser::parse_with_symbols_and_grammars(
                std_expanded,
                &mut symbols,
                hist_grammars.clone(),
                false,
            )?;
            let std_stmts = AST::into_block_stmts(std_parsed);
            update_hist_grammars(&mut hist_grammars, &std_stmts, &symbols, std_grammars);
            stmts.extend(std_stmts);
        }
        let expr_tree = Reader::read(expr_toks)?;
        let (expr_expanded, _) =
            Expander::expand_with_options(expr_tree, &macro_env, false, self.allow_user_macros)?;
        let (expr_ast, _) = Parser::parse_with_symbols_and_grammars(
            expr_expanded,
            &mut symbols,
            hist_grammars,
            false,
        )?;
        let expr_span = expr_ast.span.clone();
        stmts.extend(AST::into_block_stmts(expr_ast));

        let combined = Spanned::new(AST::Base(Base::Block(stmts)), expr_span);
        Ok(typecheck_ast(combined, symbols)?)
    }

    /// Compiles and evaluates `source` incrementally against this session,
    /// delegating any yielded effects or conditions to `on_effect` (which
    /// receives a read-only reference to `&Session` and may reply with either
    /// [`ResumeSignal::Value`] or [`ResumeSignal::InvokeRestart`]).
    ///
    /// If compilation fails or evaluation aborts with an error, the session's
    /// persisted state remains completely unchanged.
    pub fn eval_source<F>(&mut self, source: Arc<Source>, mut on_effect: F) -> Result<Data, SessionError>
    where
        F: FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    {
        self.eval_source_entry(source, None, None, &mut on_effect)
    }

    fn eval_source_entry(
        &mut self,
        source: Arc<Source>,
        limits: Option<(usize, usize)>,
        float_spans: Option<Arc<HashSet<crate::common::SpanKey>>>,
        on_effect: &mut dyn FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    ) -> Result<Data, SessionError> {
        let tokens = Lexer::lex(Arc::clone(&source))?;
        let is_builtin_std = source.is_builtin_std();
        let std_shadowed_by_user =
            self.values.contains_key("std") && !self.prelude_names.contains("std");
        let req_std = if is_builtin_std || std_shadowed_by_user {
            StdNeeds::default()
        } else {
            tokens_std_needs(&tokens)
        };
        let cur_std = self.loaded_std_needs();
        let added_std = req_std.difference(cur_std);
        let rollback_snapshot = if added_std.any() {
            Some(self.clone())
        } else {
            None
        };
        if added_std.any() {
            let target_std = req_std.union(cur_std);
            let singles = added_std.singles();
            let mut merged_std_fields: BTreeMap<String, Data> = match self.values.get("std") {
                Some(Data::Record(rec)) => {
                    rec.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
                }
                _ => BTreeMap::new(),
            };
            #[cfg(feature = "std")]
            {
                // Diff each single-submodule snapshot against the pure baseline
                // prelude snapshot so user-shadowed prelude names (or bare
                // `Session::new()` sessions) are never overwritten by prelude
                // bindings while new std top-level items (e.g. `Par-Map`) and
                // `std.*` subfields are merged cleanly without touching existing
                // submodules' generative `EffectId`s.
                let base_prelude = Self::cached_std_session(StdNeeds::default());
                for (needed, single_need) in singles {
                    if !needed {
                        continue;
                    }
                    let cached = Self::cached_std_session(single_need);
                    self.merge_std_snapshot(&base_prelude, &cached, &mut merged_std_fields);
                }
            }
            #[cfg(not(feature = "std"))]
            {
                let mut default_handler = |eff: RaisedEffect, _: &Session| {
                    if eff.is_warning() {
                        Ok(ResumeSignal::Value(Data::Unit))
                    } else {
                        Err(eff.format_unhandled())
                    }
                };
                // Evaluate newly requested std submodules inside an isolated
                // fresh prelude session so user-shadowed prelude helpers never
                // break stdlib compilation or leak into `user_bindings()`.
                let base_prelude = Session::with_prelude()?;
                for (needed, single_need) in singles {
                    if !needed {
                        continue;
                    }
                    let mut isolated = base_prelude.clone();
                    let std_src = build_combined_std_source(single_need);
                    let std_tokens = Lexer::lex(Arc::clone(&std_src))?;
                    isolated.eval_tokens_inner(
                        std_src,
                        std_tokens,
                        None,
                        None,
                        &mut default_handler,
                    )?;
                    self.merge_std_snapshot(&base_prelude, &isolated, &mut merged_std_fields);
                }
            }
            self.values
                .insert("std".to_string(), Data::record(merged_std_fields));
            self.prelude_names.insert("std".to_string());
            // Replace any prior `<std*>` type_history entry IN PLACE with the unified
            // combined std source so `effect Par-Map` / `type Json` are never duplicated
            // and stay ahead of all earlier user prompts that referenced `std`.
            let insert_idx = self
                .type_history
                .iter()
                .position(|(_, src)| is_std_source_path(&src.path_display()))
                .unwrap_or(self.type_history.len());
            self.type_history
                .retain(|(_, src)| !is_std_source_path(&src.path_display()));
            let clamped = insert_idx.min(self.type_history.len());
            self.type_history
                .insert(clamped, (None, build_combined_std_source(target_std)));
        }
        let res = self.eval_tokens_inner(source, tokens, limits, float_spans, on_effect);
        if res.is_err() {
            if let Some(prev) = rollback_snapshot {
                *self = prev;
            }
        }
        res
    }

    #[inline(never)]
    fn eval_tokens_inner(
        &mut self,
        source: Arc<Source>,
        tokens: Spanned<crate::construct::token::Tokens>,
        limits: Option<(usize, usize)>,
        float_spans: Option<Arc<HashSet<crate::common::SpanKey>>>,
        on_effect: &mut dyn FnMut(RaisedEffect, &Session) -> Result<ResumeSignal, String>,
    ) -> Result<Data, SessionError> {
        let tree = Reader::read(tokens)?;
        let allow_macros = self.allow_user_macros || source.is_builtin_std();
        let (expanded, new_macros) =
            Expander::expand_with_options(tree, &self.macros, false, allow_macros)?;
        let expanded_saved = expanded.clone();

        let mut symbols: HashMap<String, SharedSymbol> = HashMap::new();
        let defining_grammars = self.snapshot_defining_grammars(&expanded_saved);
        let ext_grammars = ExternalModuleGrammars {
            open_grammars: self.env_grammar_schemas.clone(),
            open_modules: self.env_module_grammars.clone(),
            hidden_modules: BTreeMap::new(),
        };
        let (user_ast, parsed_grammars) =
            Parser::parse_with_symbols_and_grammars(expanded, &mut symbols, ext_grammars, false)?;
        let user_span = user_ast.span.clone();

        let raw_stmts = AST::into_block_stmts(user_ast);

        // Purely macro-only or comment-only input: persist macros and finish.
        if raw_stmts.is_empty() {
            if !new_macros.is_empty() {
                self.type_history.push((None, source));
            }
            merge_macro_module(&mut self.macros, new_macros);
            return Ok(Data::Unit);
        }

        let single_stmt = raw_stmts.len() == 1;

        // Expand any top-level `use <persisted_mod>.{..}` wildcards against the
        // persisted `Data::Record` keys so wildcard imports work across prompts.
        let mut stmts = Vec::with_capacity(raw_stmts.len());
        for stmt in raw_stmts {
            stmts.push(self.expand_persisted_wildcard_use(stmt, &mut symbols));
        }

        // Map SharedSymbol -> name for collecting newly bound top-level names.
        let sym_to_name: HashMap<SharedSymbol, String> =
            symbols.iter().map(|(k, v)| (*v, k.clone())).collect();

        // Collect newly bound top-level variables (`name -> is_mut`) and detect
        // top-level recursive function redefinitions (`f = pat -> ...` or
        // `f: T = pat -> ...`).
        let mut newly_bound: BTreeMap<String, bool> = BTreeMap::new();
        let mut new_std_map_path_imports: HashMap<String, u8> = HashMap::new();
        let mut local_mod_exports: HashMap<String, InlineModExportSummary> = HashMap::new();
        let mut mod_analysis_steps = 0usize;
        let mut top_level_lambda_defs: HashSet<String> = HashSet::new();
        let mut top_level_type_decl_names: Vec<String> = Vec::new();
        let mut top_level_record_decl_names: Vec<String> = Vec::new();
        let mut new_adt_ctors: Vec<(String, String)> = Vec::new();
        let mut new_trait_names: Vec<String> = Vec::new();
        let mut prompt_has_any_type_decl = false;
        let mut prompt_has_trait_decl = false;
        let mut prompt_has_effect_alias = false;
        let mut prompt_has_traits = false;
        let mut prompt_has_contracts = false;
        let mut prompt_has_use_or_mod = false;

        for stmt in &stmts {
            if crate::compiler::ast_contains_trait_or_impl(&stmt.item) {
                prompt_has_traits = true;
            }
            match &stmt.item {
                AST::Base(Base::Assign(pat, rhs)) => {
                    let mut unwrapped = &pat.item;
                    while let Pattern::Typed(inner, _) = unwrapped {
                        unwrapped = &inner.item;
                    }
                    let mut new_mod_summary: Option<(String, InlineModExportSummary)> = None;
                    if let Pattern::Symbol(sym) = unwrapped {
                        if let Some(name) = sym_to_name.get(sym) {
                            if matches!(&rhs.item, AST::Lambda(_)) {
                                top_level_lambda_defs.insert(name.clone());
                            } else if let AST::Base(Base::Module(body, vis)) = &rhs.item {
                                prompt_has_use_or_mod = true;
                                let summary = analyze_inline_module_exports(
                                    &body.item,
                                    *vis,
                                    &sym_to_name,
                                    &local_mod_exports,
                                );
                                if !summary.is_empty() {
                                    new_mod_summary = Some((name.clone(), summary));
                                }
                            } else if let Some((root, segs)) =
                                extract_ast_mod_path(&rhs.item, &sym_to_name)
                            {
                                let mut src = local_mod_exports.get(root);
                                for seg in segs {
                                    src = src.and_then(|m| m.nested.get(seg));
                                }
                                if let Some(sub) = src.filter(|m| !m.is_empty()) {
                                    if let Some(cloned) = clone_inline_mod_summary_budgeted(
                                        sub,
                                        &mut mod_analysis_steps,
                                    ) {
                                        new_mod_summary = Some((name.clone(), cloned));
                                    }
                                }
                            }
                        }
                    }
                    let mut stmt_bound: BTreeMap<String, bool> = BTreeMap::new();
                    collect_pattern_names(&pat.item, &sym_to_name, false, &mut stmt_bound);
                    for (name, is_mut) in stmt_bound {
                        new_std_map_path_imports.remove(&name);
                        local_mod_exports.remove(&name);
                        newly_bound.insert(name, is_mut);
                    }
                    if let Some((target_name, summary)) = new_mod_summary {
                        local_mod_exports.insert(target_name, summary);
                    }
                }
                AST::Base(Base::DeclareMut(pat, _)) => {
                    let mut stmt_bound: BTreeMap<String, bool> = BTreeMap::new();
                    collect_pattern_names(&pat.item, &sym_to_name, true, &mut stmt_bound);
                    for (name, is_mut) in stmt_bound {
                        new_std_map_path_imports.remove(&name);
                        local_mod_exports.remove(&name);
                        newly_bound.insert(name, is_mut);
                    }
                }
                AST::Base(Base::Effect(_, name)) => {
                    new_std_map_path_imports.remove(name);
                    local_mod_exports.remove(name);
                    newly_bound.insert(name.clone(), false);
                }
                AST::Base(Base::EffectAlias(_, _)) => {
                    prompt_has_effect_alias = true;
                }
                AST::Base(Base::Trait(decl)) => {
                    prompt_has_trait_decl = true;
                    prompt_has_traits = true;
                    new_std_map_path_imports.remove(&decl.name);
                    local_mod_exports.remove(&decl.name);
                    new_trait_names.push(decl.name.clone());
                    for m in &decl.methods {
                        new_std_map_path_imports.remove(&m.name);
                        local_mod_exports.remove(&m.name);
                        new_trait_names.push(m.name.clone());
                    }
                }
                AST::Base(Base::TypeDecl(td)) => {
                    prompt_has_any_type_decl = true;
                    top_level_type_decl_names.push(td.name.clone());
                    if matches!(td.body, TypeDeclBody::Record { .. }) {
                        top_level_record_decl_names.push(td.name.clone());
                    }
                    if td.is_opaque
                        || matches!(
                            td.body,
                            TypeDeclBody::Contract { .. }
                                | TypeDeclBody::Record {
                                    contract: Some(_),
                                    ..
                                }
                        )
                    {
                        prompt_has_traits = true;
                        prompt_has_contracts = true;
                    }
                    if let TypeDeclBody::Adt(variants) = &td.body {
                        for v in variants {
                            new_adt_ctors.push((v.name.clone(), td.name.clone()));
                        }
                    }
                }
                AST::Base(Base::Impl(_)) => {
                    prompt_has_traits = true;
                }
                AST::Base(Base::Use(spec)) => {
                    prompt_has_use_or_mod = true;
                    let is_builtin_std_map = self.prelude_names.contains("std")
                        && !newly_bound.contains_key("std")
                        && spec.root_name == "std"
                        && spec.path.len() == 1
                        && spec.path[0].item == "map";
                    let persisted_mod = if !newly_bound.contains_key(&spec.root_name) {
                        let mut cur = self.env_module_schemes.get(&spec.root_name);
                        for seg in &spec.path {
                            cur = cur.and_then(|m| m.nested.get(&seg.item));
                        }
                        cur
                    } else {
                        None
                    };
                    match &spec.items {
                        UseItems::Whole(local_sym) => {
                            if let Some(name) = sym_to_name.get(&local_sym.item) {
                                let mut local_mod = local_mod_exports.get(&spec.root_name);
                                for seg in &spec.path {
                                    local_mod = local_mod.and_then(|m| m.nested.get(&seg.item));
                                }
                                let aliased_summary = local_mod
                                    .filter(|m| !m.is_empty())
                                    .and_then(|sub| {
                                        clone_inline_mod_summary_budgeted(
                                            sub,
                                            &mut mod_analysis_steps,
                                        )
                                    });
                                new_std_map_path_imports.remove(name);
                                local_mod_exports.remove(name);
                                if let Some(summary) = aliased_summary {
                                    local_mod_exports.insert(name.clone(), summary);
                                }
                                newly_bound.insert(name.clone(), false);
                            }
                        }
                        UseItems::Named(entries) => {
                            let mut local_mod = local_mod_exports.get(&spec.root_name);
                            for seg in &spec.path {
                                local_mod = local_mod.and_then(|m| m.nested.get(&seg.item));
                            }
                            let mut resolved_entries: Vec<(
                                &String,
                                String,
                                bool,
                                Option<InlineModExportSummary>,
                            )> = Vec::with_capacity(entries.len());
                            for (orig_field, local_sym) in entries {
                                if let Some(name) = sym_to_name.get(&local_sym.item) {
                                    let is_type_only = local_mod
                                        .is_some_and(|m| m.type_only_exports.contains(orig_field));
                                    let nested_sub = if is_type_only {
                                        None
                                    } else {
                                        local_mod
                                            .and_then(|m| m.nested.get(orig_field))
                                            .filter(|sub| !sub.is_empty())
                                            .and_then(|sub| {
                                                clone_inline_mod_summary_budgeted(
                                                    sub,
                                                    &mut mod_analysis_steps,
                                                )
                                            })
                                    };
                                    resolved_entries.push((
                                        orig_field,
                                        name.clone(),
                                        is_type_only,
                                        nested_sub,
                                    ));
                                }
                            }
                            for (orig_field, name, is_type_only, nested_sub) in resolved_entries {
                                if is_type_only {
                                    continue;
                                }
                                local_mod_exports.remove(&name);
                                if let Some(sub) = nested_sub {
                                    local_mod_exports.insert(name.clone(), sub);
                                }
                                newly_bound.insert(name.clone(), false);
                                let kind = if is_builtin_std_map {
                                    match orig_field.as_str() {
                                        "get-in" | "map-get-in" => Some(1),
                                        "assoc-in" | "map-assoc-in" => Some(2),
                                        "update-in" | "map-update-in" => Some(3),
                                        "deep-merge" => Some(4),
                                        _ => None,
                                    }
                                } else {
                                    persisted_mod
                                        .and_then(|m| m.std_map_path_exports.get(orig_field))
                                        .copied()
                                };
                                if let Some(k) = kind {
                                    new_std_map_path_imports.insert(name, k);
                                } else {
                                    new_std_map_path_imports.remove(&name);
                                }
                            }
                        }
                        UseItems::Wildcard => {}
                    }
                }
                _ => {}
            }
        }

        let prompt_has_effects_or_signals =
            stmts.iter().any(|s| ast_contains_effect_or_signal(&s.item));
        let prompt_has_decl_use_or_mod = stmts.iter().any(|s| {
            ast_any(&s.item, |a| {
                matches!(
                    a,
                    AST::Base(
                        Base::Module(_, _) | Base::Use(_) | Base::TypeUse(_) | Base::TypeDecl(_)
                    )
                )
            })
        });

        let loaded_std = self.loaded_std_needs();
        let needs_trait_context = prompt_has_traits
            || !self.trait_bound_names.is_empty()
            || self.has_persisted_contracts;
        let needs_typecheck = needs_trait_context
            || prompt_has_effects_or_signals
            || prompt_has_any_type_decl
            || prompt_has_effect_alias
            || prompt_has_use_or_mod
            || prompt_has_decl_use_or_mod
            || !self.decl_sources.is_empty()
            || !self.env_schemes.is_empty()
            || !self.env_module_schemes.is_empty()
            || !self.env_type_defs.is_empty()
            || !self.env_canonical_type_defs.is_empty()
            || !self.pinned_builtin_canonical_defs.is_empty()
            || !self.env_unconstrained_effects.is_empty()
            || !self.std_map_path_names.is_empty()
            || loaded_std.any();

        // Suspend any active contracted `TypeDecl`, `impl`, or constrained
        // polymorphic function whose referenced local type, constructor, struct
        // variant, canonical dependency, or outer value binding is conflicted
        // by a top-level declaration or rebind in this prompt (computed jointly
        // to fixpoint under `MAX_SWEEP_STEPS`), passing sealed canonical stubs
        // for suspended contracts during type checking.
        let mut suspended_contract_names: HashSet<String> = HashSet::new();
        let mut suspended_contract_qnames: HashSet<String> = HashSet::new();
        let mut suspended_constrained_fns: HashSet<String> = HashSet::new();
        let prompt_type_set: HashSet<&str> = top_level_type_decl_names
            .iter()
            .map(String::as_str)
            .collect();
        let prompt_record_set: HashSet<&str> = top_level_record_decl_names
            .iter()
            .map(String::as_str)
            .collect();
        let prompt_adt_ctor_set: HashSet<&str> = new_adt_ctors
            .iter()
            .map(|(ctor, _)| ctor.as_str())
            .collect();
        let prompt_trait_set: HashSet<&str> = new_trait_names
            .iter()
            .map(String::as_str)
            .collect();
        let prompt_value_rebind_set: HashSet<&str> = newly_bound
            .keys()
            .map(String::as_str)
            .chain(new_trait_names.iter().map(String::as_str))
            .collect();
        let mut pinned_type_qnames: HashMap<String, String> = HashMap::new();
        let mut suspended_contract_stubs: Vec<(String, PortableTypeDef)> = Vec::new();
        let mut pre_swept_type_defs: Option<(
            BTreeMap<String, PortableTypeDef>,
            BTreeMap<String, PortableTypeDef>,
        )> = None;
        let mut pre_swept_changed_names: HashSet<String> = HashSet::new();
        let mut pre_swept_changed_qnames: HashSet<String> = HashSet::new();
        let mut pre_sweep_overflowed = false;
        let has_suspend_triggers = !top_level_type_decl_names.is_empty()
            || !newly_bound.is_empty()
            || !new_trait_names.is_empty();
        if needs_typecheck && has_suspend_triggers {
            let mut suspend_steps = 0usize;
            let mut last_swept_contract_count = 0usize;
            loop {
                let mut added = false;
                for (cname, crec) in &self.active_contracted_decls {
                    if suspended_contract_names.contains(cname) {
                        continue;
                    }
                    suspend_steps = suspend_steps.saturating_add(
                        1usize
                            .saturating_add(crec.dep_local_qnames.len())
                            .saturating_add(crec.ctor_deps.len())
                            .saturating_add(crec.canonical_deps.len())
                            .saturating_add(crec.dep_value_names.len()),
                    );
                    if suspend_steps > MAX_SWEEP_STEPS {
                        pre_sweep_overflowed = true;
                        break;
                    }
                    let local_hit = crec.dep_local_qnames.keys().any(|dep| {
                        prompt_type_set.contains(dep.as_str())
                            || suspended_contract_names.contains(dep)
                            || pre_swept_changed_names.contains(dep)
                    });
                    let ctor_hit = crec.ctor_deps.keys().any(|ctor| {
                        prompt_adt_ctor_set.contains(ctor.as_str())
                            || prompt_record_set.contains(ctor.as_str())
                    });
                    let canon_hit = crec.canonical_deps.keys().any(|qname| {
                        suspended_contract_qnames.contains(qname.as_str())
                            || pre_swept_changed_qnames.contains(qname)
                    });
                    let val_hit = crec.dep_value_names.iter().any(|dep| {
                        prompt_value_rebind_set.contains(dep.as_str())
                            || suspended_constrained_fns.contains(dep)
                    });
                    if local_hit || ctor_hit || canon_hit || val_hit {
                        suspended_contract_names.insert(cname.clone());
                        suspended_contract_qnames.insert(crec.pinned_qname.clone());
                        added = true;
                    }
                }
                if !pre_sweep_overflowed && suspended_contract_qnames.len() > last_swept_contract_count {
                    let prev_contract_count = suspended_contract_qnames.len();
                    let prev_changed_count =
                        pre_swept_changed_names.len() + pre_swept_changed_qnames.len();
                    let (imported_defs, canonical_defs, overflowed) = self
                        .pre_sweep_suspended_type_defs_with_steps(
                            &mut suspended_contract_names,
                            &mut suspended_contract_qnames,
                            &mut pre_swept_changed_names,
                            &mut pre_swept_changed_qnames,
                            &mut suspend_steps,
                            MAX_SWEEP_STEPS,
                        );
                    pre_swept_type_defs = Some((imported_defs, canonical_defs));
                    last_swept_contract_count = suspended_contract_qnames.len();
                    if overflowed {
                        pre_sweep_overflowed = true;
                    } else if suspended_contract_qnames.len() > prev_contract_count
                        || pre_swept_changed_names.len() + pre_swept_changed_qnames.len()
                            > prev_changed_count
                    {
                        added = true;
                    }
                }
                if !pre_sweep_overflowed {
                    for (fname, rec) in &self.active_constrained_fns {
                        if suspended_constrained_fns.contains(fname) {
                            continue;
                        }
                        suspend_steps = suspend_steps.saturating_add(
                            1usize
                                .saturating_add(rec.dep_local_qnames.len())
                                .saturating_add(rec.ctor_deps.len())
                                .saturating_add(rec.canonical_deps.len())
                                .saturating_add(rec.dep_value_names.len()),
                        );
                        if suspend_steps > MAX_SWEEP_STEPS {
                            pre_sweep_overflowed = true;
                            break;
                        }
                        let self_trait_hit = prompt_trait_set.contains(fname.as_str());
                        let local_hit = rec.dep_local_qnames.keys().any(|dep| {
                            prompt_type_set.contains(dep.as_str())
                                || suspended_contract_names.contains(dep)
                                || pre_swept_changed_names.contains(dep)
                        });
                        let ctor_hit = rec.ctor_deps.keys().any(|ctor| {
                            prompt_adt_ctor_set.contains(ctor.as_str())
                                || prompt_record_set.contains(ctor.as_str())
                        });
                        let canon_hit = rec.canonical_deps.keys().any(|qname| {
                            suspended_contract_qnames.contains(qname.as_str())
                                || pre_swept_changed_qnames.contains(qname)
                        });
                        let val_hit = rec.dep_value_names.iter().any(|dep| {
                            prompt_value_rebind_set.contains(dep.as_str())
                                || suspended_constrained_fns.contains(dep)
                        });
                        if self_trait_hit || local_hit || ctor_hit || canon_hit || val_hit {
                            suspended_constrained_fns.insert(fname.clone());
                            added = true;
                        }
                    }
                }
                if pre_sweep_overflowed {
                    for (cname, crec) in &self.active_contracted_decls {
                        suspended_contract_names.insert(cname.clone());
                        suspended_contract_qnames.insert(crec.pinned_qname.clone());
                    }
                    for fname in &self.constrained_fn_names {
                        suspended_constrained_fns.insert(fname.clone());
                    }
                    for fname in self.active_constrained_fns.keys() {
                        suspended_constrained_fns.insert(fname.clone());
                    }
                    if let Some((ref mut imported_defs, ref mut canonical_defs)) = pre_swept_type_defs
                    {
                        fail_closed_seal_or_evict_type_defs(imported_defs, canonical_defs);
                    } else if !self.env_type_defs.is_empty()
                        || !self.env_canonical_type_defs.is_empty()
                    {
                        let mut imported_defs = self.env_type_defs.clone();
                        let mut canonical_defs = self.env_canonical_type_defs.clone();
                        fail_closed_seal_or_evict_type_defs(
                            &mut imported_defs,
                            &mut canonical_defs,
                        );
                        pre_swept_type_defs = Some((imported_defs, canonical_defs));
                    }
                    break;
                }
                if !added {
                    break;
                }
            }
        }
        if needs_typecheck {
            for (cname, crec) in &self.active_contracted_decls {
                if suspended_contract_names.contains(cname) {
                    if let Some(ref stub) = crec.sealed_stub {
                        suspended_contract_stubs.push((crec.pinned_qname.clone(), stub.clone()));
                    }
                }
            }
        }

        // Replay persisted `trait`, active `impl`, active contracted `TypeDecl`,
        // and constrained polymorphic function declarations directly from their
        // frozen post-expansion `TokenTree`s in exact chronological order
        // (immune to subsequent `macro` redefinitions, never replaying
        // non-contracted `TypeDecl`s).
        let mut hist_decl_stmts: Vec<Spanned<AST>> = Vec::new();
        if needs_typecheck && !self.decl_sources.is_empty() {
            let mut hist_impl_counter = 0usize;
            let mut hist_contract_counter = 0usize;
            for decl_entry in &self.decl_sources {
                let (d_ast, _) = Parser::parse_with_symbols_and_grammars(
                    (*decl_entry.expanded).clone(),
                    &mut symbols,
                    (*decl_entry.defining_grammars).clone(),
                    false,
                )?;
                let d_stmts = AST::into_block_stmts(d_ast);
                let d_sym_to_name: HashMap<SharedSymbol, String> =
                    symbols.iter().map(|(k, v)| (*v, k.clone())).collect();
                let mut d_contract_ordinal = 0usize;
                let mut d_impl_ordinal = 0usize;
                for (d_stmt_idx, s) in d_stmts.into_iter().enumerate() {
                    if matches!(
                        s.item,
                        AST::Base(Base::TypeDecl(_) | Base::Impl(_))
                    ) {
                        let s_span = s.span;
                        match s.item.into_parts() {
                            crate::construct::tree::AstParts::Base(Base::TypeDecl(mut td)) => {
                                let is_contracted = matches!(
                                    td.body,
                                    TypeDeclBody::Contract { .. }
                                        | TypeDeclBody::Record {
                                            contract: Some(_),
                                            ..
                                        }
                                );
                                if !is_contracted {
                                    continue;
                                }
                                let ord = d_contract_ordinal;
                                d_contract_ordinal += 1;
                                let active_pinned_qname = if suspended_contract_names
                                    .contains(&td.name)
                                {
                                    None
                                } else {
                                    self.active_contracted_decls.get(&td.name).and_then(|rec| {
                                        (rec.decl_src_id == decl_entry.id && rec.ordinal == ord)
                                            .then(|| rec.pinned_qname.clone())
                                    })
                                };
                                let Some(pinned_qname) = active_pinned_qname else {
                                    continue;
                                };
                                if let TypeDeclBody::Contract {
                                    ref mut check_sym,
                                    ref mut check_field_name,
                                    ..
                                } = td.body
                                {
                                    let uniq_name = format!(
                                        "__contract_hist_{}_{}",
                                        hist_contract_counter, td.name
                                    );
                                    hist_contract_counter += 1;
                                    *check_sym = intern_sym(&mut symbols, &uniq_name);
                                    *check_field_name = uniq_name;
                                    pinned_type_qnames.insert(td.name.clone(), pinned_qname);
                                    hist_decl_stmts
                                        .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s_span));
                                } else if let TypeDeclBody::Record {
                                    contract: Some(ref mut c),
                                    ..
                                } = td.body
                                {
                                    let uniq_name = format!(
                                        "__contract_hist_{}_{}",
                                        hist_contract_counter, td.name
                                    );
                                    hist_contract_counter += 1;
                                    c.check_sym = intern_sym(&mut symbols, &uniq_name);
                                    c.check_field_name = uniq_name;
                                    pinned_type_qnames.insert(td.name.clone(), pinned_qname);
                                    hist_decl_stmts
                                        .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s_span));
                                }
                            }
                            crate::construct::tree::AstParts::Base(Base::Impl(mut imp)) => {
                                let ord = d_impl_ordinal;
                                d_impl_ordinal += 1;
                                let is_active = !pre_sweep_overflowed
                                    && self.active_impl_decls.iter().any(|rec| {
                                        rec.decl_src_id == decl_entry.id
                                            && rec.ordinal == ord
                                            && !rec.dep_local_qnames.keys().any(|dep| {
                                                prompt_type_set.contains(dep.as_str())
                                                    || suspended_contract_names.contains(dep)
                                                    || pre_swept_changed_names.contains(dep)
                                            })
                                            && !rec.ctor_deps.keys().any(|ctor| {
                                                prompt_adt_ctor_set.contains(ctor.as_str())
                                                    || prompt_record_set.contains(ctor.as_str())
                                            })
                                            && !rec.canonical_deps.keys().any(|qname| {
                                                suspended_contract_qnames.contains(qname.as_str())
                                                    || pre_swept_changed_qnames.contains(qname)
                                            })
                                            && !rec.dep_value_names.iter().any(|dep| {
                                                prompt_value_rebind_set.contains(dep.as_str())
                                                    || suspended_constrained_fns.contains(dep)
                                            })
                                    });
                                if !is_active {
                                    continue;
                                }
                                let uniq_name = format!(
                                    "__impl_hist_{}_{}",
                                    hist_impl_counter, imp.trait_name
                                );
                                hist_impl_counter += 1;
                                imp.dict_sym = intern_sym(&mut symbols, &uniq_name);
                                imp.dict_field_name = uniq_name;
                                hist_decl_stmts
                                    .push(Spanned::new(AST::Base(Base::Impl(imp)), s_span));
                            }
                            _ => unreachable!(),
                        }
                        continue;
                    }
                    match &s.item {
                        AST::Base(Base::Trait(_)) => hist_decl_stmts.push(s),
                        AST::Base(Base::Assign(pat, _)) => {
                            let mut unwrapped = &pat.item;
                            while let Pattern::Typed(inner, _) = unwrapped {
                                unwrapped = &inner.item;
                            }
                            if let Pattern::Symbol(psym) = unwrapped {
                                if let Some(name) = d_sym_to_name.get(psym) {
                                    if self.constrained_fn_names.contains(name)
                                        && !suspended_constrained_fns.contains(name)
                                        && !top_level_lambda_defs.contains(name)
                                        && self.active_constrained_fns.get(name).is_some_and(
                                            |rec| {
                                                rec.decl_src_id == decl_entry.id
                                                    && rec.ordinal == d_stmt_idx
                                            },
                                        )
                                    {
                                        hist_decl_stmts.push(s);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        // Build wrapper lambda:
        // `__repl_env -> {
        //     <unpack persisted bindings>
        //     <re-activate persisted immutable non-contracted types>
        //     <persisted trait/impl/active contracted decls/constrained fns>
        //     <user statements>
        //     (__repl_result, { <updated bindings> })
        // }`
        let env_sym = intern_sym(&mut symbols, "__repl_env");
        let res_sym = intern_sym(&mut symbols, "__repl_result");

        let mut wrapper_stmts: Vec<Spanned<AST>> = Vec::new();
        let prelude_pat_span =
            crate::common::Span::point(&crate::prelude::prelude_source(), 0);
        let mut repl_std_map_path_span: Option<crate::common::Span> = None;
        for name in self.values.keys() {
            // Skip pre-loading names redefined as top-level functions or
            // re-injected as static traits/constrained functions.
            if top_level_lambda_defs.contains(name)
                || (needs_typecheck
                    && (self.trait_bound_names.contains(name)
                        || self.constrained_fn_names.contains(name)))
            {
                continue;
            }
            let var_sym = intern_sym(&mut symbols, name);
            let env_ref = Spanned::new(AST::Base(Base::Symbol(env_sym)), user_span.clone());
            let field_read = Spanned::new(
                AST::Base(Base::field(env_ref, name.clone())),
                user_span.clone(),
            );
            let pat_span = if self.prelude_names.contains(name) {
                prelude_pat_span.clone()
            } else if self.std_map_path_names.contains_key(name) {
                repl_std_map_path_span
                    .get_or_insert_with(|| {
                        crate::common::Span::point(
                            &Source::builtin_std("", REPL_STD_MAP_PATH_SOURCE),
                            0,
                        )
                    })
                    .clone()
            } else {
                user_span.clone()
            };
            let pat = Spanned::new(Pattern::Symbol(var_sym), pat_span);
            let bind_node = if self.mutable_names.contains(name) {
                Base::declare_mut(pat, field_read)
            } else {
                Base::assign(pat, field_read)
            };
            wrapper_stmts.push(Spanned::new(AST::Base(bind_node), user_span.clone()));
        }
        let env_type_defs_for_use = pre_swept_type_defs
            .as_ref()
            .map(|(defs, _)| defs)
            .unwrap_or(&self.env_type_defs);
        if needs_typecheck && !env_type_defs_for_use.is_empty() {
            let env_ref = Spanned::new(AST::Base(Base::Symbol(env_sym)), user_span.clone());
            let imports: Vec<(String, String)> = env_type_defs_for_use
                .keys()
                .map(|k| (k.clone(), k.clone()))
                .collect();
            wrapper_stmts.push(Spanned::new(
                AST::Base(Base::TypeUse(Box::new((env_ref, imports)))),
                user_span.clone(),
            ));
        }
        wrapper_stmts.extend(hist_decl_stmts);
        let hist_stmt_count = wrapper_stmts.len();

        let last_stmt = stmts.pop().unwrap();
        wrapper_stmts.extend(stmts);

        let last_is_statement = matches!(
            &last_stmt.item,
            AST::Base(
                Base::Assign(_, _)
                    | Base::DeclareMut(_, _)
                    | Base::MutAssign(_, _)
                    | Base::Effect(_, _)
                    | Base::EffectAlias(_, _)
                    | Base::TypeDecl(_)
                    | Base::Trait(_)
                    | Base::Impl(_)
                    | Base::Use(_)
                    | Base::Pub(_)
                    | Base::TypeUse(_)
            )
        );
        if last_is_statement {
            wrapper_stmts.push(last_stmt);
            let res_pat = Spanned::new(Pattern::Symbol(res_sym), user_span.clone());
            let unit_expr = Spanned::new(AST::Base(Base::Lit(Lit::Unit)), user_span.clone());
            wrapper_stmts.push(Spanned::new(
                AST::Base(Base::assign(res_pat, unit_expr)),
                user_span.clone(),
            ));
        } else {
            let last_span = last_stmt.span.clone();
            let res_pat = Spanned::new(Pattern::Symbol(res_sym), last_span.clone());
            wrapper_stmts.push(Spanned::new(
                AST::Base(Base::assign(res_pat, last_stmt)),
                last_span,
            ));
        }

        // Export every newly bound name PLUS every previously persisted `mut`
        // variable (in case the snippet mutated it via `:=`).
        let mut export_names_map: BTreeMap<String, ()> = BTreeMap::new();
        for name in newly_bound.keys() {
            if !self.trait_bound_names.contains(name)
                && !new_trait_names.iter().any(|t| t == name)
            {
                export_names_map.insert(name.clone(), ());
            }
        }
        for name in &self.mutable_names {
            export_names_map.insert(name.clone(), ());
        }
        let export_names: Vec<String> = export_names_map.into_keys().collect();

        let mut global_tys = BTreeMap::new();
        let mut std_bundle_iface = None;
        let mut env_module_schemes_storage = None;
        let filtered_unconstrained_effects: HashSet<String> = self
            .env_unconstrained_effects
            .iter()
            .filter(|n| {
                !self.trait_bound_names.contains(*n) && !self.constrained_fn_names.contains(*n)
            })
            .cloned()
            .collect();
        let effective_env_module_schemes = if needs_typecheck
            && (!self.std_map_path_names.is_empty()
                || !self.env_type_defs.is_empty()
                || !self.env_canonical_type_defs.is_empty()
                || !self.pinned_builtin_canonical_defs.is_empty()
                || !self.env_ctor_owners.is_empty()
                || !suspended_contract_stubs.is_empty()
                || pre_swept_type_defs.is_some()
                || !filtered_unconstrained_effects.is_empty())
        {
            let mut map = self.env_module_schemes.clone();
            let (imported_type_defs, mut canonical_defs) =
                if let Some((imported_defs, mut canonical_defs)) = pre_swept_type_defs {
                    for (qname, stub) in suspended_contract_stubs {
                        canonical_defs.entry(qname).or_insert(stub);
                    }
                    (imported_defs, canonical_defs)
                } else {
                    let mut canonical_defs = self.env_canonical_type_defs.clone();
                    for (qname, stub) in suspended_contract_stubs {
                        canonical_defs.entry(qname).or_insert(stub);
                    }
                    (self.env_type_defs.clone(), canonical_defs)
                };
            for (qname, ptdef) in &self.pinned_builtin_canonical_defs {
                canonical_defs.insert(qname.clone(), ptdef.clone());
            }
            map.insert(
                "__repl_env".to_string(),
                SessionModuleSchemes {
                    schemes: HashMap::new(),
                    nested: HashMap::new(),
                    std_map_path_exports: self.std_map_path_names.clone(),
                    truncated_opaque: false,
                    imported_type_defs,
                    imported_canonical_type_defs: canonical_defs,
                    imported_ctor_owners: Some(self.env_ctor_owners.clone()),
                    unconstrained_effect_names: filtered_unconstrained_effects,
                },
            );
            env_module_schemes_storage.insert(map)
        } else {
            &self.env_module_schemes
        };
        let mut effective_env_schemes_storage = None;
        let effective_env_schemes = if needs_typecheck && loaded_std.any() {
            let std_mods = crate::prelude::cached_std_modules(loaded_std);
            let mut extra_schemes: Vec<(String, Scheme)> = Vec::new();
            for (_, compiled) in &std_mods {
                for (k, sch) in &compiled.interface.value_schemes {
                    if k != "std"
                        && self.prelude_names.contains(k)
                        && !self.env_schemes.contains_key(k)
                    {
                        extra_schemes.push((k.clone(), sch.clone()));
                    }
                }
            }
            std_bundle_iface = Some(crate::prelude::build_std_bundle_interface(&std_mods));
            if extra_schemes.is_empty() {
                &self.env_schemes
            } else {
                let mut merged = self.env_schemes.clone();
                merged.extend(extra_schemes);
                effective_env_schemes_storage.insert(merged)
            }
        } else {
            &self.env_schemes
        };
        if needs_typecheck {
            global_tys.insert(
                "__repl_env".to_string(),
                infer_session_env_ty(
                    &self.values,
                    &self.adt_ctors,
                    &self.env_module_schemes,
                    self.prelude_names.contains("std"),
                    needs_typecheck,
                ),
            );
        }
        let initial_provenance = SessionProvenance {
            next_local_mod_id: self.next_local_mod_id,
            next_decl_scope_id: self.next_decl_scope_id,
            next_top_type_id: self.next_top_type_id,
            next_effect_id: self.next_effect_id,
            is_session: true,
            is_builtin_std: source.is_builtin_std(),
            pinned_type_qnames: Some(&pinned_type_qnames),
        };
        let (outer_lambda, newly_constrained, extracted_schemes) = compile_session_wrapper(
            wrapper_stmts,
            export_names,
            env_sym,
            res_sym,
            user_span.clone(),
            symbols,
            &global_tys,
            effective_env_schemes,
            effective_env_module_schemes,
            std_bundle_iface.as_ref(),
            float_spans,
            needs_typecheck,
            initial_provenance,
            hist_stmt_count,
        )?;
        let wrapper_closure = match Fiber::init(Closure::wrap(outer_lambda)).eval()? {
            Data::Closure(c) => *c,
            Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
            other => unreachable!("Expected compiled REPL wrapper Closure, found {:?}", other),
        };

        // Evaluate inside a fresh Fiber passing the current persisted record.
        let mut fiber = Fiber::init_call(
            wrapper_closure,
            Data::record(self.values.clone()),
            user_span.clone(),
        );
        let eff_steps = limits.map(|(s, _)| s).or(self.step_budget);
        let eff_frames = limits.map(|(_, f)| f).or(self.max_frames);
        if let Some(step_budget) = eff_steps {
            fiber = fiber.with_step_budget(step_budget);
        }
        if let Some(max_frames) = eff_frames {
            fiber = fiber.with_max_frames(max_frames);
        }
        if let Some(memory_budget) = self.memory_budget {
            fiber = fiber.with_memory_budget(memory_budget);
        }
        let mut step = fiber.resume_signal(None)?;
        let final_val = loop {
            match step {
                Step::Done(val) => break val,
                Step::Effect(eff) => {
                    let eff_kind = if eff.is_warning() {
                        "Warning"
                    } else if eff.is_condition() {
                        "Condition"
                    } else {
                        "Effect"
                    };
                    let response = match on_effect(eff, self) {
                        Ok(sig) => sig,
                        Err(msg) => {
                            let trace = Trace::error(eff_kind, &msg, vec![user_span.clone()]);
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    };
                    step = fiber.resume_signal(Some(response))?;
                }
            }
        };

        // Commit updated bindings and macros only after clean completion.
        let (result, updated_map) = match final_val {
            Data::Tuple(elems) if elems.len() == 2 => {
                let mut elems = elems.into_vec();
                let rec = match elems.pop().unwrap() {
                    Data::Record(map) => map,
                    other => unreachable!("Expected REPL export Record, found {:?}", other),
                };
                let res = elems.pop().unwrap();
                (res, rec)
            }
            other => unreachable!("Expected REPL (result, exports) Tuple, found {:?}", other),
        };

        if needs_typecheck {
            self.next_local_mod_id = self.next_local_mod_id.max(extracted_schemes.next_local_mod_id);
            self.next_decl_scope_id = self
                .next_decl_scope_id
                .max(extracted_schemes.next_decl_scope_id);
            self.next_top_type_id = self.next_top_type_id.max(extracted_schemes.next_top_type_id);
            self.next_effect_id = self
                .next_effect_id
                .max(extracted_schemes.next_effect_id.max(100));
        }

        let mut newly_constrained_user: Vec<String> = Vec::new();
        let mut newly_constrained_seen: HashSet<String> = HashSet::new();
        for cname in newly_constrained {
            let is_bound = if needs_typecheck {
                extracted_schemes
                    .replayable_constrained_fn_names
                    .contains(&cname)
            } else {
                newly_bound.contains_key(&cname)
            };
            if is_bound && newly_constrained_seen.insert(cname.clone()) {
                newly_constrained_user.push(cname);
            }
        }
        for (ctor, adt) in new_adt_ctors {
            self.adt_ctors.insert(ctor, adt);
        }
        let mut rebound_value_names: HashSet<String> = HashSet::new();
        for tname in new_trait_names {
            rebound_value_names.insert(tname.clone());
            self.trait_bound_names.insert(tname.clone());
            self.constrained_fn_names.remove(&tname);
            self.active_constrained_fns.remove(&tname);
            self.env_unconstrained_effects.remove(&tname);
            self.env_schemes.remove(&tname);
            self.env_module_schemes.remove(&tname);
            self.remove_env_grammar_or_module(&tname);
            self.std_map_path_names.remove(&tname);
            self.prelude_names.remove(&tname);
        }
        if needs_typecheck {
            for sname in &extracted_schemes.top_level_shadowed_names {
                rebound_value_names.insert(sname.clone());
            }
            for rname in &extracted_schemes.top_level_rebound_names {
                if !newly_constrained_seen.contains(rname) {
                    self.constrained_fn_names.remove(rname);
                    self.active_constrained_fns.remove(rname);
                }
            }
        } else {
            for rname in newly_bound.keys() {
                rebound_value_names.insert(rname.clone());
                if !newly_constrained_seen.contains(rname) {
                    self.constrained_fn_names.remove(rname);
                    self.active_constrained_fns.remove(rname);
                }
            }
        }
        if prompt_has_contracts {
            self.has_persisted_contracts = true;
        }
        let mut active_new_contracts = Vec::new();
        let mut retired_new_contracts: Vec<(String, String, Option<PortableTypeDef>)> = Vec::new();
        for c in extracted_schemes.contracted_type_decls {
            if c.has_generative_effects || c.dep_overflowed {
                retired_new_contracts.push((c.name, c.pinned_qname, c.sealed_stub));
            } else {
                active_new_contracts.push(c);
            }
        }
        let had_replayable_decl = prompt_has_trait_decl
            || !active_new_contracts.is_empty()
            || !extracted_schemes.impl_decls.is_empty()
            || !newly_constrained_user.is_empty();
        let constrained_for_entry = newly_constrained_user.clone();
        for cname in newly_constrained_user {
            self.values.remove(&cname);
            self.mutable_names.remove(&cname);
            self.env_schemes.remove(&cname);
            self.env_module_schemes.remove(&cname);
            self.remove_env_grammar_or_module(&cname);
            self.std_map_path_names.remove(&cname);
            self.env_unconstrained_effects.remove(&cname);
            self.constrained_fn_names.insert(cname);
        }
        let committed_decl_src_id = if had_replayable_decl {
            let id = self.next_decl_src_id;
            self.next_decl_src_id = self.next_decl_src_id.wrapping_add(1);
            self.decl_sources.push(DeclSourceEntry {
                id,
                expanded: Arc::new(expanded_saved),
                source_text: Arc::from(source.contents.as_str()),
                has_trait: prompt_has_trait_decl,
                constrained_fns: constrained_for_entry,
                defining_grammars,
            });
            Some(id)
        } else {
            None
        };

        let has_rebound_bindings = if needs_typecheck {
            !extracted_schemes.top_level_rebound_names.is_empty()
        } else {
            !newly_bound.is_empty()
        };
        let introduced_bindings = has_rebound_bindings
            || !new_macros.is_empty()
            || prompt_has_any_type_decl
            || prompt_has_effect_alias
            || had_replayable_decl
            || !extracted_schemes.imported_type_defs.is_empty();
        let pure_live_fn_name = if single_stmt
            && top_level_lambda_defs.len() == 1
            && !had_replayable_decl
            && !prompt_has_any_type_decl
            && !prompt_has_effect_alias
            && new_macros.is_empty()
        {
            top_level_lambda_defs.iter().next().and_then(|fname| {
                let single_immut = if needs_typecheck {
                    extracted_schemes.top_level_rebound_names.len() == 1
                        && extracted_schemes.top_level_rebound_names.contains(fname)
                        && !extracted_schemes.top_level_mut_names.contains(fname)
                } else {
                    newly_bound.len() == 1 && !newly_bound.get(fname).copied().unwrap_or(true)
                };
                single_immut.then(|| fname.clone())
            })
        } else {
            None
        };
        for (k, v) in updated_map.iter() {
            if !self.constrained_fn_names.contains(k) {
                self.values.insert(k.clone(), v.clone());
            }
        }
        // Reconcile persisted immutable non-contracted types, canonical defs,
        // and active contracted / `impl` declarations.
        let mut any_qname_disappeared = false;
        for tname in extracted_schemes.unpersisted_imported_type_names {
            any_qname_disappeared = true;
            if let Some(old_def) = self.env_type_defs.remove(&tname) {
                self.env_canonical_type_defs
                    .entry(portable_type_def_qname(&old_def).to_string())
                    .or_insert(old_def);
            }
            if let Some(retired) = self.active_contracted_decls.remove(&tname) {
                if let Some(stub) = retired.sealed_stub {
                    self.env_canonical_type_defs
                        .insert(retired.pinned_qname, stub);
                }
            }
        }
        for tname in extracted_schemes.shadowed_by_contract_names {
            if let Some(old_def) = self.env_type_defs.remove(&tname) {
                self.env_canonical_type_defs
                    .entry(portable_type_def_qname(&old_def).to_string())
                    .or_insert(old_def);
            }
        }
        for (qname, ptdef) in extracted_schemes.imported_canonical_type_defs {
            self.env_canonical_type_defs.insert(qname, ptdef);
        }
        for (cname, qname, stub) in retired_new_contracts {
            if let Some(retired) = self.active_contracted_decls.remove(&cname) {
                if let Some(old_stub) = retired.sealed_stub {
                    self.env_canonical_type_defs
                        .insert(retired.pinned_qname, old_stub);
                } else {
                    any_qname_disappeared = true;
                }
            }
            if let Some(stub) = stub {
                self.env_canonical_type_defs.insert(qname, stub.clone());
                if self.env_type_defs.contains_key(&cname)
                    || self.env_type_defs.len() < MAX_SESSION_ENV_TYPE_DEFS
                {
                    if let Some(old_def) = self.env_type_defs.insert(cname, stub) {
                        self.env_canonical_type_defs
                            .entry(portable_type_def_qname(&old_def).to_string())
                            .or_insert(old_def);
                    }
                } else {
                    any_qname_disappeared = true;
                }
            } else {
                any_qname_disappeared = true;
            }
        }
        if needs_typecheck {
            if pre_sweep_overflowed {
                self.env_ctor_owners
                    .extend(extracted_schemes.ctor_owners.clone());
            } else {
                self.env_ctor_owners = extracted_schemes.ctor_owners.clone();
            }
        }
        for (local_name, ptdef) in extracted_schemes.imported_type_defs {
            if !self.env_type_defs.contains_key(&local_name)
                && self.env_type_defs.len() >= MAX_SESSION_ENV_TYPE_DEFS
            {
                if let Some(retired) = self.active_contracted_decls.remove(&local_name) {
                    if let Some(stub) = retired.sealed_stub {
                        self.env_canonical_type_defs
                            .insert(retired.pinned_qname, stub);
                    }
                }
                if let Some(stub) = seal_portable_type_def(&ptdef) {
                    let qname = portable_type_def_qname(&ptdef).to_string();
                    self.env_canonical_type_defs.entry(qname).or_insert(stub);
                }
                any_qname_disappeared = true;
                continue;
            }
            if let PortableTypeDef::Adt(ref adt) = ptdef {
                if !(adt.is_opaque && adt.sealed) {
                    for ctor in &adt.ctor_order {
                        if extracted_schemes.ctor_owners.get(ctor) == Some(&adt.qualified_name) {
                            self.adt_ctors.insert(ctor.clone(), local_name.clone());
                        }
                    }
                }
            }
            if let Some(old_def) = self.env_type_defs.insert(local_name, ptdef) {
                self.env_canonical_type_defs
                    .entry(portable_type_def_qname(&old_def).to_string())
                    .or_insert(old_def);
            }
        }
        if let Some(decl_src_id) = committed_decl_src_id {
            for c in active_new_contracts {
                if let Some(old_rec) = self.active_contracted_decls.insert(
                    c.name,
                    ContractedDeclRecord {
                        decl_src_id,
                        ordinal: c.ordinal,
                        pinned_qname: c.pinned_qname,
                        dep_local_qnames: c.dep_local_qnames,
                        ctor_deps: c.ctor_deps,
                        canonical_deps: c.canonical_deps,
                        dep_value_names: c.dep_value_names,
                        sealed_stub: c.sealed_stub,
                    },
                ) {
                    if let Some(stub) = old_rec.sealed_stub {
                        self.env_canonical_type_defs
                            .insert(old_rec.pinned_qname, stub);
                    } else {
                        any_qname_disappeared = true;
                    }
                }
            }
            for imp in extracted_schemes.impl_decls {
                self.active_impl_decls.push(ImplDeclRecord {
                    decl_src_id,
                    ordinal: imp.ordinal,
                    dep_local_qnames: imp.dep_local_qnames,
                    ctor_deps: imp.ctor_deps,
                    canonical_deps: imp.canonical_deps,
                    dep_value_names: imp.dep_value_names,
                });
            }
            for cfn in extracted_schemes.constrained_fn_decls {
                self.active_constrained_fns.insert(
                    cfn.name,
                    ConstrainedFnRecord {
                        decl_src_id,
                        ordinal: cfn.ordinal,
                        dep_local_qnames: cfn.dep_local_qnames,
                        ctor_deps: cfn.ctor_deps,
                        canonical_deps: cfn.canonical_deps,
                        dep_value_names: cfn.dep_value_names,
                    },
                );
            }
        }
        // Retire any active contracted `TypeDecl`, `impl`, or constrained
        // polymorphic function shadowed by a non-contracted type or whose local
        // type, constructor, canonical, or outer value dependency changed
        // provenance, ownership, sealed status, or binding identity (to
        // fixpoint), sweeping dangling aliases and sealing nominal records/ADTs
        // whose referenced canonical types disappeared.
        self.reconcile_active_decls_and_type_defs(
            any_qname_disappeared,
            false,
            &rebound_value_names,
            committed_decl_src_id,
        );

        // Ground-truth commit reconciliation over every binding committed into
        // `self.values`. When type-checking ran, rely strictly on Pass 1's
        // hoisted `top_level_rebound_names` rather than pre-hoist `newly_bound`.
        let mut all_committed_names: BTreeSet<String> = if needs_typecheck {
            extracted_schemes
                .top_level_rebound_names
                .iter()
                .cloned()
                .collect()
        } else {
            newly_bound.keys().cloned().collect()
        };
        for k in updated_map.keys() {
            all_committed_names.insert(k.to_string());
        }
        let rebound_names: Vec<String> = if needs_typecheck {
            extracted_schemes
                .top_level_rebound_names
                .iter()
                .cloned()
                .collect()
        } else {
            newly_bound.keys().cloned().collect()
        };
        for name in all_committed_names {
            let is_rebound = if needs_typecheck {
                extracted_schemes.top_level_rebound_names.contains(&name)
            } else {
                newly_bound.contains_key(&name)
            };
            let is_mut = if needs_typecheck {
                extracted_schemes.top_level_mut_names.contains(&name)
            } else {
                newly_bound
                    .get(&name)
                    .copied()
                    .unwrap_or_else(|| self.mutable_names.contains(&name))
            };
            if is_rebound {
                self.prelude_names.remove(&name);
                self.env_schemes.remove(&name);
                self.env_module_schemes.remove(&name);
                self.remove_env_grammar_or_module(&name);
                self.env_unconstrained_effects.remove(&name);
            }
            if needs_typecheck {
                if let Some(&kind) = extracted_schemes.std_map_path_exports.get(&name) {
                    if !is_mut && !self.constrained_fn_names.contains(&name) {
                        self.std_map_path_names.insert(name.clone(), kind);
                    } else {
                        self.std_map_path_names.remove(&name);
                    }
                } else {
                    self.std_map_path_names.remove(&name);
                }
            } else if is_rebound {
                if let Some(&kind) = new_std_map_path_imports.get(&name) {
                    if !is_mut {
                        self.std_map_path_names.insert(name.clone(), kind);
                    } else {
                        self.std_map_path_names.remove(&name);
                    }
                } else {
                    self.std_map_path_names.remove(&name);
                }
            }
            if is_mut {
                self.mutable_names.insert(name);
            } else {
                self.mutable_names.remove(&name);
            }
        }
        for (name, scheme) in extracted_schemes.value_schemes {
            if extracted_schemes.unbound_var_only_fallbacks.contains(&name)
                && self
                    .values
                    .get(&name)
                    .is_some_and(data_is_safe_primitive_for_unbound_var)
            {
                continue;
            }
            let is_mut = self.mutable_names.contains(&name);
            let mut_ok = !is_mut || (scheme.ty_vars.is_empty() && scheme.row_vars.is_empty());
            if mut_ok && !self.constrained_fn_names.contains(&name) {
                self.env_unconstrained_effects.remove(&name);
                self.env_schemes.insert(name, scheme);
            }
        }
        for (name, mod_schemes) in extracted_schemes.module_schemes {
            if !self.mutable_names.contains(&name) && !self.constrained_fn_names.contains(&name) {
                self.env_module_schemes.insert(name, mod_schemes);
            }
        }
        for (gname, rules) in parsed_grammars.grammars {
            if self.values.contains_key(&gname)
                && !self.mutable_names.contains(&gname)
                && !self.constrained_fn_names.contains(&gname)
                && !self.trait_bound_names.contains(&gname)
            {
                self.try_insert_env_grammar(gname, rules);
            }
        }
        for (mname, ms) in parsed_grammars.nested {
            if !ms.is_empty()
                && self.values.contains_key(&mname)
                && !self.mutable_names.contains(&mname)
                && !self.constrained_fn_names.contains(&mname)
                && !self.trait_bound_names.contains(&mname)
            {
                self.try_insert_env_module_grammar(mname, ms);
            }
        }
        for eff_name in extracted_schemes.unconstrained_effect_names {
            if !self.mutable_names.contains(&eff_name)
                && !self.constrained_fn_names.contains(&eff_name)
                && !self.trait_bound_names.contains(&eff_name)
                && !self.env_schemes.contains_key(&eff_name)
            {
                self.env_unconstrained_effects.insert(eff_name);
            }
        }
        if self.prune_canonical_type_defs() {
            let empty_rebounds = HashSet::new();
            self.reconcile_active_decls_and_type_defs(true, true, &empty_rebounds, None);
        }
        merge_macro_module(&mut self.macros, new_macros);
        if introduced_bindings {
            self.type_history
                .push((pure_live_fn_name.clone(), Arc::clone(&source)));
        }

        if !self.rebind_in_progress {
            if let Some(fn_name) = pure_live_fn_name {
                if let Some(pos) = self.live_fn_defs.iter().position(|(n, _)| n == &fn_name) {
                    self.live_fn_defs[pos].1 = Arc::clone(&source);
                    let dependents: Vec<(String, Arc<Source>)> = self
                        .live_fn_defs
                        .iter()
                        .filter(|(n, _)| n != &fn_name)
                        .map(|(n, s)| (n.clone(), Arc::clone(s)))
                        .collect();
                    self.rebind_in_progress = true;
                    let mut pure_handler = |eff: RaisedEffect, _: &Session| {
                        if eff.is_warning() {
                            Ok(ResumeSignal::Value(Data::Unit))
                        } else {
                            Err(eff.format_unhandled())
                        }
                    };
                    for (dep_name, dep_src) in dependents {
                        if self
                            .typecheck_with_tail(Some(&dep_name), Arc::clone(&dep_src))
                            .is_ok()
                        {
                            let _ =
                                self.eval_source_entry(dep_src, limits, None, &mut pure_handler);
                        }
                    }
                    self.rebind_in_progress = false;
                } else {
                    self.live_fn_defs.push((fn_name, Arc::clone(&source)));
                }
            } else if !rebound_names.is_empty() {
                self.live_fn_defs
                    .retain(|(n, _)| !rebound_names.iter().any(|r| r == n));
            }
        }

        Ok(result)
    }

    /// Rewrites `use <persisted_mod>[.<seg>]*.{..}` into an explicit named
    /// import using the persisted `Data::Record`'s keys so wildcard imports
    /// work seamlessly across REPL prompts.
    fn expand_persisted_wildcard_use(
        &self,
        stmt: Spanned<AST>,
        symbols: &mut HashMap<String, SharedSymbol>,
    ) -> Spanned<AST> {
        let span = stmt.span.clone();
        if matches!(
            &stmt.item,
            AST::Base(Base::Use(spec)) if matches!(spec.items, UseItems::Wildcard)
        ) {
            let mut spec = match stmt.item.into_parts() {
                crate::construct::tree::AstParts::Base(Base::Use(spec)) => spec,
                _ => unreachable!(),
            };
            let mut cur = self.values.get(&spec.root_name);
            for seg in &spec.path {
                cur = match cur {
                    Some(Data::Record(map)) => map.get(&seg.item),
                    _ => None,
                };
            }
            if let Some(Data::Record(map)) = cur {
                if !map.is_empty() {
                    let entries = map
                        .keys()
                        .map(|k| {
                            let sym = intern_sym(symbols, k);
                            (k.to_string(), Spanned::new(sym, span.clone()))
                        })
                        .collect();
                    spec.items = UseItems::Named(entries);
                }
            }
            Spanned::new(AST::Base(Base::Use(spec)), span)
        } else {
            stmt
        }
    }

    /// Retires active contracted `TypeDecl`s, `impl`s, and constrained
    /// polymorphic functions whose local type, constructor, canonical, or outer
    /// value dependencies changed or disappeared, sweeps dangling
    /// `env_type_defs` / `env_canonical_type_defs` to fixpoint under
    /// `MAX_SWEEP_STEPS`, and cleans up `env_ctor_owners` and `decl_sources`.
    fn reconcile_active_decls_and_type_defs(
        &mut self,
        initial_needs_sweep: bool,
        respect_canonical_cap: bool,
        rebound_value_names: &HashSet<String>,
        newly_committed_decl_src_id: Option<usize>,
    ) {
        self.reconcile_active_decls_and_type_defs_with_limit(
            initial_needs_sweep,
            respect_canonical_cap,
            rebound_value_names,
            newly_committed_decl_src_id,
            MAX_SWEEP_STEPS,
        );
    }

    fn fail_closed_retire_active_decls(&mut self, respect_canonical_cap: bool) {
        let remaining_contracts: Vec<String> =
            self.active_contracted_decls.keys().cloned().collect();
        for cname in remaining_contracts {
            if let Some(retired) = self.active_contracted_decls.remove(&cname) {
                if let Some(stub) = retired.sealed_stub {
                    if !respect_canonical_cap
                        || self
                            .env_canonical_type_defs
                            .contains_key(&retired.pinned_qname)
                        || self.env_canonical_type_defs.len() < MAX_SESSION_CANONICAL_TYPE_DEFS
                    {
                        self.env_canonical_type_defs
                            .insert(retired.pinned_qname, stub);
                    }
                } else {
                    self.env_canonical_type_defs.remove(&retired.pinned_qname);
                }
            }
        }
        let remaining_cfns = core::mem::take(&mut self.active_constrained_fns);
        for fname in remaining_cfns.keys() {
            self.constrained_fn_names.remove(fname);
        }
        self.active_impl_decls.clear();
        fail_closed_seal_or_evict_type_defs(
            &mut self.env_type_defs,
            &mut self.env_canonical_type_defs,
        );
    }

    fn reconcile_active_decls_and_type_defs_with_limit(
        &mut self,
        initial_needs_sweep: bool,
        respect_canonical_cap: bool,
        rebound_value_names: &HashSet<String>,
        newly_committed_decl_src_id: Option<usize>,
        max_sweep_steps: usize,
    ) {
        let mut needs_sweep = initial_needs_sweep;
        let mut sweep_steps = 0usize;
        let mut overflowed_budget = false;
        let mut retired_cfn_names: HashSet<String> = HashSet::new();
        loop {
            sweep_steps = sweep_steps.saturating_add(self.active_contracted_decls.len().max(1));
            let mut budget_exceeded = sweep_steps > max_sweep_steps;
            if budget_exceeded {
                overflowed_budget = true;
            }
            let to_retire: Vec<String> = if budget_exceeded {
                self.active_contracted_decls.keys().cloned().collect()
            } else {
                self.active_contracted_decls
                    .iter()
                    .filter(|(cname, crec)| {
                        sweep_steps = sweep_steps.saturating_add(
                            1usize
                                .saturating_add(crec.dep_local_qnames.len())
                                .saturating_add(crec.ctor_deps.len())
                                .saturating_add(crec.canonical_deps.len())
                                .saturating_add(crec.dep_value_names.len()),
                        );
                        if sweep_steps > max_sweep_steps {
                            overflowed_budget = true;
                            return true;
                        }
                        let is_from_earlier =
                            Some(crec.decl_src_id) != newly_committed_decl_src_id;
                        self.env_type_defs.contains_key(*cname)
                            || crec.dep_local_qnames.iter().any(
                                |(dep, (expected_qname, expected_sealed))| {
                                    self.current_local_type_state(dep)
                                        != Some((expected_qname.as_str(), *expected_sealed))
                                },
                            )
                            || crec.ctor_deps.iter().any(|(ctor, expected_adt_qname)| {
                                self.current_ctor_owner(ctor) != Some(expected_adt_qname.as_str())
                                    || self.current_local_type_is_record(ctor)
                            })
                            || crec.canonical_deps.iter().any(|(qname, expected_sealed)| {
                                self.current_canonical_type_sealed(qname)
                                    != Some(*expected_sealed)
                            })
                            || crec.dep_value_names.iter().any(|dep| {
                                retired_cfn_names.contains(dep)
                                    || (is_from_earlier && rebound_value_names.contains(dep))
                            })
                    })
                    .map(|(cname, _)| cname.clone())
                    .collect()
            };
            if overflowed_budget {
                budget_exceeded = true;
            }
            let retired_any_contract = !to_retire.is_empty();
            for cname in to_retire {
                if let Some(retired) = self.active_contracted_decls.remove(&cname) {
                    if let Some(stub) = retired.sealed_stub {
                        if !respect_canonical_cap
                            || self
                                .env_canonical_type_defs
                                .contains_key(&retired.pinned_qname)
                            || self.env_canonical_type_defs.len() < MAX_SESSION_CANONICAL_TYPE_DEFS
                        {
                            self.env_canonical_type_defs
                                .insert(retired.pinned_qname, stub);
                        } else {
                            needs_sweep = true;
                        }
                    } else {
                        needs_sweep = true;
                    }
                }
            }
            if retired_any_contract {
                needs_sweep = true;
            }
            let swept_any = if needs_sweep && !overflowed_budget {
                needs_sweep = false;
                let (changed, overflowed) =
                    self.sweep_dangling_env_type_defs_with_cap(&mut sweep_steps, max_sweep_steps);
                if overflowed {
                    overflowed_budget = true;
                    budget_exceeded = true;
                }
                changed
            } else {
                false
            };
            let mut retired_any_cfn = false;
            if !overflowed_budget && !self.active_constrained_fns.is_empty() {
                let cfns_to_retire: Vec<String> = self
                    .active_constrained_fns
                    .iter()
                    .filter(|(_, crec)| {
                        sweep_steps = sweep_steps.saturating_add(
                            1usize
                                .saturating_add(crec.dep_local_qnames.len())
                                .saturating_add(crec.ctor_deps.len())
                                .saturating_add(crec.canonical_deps.len())
                                .saturating_add(crec.dep_value_names.len()),
                        );
                        if sweep_steps > max_sweep_steps {
                            overflowed_budget = true;
                            return true;
                        }
                        let is_from_earlier =
                            Some(crec.decl_src_id) != newly_committed_decl_src_id;
                        let deps_valid = crec.dep_local_qnames.iter().all(
                            |(dep, (expected_qname, expected_sealed))| {
                                self.current_local_type_state(dep)
                                    == Some((expected_qname.as_str(), *expected_sealed))
                            },
                        ) && crec.ctor_deps.iter().all(|(ctor, expected_adt_qname)| {
                            self.current_ctor_owner(ctor) == Some(expected_adt_qname.as_str())
                                && !self.current_local_type_is_record(ctor)
                        }) && crec.canonical_deps.iter().all(|(qname, expected_sealed)| {
                            self.current_canonical_type_sealed(qname) == Some(*expected_sealed)
                        }) && crec.dep_value_names.iter().all(|dep| {
                            !retired_cfn_names.contains(dep)
                                && (!is_from_earlier || !rebound_value_names.contains(dep))
                        });
                        !deps_valid
                    })
                    .map(|(fname, _)| fname.clone())
                    .collect();
                if overflowed_budget {
                    budget_exceeded = true;
                }
                for fname in cfns_to_retire {
                    self.active_constrained_fns.remove(&fname);
                    self.constrained_fn_names.remove(&fname);
                    retired_cfn_names.insert(fname);
                    retired_any_cfn = true;
                }
            }
            if budget_exceeded || overflowed_budget {
                self.fail_closed_retire_active_decls(respect_canonical_cap);
                break;
            }
            if !retired_any_contract && !swept_any && !retired_any_cfn {
                break;
            }
        }
        // Retire any `impl` whose target or body local type, constructor,
        // canonical, or outer value dependency changed provenance, ownership,
        // sealed status, or binding identity so old impls never silently attach
        // to unrelated or newly sealed types or rebound bindings.
        let active_impls = core::mem::take(&mut self.active_impl_decls);
        if !overflowed_budget {
            for irec in active_impls {
                sweep_steps = sweep_steps.saturating_add(
                    1usize
                        .saturating_add(irec.dep_local_qnames.len())
                        .saturating_add(irec.ctor_deps.len())
                        .saturating_add(irec.canonical_deps.len())
                        .saturating_add(irec.dep_value_names.len()),
                );
                if sweep_steps > max_sweep_steps {
                    overflowed_budget = true;
                    break;
                }
                let is_from_earlier = Some(irec.decl_src_id) != newly_committed_decl_src_id;
                let deps_valid = irec.dep_local_qnames.iter().all(
                    |(dep, (expected_qname, expected_sealed))| {
                        self.current_local_type_state(dep)
                            == Some((expected_qname.as_str(), *expected_sealed))
                    },
                ) && irec.ctor_deps.iter().all(|(ctor, expected_adt_qname)| {
                    self.current_ctor_owner(ctor) == Some(expected_adt_qname.as_str())
                        && !self.current_local_type_is_record(ctor)
                }) && irec.canonical_deps.iter().all(|(qname, expected_sealed)| {
                    self.current_canonical_type_sealed(qname) == Some(*expected_sealed)
                }) && irec.dep_value_names.iter().all(|dep| {
                    !retired_cfn_names.contains(dep)
                        && (!is_from_earlier || !rebound_value_names.contains(dep))
                });
                if deps_valid {
                    self.active_impl_decls.push(irec);
                }
            }
            if overflowed_budget {
                self.fail_closed_retire_active_decls(respect_canonical_cap);
            }
        }
        let env_type_defs_ref = &self.env_type_defs;
        self.env_ctor_owners.retain(|ctor, owner_qname| {
            env_type_defs_ref.values().any(|ptdef| {
                matches!(
                    ptdef,
                    PortableTypeDef::Adt(adt)
                        if adt.qualified_name == *owner_qname
                            && !(adt.is_opaque && adt.sealed)
                            && adt.constructors.contains_key(ctor)
                )
            })
        });
        for crec in self.active_contracted_decls.values() {
            self.env_canonical_type_defs.remove(&crec.pinned_qname);
        }
        // Drop `DeclSourceEntry`s whose contracts, impls, and constrained
        // functions have all been retired or superseded.
        let live_decl_src_ids: HashSet<usize> = self
            .active_contracted_decls
            .values()
            .map(|r| r.decl_src_id)
            .chain(self.active_impl_decls.iter().map(|r| r.decl_src_id))
            .chain(self.active_constrained_fns.values().map(|r| r.decl_src_id))
            .collect();
        self.decl_sources.retain(|entry| {
            entry.has_trait
                || live_decl_src_ids.contains(&entry.id)
                || entry.constrained_fns.iter().any(|f| {
                    self.constrained_fn_names.contains(f)
                        && !self.active_constrained_fns.contains_key(f)
                })
        });
    }

    /// Prunes `env_canonical_type_defs` to entries transitively reachable from
    /// active contracts, active impls, live `env_type_defs`, `env_schemes`, and
    /// `env_module_schemes`, enforcing `MAX_SESSION_CANONICAL_TYPE_DEFS` via a
    /// priority FIFO BFS. Returns `true` if any key was evicted from
    /// `env_canonical_type_defs`.
    fn prune_canonical_type_defs(&mut self) -> bool {
        if self.env_canonical_type_defs.is_empty() {
            return false;
        }
        const MAX_PRUNE_STEPS: usize = 32_768;
        const MAX_SCHEME_SCAN_STEPS: usize = 24_576;
        let mut worklist: alloc::collections::VecDeque<String> = alloc::collections::VecDeque::new();
        let mut queued: HashSet<String> = HashSet::new();
        let mut reachable: HashSet<String> = HashSet::new();
        let mut steps = 0usize;

        let collect_pte_seeds = |root: &PortableTypeExpr,
                                 canonical: &BTreeMap<String, PortableTypeDef>,
                                 worklist: &mut alloc::collections::VecDeque<String>,
                                 queued: &mut HashSet<String>,
                                 steps: &mut usize,
                                 step_limit: usize| {
            let mut stack: Vec<&PortableTypeExpr> = vec![root];
            while let Some(cur) = stack.pop() {
                *steps = steps.saturating_add(1);
                if *steps > step_limit {
                    break;
                }
                match cur {
                    PortableTypeExpr::Named(name, args) => {
                        if canonical.contains_key(name) && queued.insert(name.clone()) {
                            worklist.push_back(name.clone());
                        }
                        for a in args {
                            stack.push(a);
                        }
                    }
                    PortableTypeExpr::List(e) | PortableTypeExpr::Neg(e) => stack.push(e),
                    PortableTypeExpr::Tuple(xs)
                    | PortableTypeExpr::Union(xs)
                    | PortableTypeExpr::Intersection(xs) => {
                        for x in xs {
                            stack.push(x);
                        }
                    }
                    PortableTypeExpr::Record { fields, .. } => {
                        for (_, fte) in fields {
                            stack.push(fte);
                        }
                    }
                    PortableTypeExpr::Function { arg, ret, .. } => {
                        stack.push(arg);
                        stack.push(ret);
                    }
                    PortableTypeExpr::Constrained { has_fields, ty, .. } => {
                        for hf in has_fields {
                            *steps = steps.saturating_add(1);
                            if *steps > step_limit {
                                break;
                            }
                            for (_, fte) in &hf.fields {
                                stack.push(fte);
                            }
                        }
                        stack.push(ty);
                    }
                    _ => {}
                }
            }
        };

        let collect_ptdef_seeds = |ptdef: &PortableTypeDef,
                                   canonical: &BTreeMap<String, PortableTypeDef>,
                                   worklist: &mut alloc::collections::VecDeque<String>,
                                   queued: &mut HashSet<String>,
                                   steps: &mut usize,
                                   step_limit: usize| {
            match ptdef {
                PortableTypeDef::Adt(adt) => {
                    if canonical.contains_key(&adt.qualified_name)
                        && queued.insert(adt.qualified_name.clone())
                    {
                        worklist.push_back(adt.qualified_name.clone());
                    }
                    for payload in adt.constructors.values().flatten() {
                        if *steps > step_limit {
                            break;
                        }
                        collect_pte_seeds(payload, canonical, worklist, queued, steps, step_limit);
                    }
                }
                PortableTypeDef::Record(rec) => {
                    if canonical.contains_key(&rec.qualified_name)
                        && queued.insert(rec.qualified_name.clone())
                    {
                        worklist.push_back(rec.qualified_name.clone());
                    }
                    for (_, fte) in &rec.fields {
                        if *steps > step_limit {
                            break;
                        }
                        collect_pte_seeds(fte, canonical, worklist, queued, steps, step_limit);
                    }
                }
                PortableTypeDef::Alias {
                    qualified_name,
                    target,
                    ..
                } => {
                    if canonical.contains_key(qualified_name)
                        && queued.insert(qualified_name.clone())
                    {
                        worklist.push_back(qualified_name.clone());
                    }
                    collect_pte_seeds(target, canonical, worklist, queued, steps, step_limit);
                }
                PortableTypeDef::Contract {
                    qualified_name,
                    base,
                    ..
                } => {
                    if canonical.contains_key(qualified_name)
                        && queued.insert(qualified_name.clone())
                    {
                        worklist.push_back(qualified_name.clone());
                    }
                    collect_pte_seeds(base, canonical, worklist, queued, steps, step_limit);
                }
            }
        };

        let collect_scheme_seeds = |scheme: &Scheme,
                                    canonical: &BTreeMap<String, PortableTypeDef>,
                                    worklist: &mut alloc::collections::VecDeque<String>,
                                    queued: &mut HashSet<String>,
                                    steps: &mut usize,
                                    step_limit: usize| {
            let mut ty_stack: Vec<&Ty> = vec![&scheme.ty];
            for (_, rc) in &scheme.record_constraints {
                for fty in rc.fields.values() {
                    ty_stack.push(fty);
                }
                if let Some(ref hom) = rc.homogeneous {
                    ty_stack.push(hom);
                }
            }
            for (_, hty) in &scheme.homogeneous_rows {
                ty_stack.push(hty);
            }
            while let Some(cur) = ty_stack.pop() {
                *steps = steps.saturating_add(1);
                if *steps > step_limit {
                    break;
                }
                match cur {
                    Ty::Named(qname, args) => {
                        if canonical.contains_key(qname) && queued.insert(qname.clone()) {
                            worklist.push_back(qname.clone());
                        }
                        for a in args {
                            ty_stack.push(a);
                        }
                    }
                    Ty::List(e) | Ty::Set(e) | Ty::Neg(e) => ty_stack.push(e),
                    Ty::Map(k, v) => {
                        ty_stack.push(k);
                        ty_stack.push(v);
                    }
                    Ty::Tuple(xs) | Ty::Union(xs) | Ty::Intersection(xs) => {
                        for x in xs {
                            ty_stack.push(x);
                        }
                    }
                    Ty::Function { arg, ret, .. } | Ty::EffectHandle { arg, ret, .. } => {
                        ty_stack.push(arg);
                        ty_stack.push(ret);
                    }
                    Ty::Record(row) | Ty::Variant(row) => {
                        let mut fr = row;
                        while let FieldRow::Extend { ty, tail, .. } = fr {
                            *steps = steps.saturating_add(1);
                            if *steps > step_limit {
                                break;
                            }
                            ty_stack.push(ty);
                            fr = tail;
                        }
                    }
                    _ => {}
                }
            }
        };

        let drain_bfs = |canonical: &BTreeMap<String, PortableTypeDef>,
                         worklist: &mut alloc::collections::VecDeque<String>,
                         queued: &mut HashSet<String>,
                         reachable: &mut HashSet<String>,
                         steps: &mut usize| {
            while let Some(qname) = worklist.pop_front() {
                *steps = steps.saturating_add(1);
                if reachable.len() >= MAX_SESSION_CANONICAL_TYPE_DEFS || *steps > MAX_PRUNE_STEPS {
                    break;
                }
                let Some(ptdef) = canonical.get(&qname) else {
                    continue;
                };
                if !reachable.insert(qname) {
                    continue;
                }
                collect_ptdef_seeds(
                    ptdef,
                    canonical,
                    worklist,
                    queued,
                    steps,
                    MAX_PRUNE_STEPS,
                );
            }
        };

        // Phase 1: seed highest-priority roots (active contracts, active impls,
        // then live `env_type_defs`) and expand their transitive closures into
        // `reachable` before scanning `env_schemes` or `env_module_schemes`, so
        // large scheme environments can never evict priority canonical deps.
        for crec in self.active_contracted_decls.values() {
            steps = steps.saturating_add(1);
            if steps > MAX_PRUNE_STEPS {
                break;
            }
            for qname in crec.canonical_deps.keys() {
                steps = steps.saturating_add(1);
                if steps > MAX_PRUNE_STEPS {
                    break;
                }
                if self.env_canonical_type_defs.contains_key(qname)
                    && queued.insert(qname.clone())
                {
                    worklist.push_back(qname.clone());
                }
            }
        }
        for irec in &self.active_impl_decls {
            steps = steps.saturating_add(1);
            if steps > MAX_PRUNE_STEPS {
                break;
            }
            for qname in irec.canonical_deps.keys() {
                steps = steps.saturating_add(1);
                if steps > MAX_PRUNE_STEPS {
                    break;
                }
                if self.env_canonical_type_defs.contains_key(qname)
                    && queued.insert(qname.clone())
                {
                    worklist.push_back(qname.clone());
                }
            }
        }
        for crec in self.active_constrained_fns.values() {
            steps = steps.saturating_add(1);
            if steps > MAX_PRUNE_STEPS {
                break;
            }
            for qname in crec.canonical_deps.keys() {
                steps = steps.saturating_add(1);
                if steps > MAX_PRUNE_STEPS {
                    break;
                }
                if self.env_canonical_type_defs.contains_key(qname)
                    && queued.insert(qname.clone())
                {
                    worklist.push_back(qname.clone());
                }
            }
        }
        drain_bfs(
            &self.env_canonical_type_defs,
            &mut worklist,
            &mut queued,
            &mut reachable,
            &mut steps,
        );

        for ptdef in self.env_type_defs.values() {
            steps = steps.saturating_add(1);
            if reachable.len() >= MAX_SESSION_CANONICAL_TYPE_DEFS || steps > MAX_PRUNE_STEPS {
                break;
            }
            collect_ptdef_seeds(
                ptdef,
                &self.env_canonical_type_defs,
                &mut worklist,
                &mut queued,
                &mut steps,
                MAX_PRUNE_STEPS,
            );
        }
        drain_bfs(
            &self.env_canonical_type_defs,
            &mut worklist,
            &mut queued,
            &mut reachable,
            &mut steps,
        );

        // Phase 2: seed `env_schemes` and `env_module_schemes` within a capped
        // scan budget so remaining steps always allow draining queued seeds.
        if reachable.len() < MAX_SESSION_CANONICAL_TYPE_DEFS && steps <= MAX_SCHEME_SCAN_STEPS {
            let mut scheme_keys: Vec<&String> = self.env_schemes.keys().collect();
            scheme_keys.sort();
            for key in scheme_keys {
                steps = steps.saturating_add(1);
                if steps > MAX_SCHEME_SCAN_STEPS {
                    break;
                }
                if let Some(sch) = self.env_schemes.get(key) {
                    collect_scheme_seeds(
                        sch,
                        &self.env_canonical_type_defs,
                        &mut worklist,
                        &mut queued,
                        &mut steps,
                        MAX_SCHEME_SCAN_STEPS,
                    );
                }
            }
            if steps <= MAX_SCHEME_SCAN_STEPS {
                let mut mod_stack: Vec<(&SessionModuleSchemes, usize)> = Vec::new();
                let mut mod_keys: Vec<&String> = self.env_module_schemes.keys().collect();
                mod_keys.sort();
                for key in mod_keys.into_iter().rev() {
                    if let Some(smods) = self.env_module_schemes.get(key) {
                        mod_stack.push((smods, 0));
                    }
                }
                while let Some((smods, depth)) = mod_stack.pop() {
                    steps = steps.saturating_add(1);
                    if steps > MAX_SCHEME_SCAN_STEPS {
                        break;
                    }
                    if depth > 32 {
                        continue;
                    }
                    let mut s_keys: Vec<&String> = smods.schemes.keys().collect();
                    s_keys.sort();
                    for sk in s_keys {
                        steps = steps.saturating_add(1);
                        if steps > MAX_SCHEME_SCAN_STEPS {
                            break;
                        }
                        if let Some(sch) = smods.schemes.get(sk) {
                            collect_scheme_seeds(
                                sch,
                                &self.env_canonical_type_defs,
                                &mut worklist,
                                &mut queued,
                                &mut steps,
                                MAX_SCHEME_SCAN_STEPS,
                            );
                        }
                    }
                    if steps > MAX_SCHEME_SCAN_STEPS {
                        break;
                    }
                    let mut sub_keys: Vec<&String> = smods.nested.keys().collect();
                    sub_keys.sort();
                    for subk in sub_keys.into_iter().rev() {
                        steps = steps.saturating_add(1);
                        if steps > MAX_SCHEME_SCAN_STEPS {
                            break;
                        }
                        if let Some(sub) = smods.nested.get(subk) {
                            mod_stack.push((sub, depth + 1));
                        }
                    }
                }
            }
            drain_bfs(
                &self.env_canonical_type_defs,
                &mut worklist,
                &mut queued,
                &mut reachable,
                &mut steps,
            );
        }

        let live_env_qnames: HashMap<&str, &PortableTypeDef> = self
            .env_type_defs
            .values()
            .map(|d| (portable_type_def_qname(d), d))
            .collect();
        let mut pruned_non_pinned = false;
        self.env_canonical_type_defs.retain(|k, v| {
            if self.pinned_builtin_canonical_defs.contains_key(k) {
                return false;
            }
            let keep = reachable.contains(k)
                && match live_env_qnames.get(k.as_str()) {
                    Some(env_def) => *env_def != v,
                    None => true,
                };
            if !keep {
                pruned_non_pinned = true;
            }
            keep
        });
        pruned_non_pinned
    }
}

fn intern_sym(symbols: &mut HashMap<String, SharedSymbol>, name: &str) -> SharedSymbol {
    if let Some(&sym) = symbols.get(name) {
        sym
    } else {
        let sym = SharedSymbol(symbols.len());
        symbols.insert(name.to_owned(), sym);
        sym
    }
}

/// Maximum AST steps permitted when analyzing direct top-level exports of an
/// inline `module do ... end` block for pre-hoist `use` filtering.
const MAX_INLINE_MOD_ANALYSIS_STEPS: usize = 4096;
/// Maximum nested inline submodule depth inspected by `analyze_inline_module_exports`.
const MAX_INLINE_MOD_ANALYSIS_DEPTH: usize = 8;

/// Summary of strictly type-only exported names (no co-exported runtime
/// binding under the same exported name) for an inline `module do ... end` block.
#[derive(Debug, Clone, Default)]
struct InlineModExportSummary {
    type_only_exports: HashSet<String>,
    nested: HashMap<String, InlineModExportSummary>,
}

impl InlineModExportSummary {
    fn is_empty(&self) -> bool {
        self.type_only_exports.is_empty() && self.nested.is_empty()
    }
}

fn extract_ast_mod_path<'a>(
    mut expr: &'a AST,
    sym_to_name: &'a HashMap<SharedSymbol, String>,
) -> Option<(&'a str, Vec<&'a str>)> {
    let mut rev_segs: Vec<&'a str> = Vec::new();
    for _ in 0..=MAX_INLINE_MOD_ANALYSIS_DEPTH {
        match expr {
            AST::Base(Base::Symbol(sym)) => {
                let root = sym_to_name.get(sym)?.as_str();
                rev_segs.reverse();
                return Some((root, rev_segs));
            }
            AST::Base(Base::Field(outer, field)) => {
                rev_segs.push(field.as_str());
                expr = &outer.item;
            }
            _ => return None,
        }
    }
    None
}

fn inline_mod_summary_cost_capped(summary: &InlineModExportSummary, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let mut cost = 0usize;
    let mut stack: Vec<&InlineModExportSummary> = vec![summary];
    while let Some(cur) = stack.pop() {
        cost = cost
            .saturating_add(1)
            .saturating_add(cur.type_only_exports.len())
            .saturating_add(cur.nested.len());
        if cost >= cap {
            return cap;
        }
        for sub in cur.nested.values() {
            stack.push(sub);
        }
    }
    cost.min(cap)
}

fn clone_inline_mod_summary_budgeted(
    summary: &InlineModExportSummary,
    steps: &mut usize,
) -> Option<InlineModExportSummary> {
    let rem = MAX_INLINE_MOD_ANALYSIS_STEPS.saturating_sub(*steps);
    let cost = inline_mod_summary_cost_capped(summary, rem.saturating_add(1));
    *steps = steps.saturating_add(cost);
    if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
        return None;
    }
    Some(summary.clone())
}

type LexicalModFrame<'a> = (
    &'a HashSet<String>,
    &'a HashMap<String, InlineModExportSummary>,
);

fn resolve_lexical_mod<'a>(
    root: &str,
    runtime_names: &'a HashSet<String>,
    local_nested: &'a HashMap<String, InlineModExportSummary>,
    enclosing: &[LexicalModFrame<'a>],
    outer_mods: &'a HashMap<String, InlineModExportSummary>,
) -> Option<&'a InlineModExportSummary> {
    if runtime_names.contains(root) {
        return local_nested.get(root);
    }
    for &(frame_runtime, frame_nested) in enclosing.iter().rev() {
        if frame_runtime.contains(root) {
            return frame_nested.get(root);
        }
    }
    outer_mods.get(root)
}

/// Analyzes direct top-level statements of an inline `module do ... end` body in
/// forward order (without descending into nested `Base::Block`s) and returns
/// strictly type-only exported names honoring `@pub` and `@pub use` rules.
/// Metered against `MAX_INLINE_MOD_ANALYSIS_STEPS` and fails closed to an empty
/// summary on overflow or wildcard `use`.
fn analyze_inline_module_exports(
    body: &AST,
    vis: crate::construct::tree::ModuleVisibility,
    sym_to_name: &HashMap<SharedSymbol, String>,
    outer_mods: &HashMap<String, InlineModExportSummary>,
) -> InlineModExportSummary {
    let mut steps = 0usize;
    analyze_inline_module_exports_inner(body, vis, sym_to_name, outer_mods, &[], &mut steps, 0)
        .unwrap_or_default()
}

fn analyze_inline_module_exports_inner(
    body: &AST,
    vis: crate::construct::tree::ModuleVisibility,
    sym_to_name: &HashMap<SharedSymbol, String>,
    outer_mods: &HashMap<String, InlineModExportSummary>,
    enclosing: &[LexicalModFrame<'_>],
    steps: &mut usize,
    depth: usize,
) -> Option<InlineModExportSummary> {
    if depth > MAX_INLINE_MOD_ANALYSIS_DEPTH {
        return None;
    }
    let mut type_names: HashSet<String> = HashSet::new();
    let mut runtime_names: HashSet<String> = HashSet::new();
    let mut local_nested: HashMap<String, InlineModExportSummary> = HashMap::new();
    let mut has_pub = false;
    let mut pub_entries: Vec<(String, String)> = Vec::new();
    let mut has_wildcard_use = false;

    let mut visit_stmt = |stmt: &AST| -> Option<()> {
        *steps = steps.saturating_add(1);
        if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
            return None;
        }
        match stmt {
            AST::Base(Base::TypeDecl(td)) => {
                type_names.insert(td.name.clone());
            }
            AST::Base(Base::EffectAlias(name, _)) => {
                type_names.insert(name.clone());
            }
            AST::Base(Base::Assign(pat, rhs)) => {
                let mut unwrapped = &pat.item;
                while let Pattern::Typed(inner, _) = unwrapped {
                    unwrapped = &inner.item;
                }
                let mut new_nested_summary: Option<(String, InlineModExportSummary)> = None;
                if let Pattern::Symbol(sym) = unwrapped {
                    if let Some(name) = sym_to_name.get(sym) {
                        if let AST::Base(Base::Module(sub_body, sub_vis)) = &rhs.item {
                            if depth < MAX_INLINE_MOD_ANALYSIS_DEPTH {
                                let mut child_enclosing: Vec<LexicalModFrame<'_>> =
                                    Vec::with_capacity(enclosing.len() + 1);
                                child_enclosing.extend_from_slice(enclosing);
                                child_enclosing.push((&runtime_names, &local_nested));
                                let sub_summary = analyze_inline_module_exports_inner(
                                    &sub_body.item,
                                    *sub_vis,
                                    sym_to_name,
                                    outer_mods,
                                    &child_enclosing,
                                    steps,
                                    depth + 1,
                                )?;
                                if !sub_summary.is_empty() {
                                    new_nested_summary = Some((name.clone(), sub_summary));
                                }
                            }
                        } else if let Some((root, segs)) =
                            extract_ast_mod_path(&rhs.item, sym_to_name)
                        {
                            let mut src = resolve_lexical_mod(
                                root,
                                &runtime_names,
                                &local_nested,
                                enclosing,
                                outer_mods,
                            );
                            for seg in segs {
                                src = src.and_then(|m| m.nested.get(seg));
                            }
                            if let Some(sub) = src.filter(|m| !m.is_empty()) {
                                let cloned = clone_inline_mod_summary_budgeted(sub, steps)?;
                                new_nested_summary = Some((name.clone(), cloned));
                            }
                        }
                    }
                }
                let mut names = BTreeMap::new();
                collect_pattern_names(&pat.item, sym_to_name, false, &mut names);
                *steps = steps.saturating_add(names.len());
                if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
                    return None;
                }
                for name in names.into_keys() {
                    local_nested.remove(&name);
                    runtime_names.insert(name);
                }
                if let Some((target_name, summary)) = new_nested_summary {
                    local_nested.insert(target_name, summary);
                }
            }
            AST::Base(Base::DeclareMut(pat, _)) => {
                let mut names = BTreeMap::new();
                collect_pattern_names(&pat.item, sym_to_name, true, &mut names);
                *steps = steps.saturating_add(names.len());
                if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
                    return None;
                }
                for name in names.into_keys() {
                    local_nested.remove(&name);
                    runtime_names.insert(name);
                }
            }
            AST::Base(Base::Effect(_, name)) => {
                local_nested.remove(name);
                runtime_names.insert(name.clone());
            }
            AST::Base(Base::Trait(decl)) => {
                type_names.insert(decl.name.clone());
                local_nested.remove(&decl.name);
                runtime_names.insert(decl.name.clone());
                for m in &decl.methods {
                    *steps = steps.saturating_add(1);
                    if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
                        return None;
                    }
                    local_nested.remove(&m.name);
                    runtime_names.insert(m.name.clone());
                }
            }
            AST::Base(Base::Use(spec)) => {
                let mut src_mod = resolve_lexical_mod(
                    &spec.root_name,
                    &runtime_names,
                    &local_nested,
                    enclosing,
                    outer_mods,
                );
                for seg in &spec.path {
                    src_mod = src_mod.and_then(|m| m.nested.get(&seg.item));
                }
                match &spec.items {
                    UseItems::Whole(local_sym) => {
                        if let Some(name) = sym_to_name.get(&local_sym.item) {
                            let aliased_summary = match src_mod.filter(|m| !m.is_empty()) {
                                Some(sub) => Some(clone_inline_mod_summary_budgeted(sub, steps)?),
                                None => None,
                            };
                            local_nested.remove(name);
                            if let Some(summary) = aliased_summary {
                                local_nested.insert(name.clone(), summary);
                            }
                            runtime_names.insert(name.clone());
                            if spec.is_pub {
                                has_pub = true;
                                pub_entries.push((name.clone(), name.clone()));
                            }
                        }
                    }
                    UseItems::Named(entries) => {
                        let mut resolved_entries: Vec<(
                            String,
                            bool,
                            Option<InlineModExportSummary>,
                        )> = Vec::with_capacity(entries.len());
                        for (orig_field, local_sym) in entries {
                            *steps = steps.saturating_add(1);
                            if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
                                return None;
                            }
                            if let Some(name) = sym_to_name.get(&local_sym.item) {
                                let is_type_only = src_mod
                                    .is_some_and(|m| m.type_only_exports.contains(orig_field));
                                let nested_sub = if is_type_only {
                                    None
                                } else if let Some(sub) = src_mod
                                    .and_then(|m| m.nested.get(orig_field))
                                    .filter(|m| !m.is_empty())
                                {
                                    Some(clone_inline_mod_summary_budgeted(sub, steps)?)
                                } else {
                                    None
                                };
                                resolved_entries.push((name.clone(), is_type_only, nested_sub));
                            }
                        }
                        for (name, is_type_only, nested_sub) in resolved_entries {
                            if is_type_only {
                                type_names.insert(name.clone());
                            } else {
                                local_nested.remove(&name);
                                if let Some(sub) = nested_sub {
                                    local_nested.insert(name.clone(), sub);
                                }
                                runtime_names.insert(name.clone());
                            }
                            if spec.is_pub {
                                has_pub = true;
                                pub_entries.push((name.clone(), name));
                            }
                        }
                    }
                    UseItems::Wildcard => {
                        has_wildcard_use = true;
                        if spec.is_pub {
                            has_pub = true;
                        }
                    }
                }
            }
            AST::Base(Base::Pub(entries)) => {
                has_pub = true;
                for (local, exported) in entries.iter() {
                    *steps = steps.saturating_add(1);
                    if *steps > MAX_INLINE_MOD_ANALYSIS_STEPS {
                        return None;
                    }
                    pub_entries.push((local.item.clone(), exported.item.clone()));
                }
            }
            _ => {}
        }
        Some(())
    };

    match body {
        AST::Base(Base::Block(xs)) => {
            for stmt in xs {
                visit_stmt(&stmt.item)?;
            }
        }
        other => {
            visit_stmt(other)?;
        }
    }

    if has_wildcard_use {
        return Some(InlineModExportSummary::default());
    }

    let explicit_pub = vis != crate::construct::tree::ModuleVisibility::InternalOpen || has_pub;
    if explicit_pub {
        let mut exported_types: HashSet<String> = HashSet::new();
        let mut exported_runtime: HashSet<String> = HashSet::new();
        let mut exported_nested: HashMap<String, InlineModExportSummary> = HashMap::new();
        for (local, exported) in pub_entries {
            if runtime_names.contains(&local) {
                exported_runtime.insert(exported.clone());
            }
            if type_names.contains(&local) {
                exported_types.insert(exported.clone());
            }
            if let Some(sub) = local_nested.get(&local) {
                let cloned = clone_inline_mod_summary_budgeted(sub, steps)?;
                exported_nested.insert(exported, cloned);
            }
        }
        for rn in exported_runtime {
            exported_types.remove(&rn);
        }
        Some(InlineModExportSummary {
            type_only_exports: exported_types,
            nested: exported_nested,
        })
    } else {
        let type_only_exports = type_names
            .into_iter()
            .filter(|t| !runtime_names.contains(t))
            .collect();
        Some(InlineModExportSummary {
            type_only_exports,
            nested: local_nested,
        })
    }
}

fn collect_pattern_names(
    pattern: &Pattern<SharedSymbol>,
    sym_to_name: &HashMap<SharedSymbol, String>,
    is_mut: bool,
    out: &mut BTreeMap<String, bool>,
) {
    match pattern {
        Pattern::Symbol(sym) => {
            if let Some(name) = sym_to_name.get(sym) {
                out.insert(name.clone(), is_mut);
            }
        }
        Pattern::Label(_, inner) => collect_pattern_names(&inner.item, sym_to_name, is_mut, out),
        Pattern::Tuple(elems) => {
            for elem in elems {
                collect_pattern_names(&elem.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::List { head, rest } => {
            for elem in head {
                collect_pattern_names(&elem.item, sym_to_name, is_mut, out);
            }
            if let Some(r) = rest {
                collect_pattern_names(&r.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_names(&p.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::Typed(inner, _) => collect_pattern_names(&inner.item, sym_to_name, is_mut, out),
        Pattern::As(alias, inner) => {
            if let Some(name) = sym_to_name.get(&alias.item) {
                out.insert(name.clone(), is_mut);
            }
            collect_pattern_names(&inner.item, sym_to_name, is_mut, out);
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_names(&first.item, sym_to_name, is_mut, out);
            }
        }
        Pattern::Wildcard | Pattern::Lit(_) => {}
    }
}

fn merge_macro_module(target: &mut MacroModule, incoming: MacroModule) {
    for (k, v) in incoming.macros {
        target.macros.insert(k, v);
    }
    for (k, sub) in incoming.submodules {
        let entry = target.submodules.entry(k).or_default();
        merge_macro_module(entry, sub);
    }
}

/// Returns `true` when `data` is a concrete scalar primitive or empty
/// collection that cannot hold `std.map`, a closure, or an opaque record.
fn data_is_safe_primitive_for_unbound_var(data: &Data) -> bool {
    match data {
        Data::Unit
        | Data::Integer(_)
        | Data::Float(_)
        | Data::Rat(_)
        | Data::Boolean(_)
        | Data::String(_)
        | Data::Keyword(_)
        | Data::Bytes(_)
        | Data::FloatArray(_)
        | Data::Regex(_) => true,
        Data::List(xs) => xs.is_empty(),
        Data::Map(m) => m.is_empty(),
        Data::Set(s) => s.is_empty(),
        _ => false,
    }
}

/// Derives a template `Ty::Record` describing persisted [`Session`] bindings so
/// static trait resolution works seamlessly on previously bound values (such as
/// `Int`, `String`, records, lists, maps, sets, and declared ADT values).
/// Polymorphic prelude function schemes are provided separately by
/// `Session::env_schemes`.
fn infer_session_env_ty(
    values: &BTreeMap<String, Data>,
    adt_ctors: &HashMap<String, String>,
    env_module_schemes: &HashMap<String, SessionModuleSchemes>,
    has_builtin_std: bool,
    strict_typecheck: bool,
) -> Ty {
    let mut fields = BTreeMap::new();
    for (name, val) in values {
        let ty = if let Some(smods) = env_module_schemes.get(name) {
            infer_module_data_template_ty(val, adt_ctors, smods, strict_typecheck)
        } else if has_builtin_std && name == "std" {
            infer_std_root_template_ty(val, adt_ctors, strict_typecheck)
        } else {
            infer_data_template_ty(val, adt_ctors, false, strict_typecheck)
        };
        fields.insert(name.clone(), ty);
    }
    Ty::Record(FieldRow::from_fields(fields, None))
}

fn infer_module_data_template_ty(
    data: &Data,
    adt_ctors: &HashMap<String, String>,
    smods: &SessionModuleSchemes,
    strict_typecheck: bool,
) -> Ty {
    if smods.truncated_opaque || has_std_map_path_exports(&smods.std_map_path_exports) {
        return std_map_path_module_ty();
    }
    if let Data::Record(map) = data {
        let mut fields = BTreeMap::new();
        for (k, v) in map.iter() {
            let fty = if let Some(sub) = smods.nested.get(k) {
                infer_module_data_template_ty(v, adt_ctors, sub, strict_typecheck)
            } else if let Some(sch) = smods.schemes.get(k) {
                if sch.ty_vars.is_empty() && sch.row_vars.is_empty() && sch.trait_bounds.is_empty()
                {
                    sch.ty.clone()
                } else {
                    infer_data_template_ty(v, adt_ctors, true, strict_typecheck)
                }
            } else {
                infer_data_template_ty(v, adt_ctors, true, strict_typecheck)
            };
            fields.insert(k.clone(), fty);
        }
        Ty::Record(FieldRow::from_fields(fields, None))
    } else {
        infer_data_template_ty(data, adt_ctors, false, strict_typecheck)
    }
}

fn infer_std_root_template_ty(
    data: &Data,
    adt_ctors: &HashMap<String, String>,
    strict_typecheck: bool,
) -> Ty {
    if let Data::Record(map) = data {
        let mut fields = BTreeMap::new();
        for (k, v) in map.iter() {
            let fty = if k == "map" {
                std_map_path_module_ty()
            } else {
                infer_data_template_ty(v, adt_ctors, true, strict_typecheck)
            };
            fields.insert(k.clone(), fty);
        }
        Ty::Record(FieldRow::from_fields(fields, None))
    } else {
        infer_data_template_ty(data, adt_ctors, false, strict_typecheck)
    }
}

fn infer_data_template_ty(
    data: &Data,
    adt_ctors: &HashMap<String, String>,
    in_record: bool,
    strict_typecheck: bool,
) -> Ty {
    let fail_closed_opaque = in_record || strict_typecheck;
    match data {
        Data::Unit => Ty::Unit,
        Data::Integer(_) => Ty::Int,
        Data::Float(_) => Ty::Float,
        Data::Rat(_) => Ty::Rat,
        Data::Boolean(_) => Ty::Bool,
        Data::String(_) => Ty::String,
        Data::Keyword(_) => Ty::Keyword,
        Data::Bytes(_) => Ty::Bytes,
        Data::FloatArray(_) => Ty::FloatArray,
        Data::Regex(_) => Ty::Regex,
        Data::Tuple(elems) => Ty::Tuple(
            elems
                .iter()
                .map(|e| infer_data_template_ty(e, adt_ctors, in_record, strict_typecheck))
                .collect(),
        ),
        Data::List(elems) => {
            let elem_ty = elems
                .first()
                .map(|e| infer_data_template_ty(e, adt_ctors, in_record, strict_typecheck))
                .unwrap_or(Ty::Var(TyVarId(0)));
            Ty::List(Box::new(elem_ty))
        }
        Data::Map(entries) => {
            let (k_ty, v_ty) = entries
                .iter()
                .next()
                .map(|(k, v)| {
                    (
                        infer_data_template_ty(k, adt_ctors, in_record, strict_typecheck),
                        infer_data_template_ty(v, adt_ctors, in_record, strict_typecheck),
                    )
                })
                .unwrap_or((Ty::Var(TyVarId(0)), Ty::Var(TyVarId(0))));
            Ty::Map(Box::new(k_ty), Box::new(v_ty))
        }
        Data::Set(elems) => {
            let elem_ty = elems
                .iter()
                .next()
                .map(|e| infer_data_template_ty(e, adt_ctors, in_record, strict_typecheck))
                .unwrap_or(Ty::Var(TyVarId(0)));
            Ty::Set(Box::new(elem_ty))
        }
        Data::Record(map) => {
            let fields = map
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        infer_data_template_ty(v, adt_ctors, true, strict_typecheck),
                    )
                })
                .collect();
            Ty::Record(FieldRow::from_fields(fields, None))
        }
        Data::Label(lbl) => {
            if let Some(adt_name) = adt_ctors.get(lbl.0.as_str()) {
                Ty::Named(adt_name.clone(), Vec::new())
            } else if fail_closed_opaque {
                opaque_session_value_ty()
            } else {
                Ty::Var(TyVarId(0))
            }
        }
        Data::Effect(eff) => {
            if fail_closed_opaque {
                opaque_session_value_ty()
            } else {
                Ty::EffectHandle {
                    tag: crate::common::EffectTag {
                        id: eff.0.raw().max(100),
                        name: eff.1.clone(),
                    },
                    arg: Box::new(Ty::Var(TyVarId(0))),
                    ret: Box::new(Ty::Var(TyVarId(0))),
                }
            }
        }
        // Unschemed closures, lambdas, builtins, partial builtins, and other
        // opaque runtime values fail closed to `opaque_session_value_ty()`
        // inside records or whenever strict session type-checking is active.
        _ => {
            if fail_closed_opaque {
                opaque_session_value_ty()
            } else {
                Ty::Var(TyVarId(0))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_balanced_input_aligns_do_end_punning_and_field_access_with_reader() {
        let balanced_cases = [
            "{ do = 1, end = 2 }",
            "{ do, end }",
            "{ end, do }",
            "{ do, x }",
            "{ x, end }",
            "r.do",
            "r.end",
            ".do",
            ".end",
            "xs |> map .do",
            "xs |> map .end",
            "Record { ..r, end }",
            "Record { ..r, do }",
            "Record { do }",
            "Record { end }",
            "Record { do, end }",
            "Record {\n    do\n}",
            "Record {\n    end\n}",
            "Record {\n    ..r,\n    end\n}",
            "Record {\n    start,\n    end ;; trailing note\n}",
            "Record {\n    do ;; trailing note\n}",
            "record Span = { do :: Int, end :: Int }",
            "do = 1",
            "end = 2",
            "actions A for G do\n    end = _ -> 1\nend",
            "{ do = do 1 end, end = do 2 end }",
            "#{ do 1 end }",
            "#(do % + 1 end)",
            "#(% + 1)",
            "if r.end do 1 else if { do, end }.do == 1 do 2 else 3 end",
            "do\n    r = { do, end }\n    s = Record { ..r, end }\n    (r.do, s.end)\nend",
        ];
        for case in balanced_cases {
            assert!(
                is_balanced_input(case),
                "expected balanced input for: {}",
                case
            );
        }

        // Every punning or field-access form embedded inside an unclosed `do` block
        // must remain unbalanced so the REPL keeps buffering until the real `end`.
        let unclosed_cases = [
            "do\n    r = { do = 1, end = 2 }\n",
            "do\n    r = { do, end }\n",
            "do\n    r = { x, end }\n",
            "do\n    r = { do, x }\n",
            "do\n    r.do\n",
            "do\n    r.end\n",
            "do\n    xs |> map .do\n",
            "do\n    xs |> map .end\n",
            "do\n    Record { ..r, end }\n",
            "do\n    Record { ..r, do }\n",
            "do\n    Record { do }\n",
            "do\n    Record { end }\n",
            "do\n    do = 1\n    end = 2\n",
            "actions A for G do\n    end = _ -> 1\n",
            "Record {\n    ..r,\n    end",
            "Record {\n    ..r,\n    end\n",
            "Record {\n    end",
            "{ do = do 1 end, end = do 2",
            "#{ do 1",
            "#(do % + 1",
            "#(% + 1",
            "if r.end do\n    1\nelse if { do, end }.do == 1 do\n    2\n",
        ];
        for case in unclosed_cases {
            assert!(
                !is_balanced_input(case),
                "expected unbalanced input for: {}",
                case
            );
        }

        // Bare non-nominal `do { end }` stays a mismatched delimiter (not punning)
        // so the REPL submits it to the compiler immediately rather than hanging.
        assert!(is_balanced_input("do { end }"));
    }

    #[test]
    fn is_balanced_input_resets_label_and_op_across_newlines_and_comments() {
        // Same-line nominal record punning is balanced.
        assert!(is_balanced_input("Rec { do }"));

        // A label on a preceding line (with or without a trailing `;;` comment
        // or `;` statement separator) does not make a `{` on the next line a
        // nominal record constructor.
        assert!(!is_balanced_input("x = None\n{ do }"));
        assert!(!is_balanced_input("x = None ;; comment\n{ do }"));
        assert!(!is_balanced_input("x = None; { do }"));

        // A trailing `.` operator on a preceding line (or before a `;;` comment
        // or `;` separator) does not exempt `do` from opening a block.
        assert!(!is_balanced_input("r.\ndo 1\n"));
        assert!(!is_balanced_input("r. ;; comment\ndo 1\n"));
        assert!(!is_balanced_input("r.; do 1\n"));

        // Inside `(...)`, newlines are ignored (matching `Reader::form`), while
        // `[...]` list newlines insert a synthetic comma (matching `Reader::list`).
        assert!(is_balanced_input("(Rec\n{ do })"));
        assert!(!is_balanced_input("[None\n{ do }]"));
        assert!(!is_balanced_input("Rec\n{ do }"));
    }

    #[test]
    fn is_balanced_input_handles_shebang_discards_and_freed_rx_hash_forms() {
        // `rx` is an ordinary identifier (ad-hoc regexes use `/.../` only), so
        // `rx{...}` and `rx:i{...}` are parsed as ordinary identifier + curly
        // block/map rather than grammar rule bodies.
        let balanced_rx_cases = [
            "rx = /a | b/",
            "rx{ a = do 1 end }",
            "rx { :a 1 }",
            "rx:i{ :a 1 }",
        ];
        for case in balanced_rx_cases {
            assert!(
                is_balanced_input(case),
                "expected balanced rx input for: {}",
                case
            );
        }

        let unclosed_rx_cases = [
            "rx{ a = do\n    1",
            "rx{ a = do\n    1 }",
            "rx{ do }",
            "rx:i{ a = do\n    1 }",
            "rx { :a do\n    1",
        ];
        for case in unclosed_rx_cases {
            assert!(
                !is_balanced_input(case),
                "expected unbalanced rx input for: {}",
                case
            );
        }

        // `#;` is rejected as a lex error at `#` by `Lexer`, so `#; end` does
        // not swallow `end` as a comment and hang continuation buffering, while
        // real `;;` line comments still skip to end of line and single `;` acts
        // as a statement separator.
        assert!(Lexer::lex(Source::source("do\n    #; end\n")).is_err());
        assert!(is_balanced_input("do\n    #; end\n"));
        assert!(is_balanced_input("do\n    #; end\n    1\n"));
        assert!(is_balanced_input("#; end"));
        assert!(!is_balanced_input("do\n    ;; end\n    1\n"));
        assert!(is_balanced_input("do\n    ; end\n"));

        // Line-1 POSIX `#!` shebangs are still skipped cleanly.
        assert!(is_balanced_input("#!/usr/bin/env kk"));
        assert!(is_balanced_input("#!/usr/bin/env kk (unclosed\n1"));
        assert!(is_balanced_input("#!/usr/bin/env kk\ndo\n    1\nend"));
        assert!(!is_balanced_input("#!/usr/bin/env kk\ndo\n    1\n"));

        // `#_` structural discards preserve surrounding record punning, nominal
        // label adjacency, and `if ... else if` chaining while keeping unclosed
        // discarded forms unbalanced.
        let balanced_discard_cases = [
            "Record { #_ 1 do }",
            "Record {\n    #_ :ignored\n    do\n}",
            "Record { a = 1, #_ 2 end }",
            "Record { #_ (1 + 2) do }",
            "Record { #_ user.do end }",
            "Record { #_ (f x).end do }",
            "Record { #_ -5 do }",
            "Record { #_ ..r do }",
            "Record { #_ @pub { a, b } do }",
            "Record { #_ #_ 1 2 do }",
            "Rec #_ 1 { do }",
            "Rec #_ Rec2 { do } { end }",
            "#_ Rec { do }",
            "#_ Rec { end }",
            "#_ (Record { #_ 1 do })",
            "#_ do\n    1\nend",
            "#_ #_ (1) (2)",
            "if a do\n    #_ else\n    1\nelse if b do\n    2\nend",
            "if a do\n    #_ do\n        1\n    end\n    2\nelse if b do\n    3\nend",
            "do\n    #_ end\n",
            "(#_ )",
            "token = { a = do 1 end }",
            "rule -> { a = do 1 end }",
        ];
        for case in balanced_discard_cases {
            assert!(
                is_balanced_input(case),
                "expected balanced `#_` input for: {}",
                case
            );
        }

        let unclosed_discard_cases = [
            "#_ (1 + 2",
            "#_ #_ (1) (2",
            "#_ do\n    1\n",
            "#_ \"unclosed",
            "#_ ;; comment\n(1 + 2",
            "Rec #_ 1\n{ do }",
            "#_ token { do }",
            "token = { a = do 1 }",
            "rule -> { a = do 1 }",
            "do\n    #_ (1 + 2)\n",
        ];
        for case in unclosed_discard_cases {
            assert!(
                !is_balanced_input(case),
                "expected unbalanced `#_` input for: {}",
                case
            );
        }
    }

    #[test]
    fn is_balanced_input_handles_grammar_adverbs_and_dotted_actions() {
        let balanced = [
            "grammar:a Calc do\n    token num { \\d+ }\nend",
            "grammar:a:i Calc do\n    rule top { <num> }\n    token num { \\d+ }\nend",
            "g = grammar:a do\n    token num { \\d+ }\nend",
            "actions Eval for calc.Calc do\n    num = ctx -> ctx.text\nend",
            "actions Eval for pkg.inner.Calc do\n    num = ctx -> ctx.text\nend",
        ];
        for case in balanced {
            assert!(
                is_balanced_input(case),
                "expected balanced grammar/actions input for: {}",
                case
            );
        }

        let incomplete = [
            "grammar:a Calc do\n    token num { \\d+ }",
            "grammar:a:i Calc do",
            "grammar:a do\n    token num { \\d+",
            "actions Eval for calc.Calc do\n    num = ctx -> ctx.text",
            "actions Eval for pkg.inner.Calc do",
        ];
        for case in incomplete {
            assert!(
                !is_balanced_input(case),
                "expected incomplete grammar/actions input for: {}",
                case
            );
        }
    }

    #[test]
    fn w12a_session_persists_aliased_and_module_reexported_std_map_path_fns() {
        // 1. Aliased named imports (`use std.map.{ get-in as gi, ... }`) persist
        //    nested-map path typing and bare/unsound rejection across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("use std.map.{ get-in as gi, assoc-in as ai, update-in as ui }")
                .expect("aliased std.map imports must succeed");

            let ok_get = sess
                .eval_str("gi [:a, :b] { :a { :b 41 } } |> map-option inc")
                .expect("aliased gi valid nested call must succeed");
            assert_eq!(ok_get.to_string(), "Some 42");

            let ok_assoc = sess
                .eval_str("ai [:a, :b] 7 { :a { :b 1 } } |> gi [:a, :b]")
                .expect("aliased ai valid nested call must succeed");
            assert_eq!(ok_assoc.to_string(), "Some 7");

            let ok_update = sess
                .eval_str("ui [:a, :b] 0 inc { :a { :b 9 } } |> gi [:a, :b]")
                .expect("aliased ui valid nested call must succeed");
            assert_eq!(ok_update.to_string(), "Some 10");

            assert!(
                sess.eval_str("res :: Option[Int] = gi [] { :a 1 }\nres")
                    .is_err(),
                "aliased gi [] must reject unsound Option[Int] ascription on Prompt 2"
            );
            assert!(
                sess.eval_str("f = gi\nf").is_err(),
                "bare unapplied aliased gi must be rejected on Prompt 2"
            );
            assert!(
                sess.eval_str("f = ai\nf").is_err(),
                "bare unapplied aliased ai must be rejected on Prompt 2"
            );
            assert!(
                sess.eval_str("f = ui\nf").is_err(),
                "bare unapplied aliased ui must be rejected on Prompt 2"
            );
            assert!(
                sess.eval_str("r :: Map[Keyword, Int] = ai [:a, :b] 1 { :a 2 }\nr")
                    .is_err(),
                "aliased ai multi-segment unsound ascription must fail statically"
            );

            // Shadowing `gi` with a regular function clears path-fn tracking.
            sess.eval_str("gi = _ _ -> 99")
                .expect("shadowing aliased gi with regular function must succeed");
            assert_eq!(
                sess.eval_str("gi [:a] { :a 1 }")
                    .expect("shadowed gi must return Int"),
                Data::Integer(99)
            );
            assert!(
                sess.eval_str("x :: Option[Int] = gi [:a] { :a 1 }\nx")
                    .is_err(),
                "shadowed gi must no longer be typed as Option[Int]"
            );
        }

        // 2. Module aliases (`use std.map as sm`) and user module re-exports
        //    (`m = module do @pub use std.map.{ get-in } end`) preserve path-fn
        //    metadata and exclude path fns from structural records across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("use std.map as sm")
                .expect("module alias `use std.map as sm` must succeed");
            sess.eval_str(
                "m = module do\n\
                     @pub use std.map.{ get-in, assoc-in, update-in }\n\
                 end",
            )
            .expect("user module re-exporting std.map path fns must succeed");

            assert_eq!(
                sess.eval_str("sm.get-in [:a] { :a 5 } |> map-option inc")
                    .expect("sm.get-in valid call across prompts")
                    .to_string(),
                "Some 6"
            );
            assert_eq!(
                sess.eval_str("m.get-in [:a, :b] { :a { :b 8 } } |> map-option inc")
                    .expect("m.get-in valid call across prompts")
                    .to_string(),
                "Some 9"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = sm.get-in [] { :a 1 }\nx")
                    .is_err(),
                "sm.get-in [] must reject unsound Option[Int] across prompts"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = m.get-in [] { :a 1 }\nx")
                    .is_err(),
                "m.get-in [] must reject unsound Option[Int] across prompts"
            );
            assert!(
                sess.eval_str("f = sm.get-in\nf").is_err(),
                "bare sm.get-in must be rejected across prompts"
            );
            assert!(
                sess.eval_str("f = m.get-in\nf").is_err(),
                "bare m.get-in must be rejected across prompts"
            );
            assert!(
                sess.eval_str("id = x -> x\n(id sm).get-in [] { :a 1 }")
                    .is_err(),
                "extracting sm.get-in via id sm must be rejected across prompts"
            );
            assert!(
                sess.eval_str("id = x -> x\n(id m).get-in [] { :a 1 }")
                    .is_err(),
                "extracting m.get-in via id m must be rejected across prompts"
            );

            // Re-importing from persisted user module `m` with a local alias
            // propagates path-fn tracking to Prompt 3.
            sess.eval_str("use m.{ get-in as mgi }")
                .expect("aliased import from persisted user module m must succeed");
            assert_eq!(
                sess.eval_str("mgi [:a] { :a 12 } |> map-option inc")
                    .expect("mgi valid call on Prompt 3")
                    .to_string(),
                "Some 13"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = mgi [] { :a 1 }\nx")
                    .is_err(),
                "mgi [] must reject unsound Option[Int] on Prompt 3"
            );
            assert!(
                sess.eval_str("f = mgi\nf").is_err(),
                "bare mgi must be rejected on Prompt 3"
            );
        }
    }

    #[test]
    fn w12a_r2_session_h3_b_h1_and_m1_regressions() {
        // R2-A-H3 (trigger 1): `use std.map.{ get-in as not }` must NOT hijack `prelude_not_sym`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("use std.map.{ get-in as not }")
                .expect("aliasing get-in as not must succeed");
            assert!(
                sess.eval_str("b :: Bool = not true\nb").is_err(),
                "aliased get-in named `not` must not typecheck as Bool negation"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = not [] { :a 1 }\nx")
                    .is_err(),
                "aliased get-in named `not` must reject empty-path Option[Int]"
            );
            assert!(
                sess.eval_str("f = not\nf").is_err(),
                "bare aliased get-in named `not` must be rejected"
            );
            assert_eq!(
                sess.eval_str("not [:a] { :a 1 } |> map-option inc")
                    .expect("aliased get-in named `not` must still work as get-in")
                    .to_string(),
                "Some 2"
            );
        }

        // R2-A-H3 (trigger 2): `use std.map.{ get-in as std }` and `deep-merge as std`
        // must NOT authenticate `std` as `std_root_sym`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("use std.map.{ get-in as std }")
                .expect("aliasing get-in as std must succeed");
            assert_eq!(
                sess.eval_str("std [:a] { :a 5 } |> map-option inc")
                    .expect("aliased get-in named `std` must work as get-in")
                    .to_string(),
                "Some 6"
            );
            assert!(
                sess.eval_str("std.map").is_err(),
                "aliased get-in named `std` must not authenticate as std_root_sym"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = std [] { :a 1 }\nx")
                    .is_err(),
                "aliased get-in named `std` must reject empty-path Option[Int]"
            );

            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str("use std.map.{ deep-merge as std }")
                .expect("aliasing deep-merge as std must succeed");
            assert!(
                sess2
                    .eval_str("x :: Option[Int] = std.map.get-in [:a] { :a 1 }\nx")
                    .is_err(),
                "aliased deep-merge named `std` must not authenticate as std_root_sym"
            );
        }

        // R2-B-H1: mixed type+value `use m.{ Tag, get-in as gi }` unwraps `[TypeUse, Assign]`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag, get-in }\n\
                     type Tag = | Tag Int\n\
                     use std.map.{ get-in }\n\
                 end\n\
                 use m.{ Tag, get-in as gi }",
            )
            .expect("mixed type and value use import must succeed on Prompt 1");

            assert_eq!(
                sess.eval_str("gi [:a] { :a 1 } |> map-option inc")
                    .expect("valid gi call must succeed on Prompt 2")
                    .to_string(),
                "Some 2"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = gi [] { :a 1 }\nx")
                    .is_err(),
                "gi [] :: Option[Int] must fail statically on Prompt 2"
            );
            assert!(
                sess.eval_str("f = gi\nf").is_err(),
                "bare f = gi must fail statically on Prompt 2"
            );
            assert_eq!(
                sess.eval_str("Tag 42")
                    .expect("imported Tag constructor must still work on Prompt 2")
                    .to_string(),
                "Tag 42"
            );
        }

        // R2-A-M1 (part 1): opaque values `sm = id std.map`, `w = Wrap { m = std.map }`,
        // and `mut ms = id std.map` persist opaque types across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Wrap[a] = { m :: a }\n\
                 record Patch = { get-in :: Int }\n\
                 id = x -> x\n\
                 sm = id std.map\n\
                 w = Wrap { m = std.map }\n\
                 t = (std.map, 41)\n\
                 mut ms = id std.map",
            )
            .expect("binding opaque std.map values must succeed on Prompt 1");

            assert_eq!(
                sess.eval_str("t.1 + 1")
                    .expect("non-opaque tuple sibling must still work on Prompt 2"),
                Data::Integer(42)
            );
            assert!(
                sess.eval_str("x :: Option[Int] = t.0.get-in [] { :a 1 }\nx")
                    .is_err(),
                "t.0.get-in [] must be rejected statically on Prompt 2"
            );

            assert!(
                sess.eval_str("x :: Option[Int] = sm.get-in [] { :a 1 }\nx")
                    .is_err(),
                "sm.get-in [] must be rejected statically on Prompt 2"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = w.m.get-in [] { :a 1 }\nx")
                    .is_err(),
                "w.m.get-in [] must be rejected statically on Prompt 2"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = ms.get-in [] { :a 1 }\nx")
                    .is_err(),
                "mut ms.get-in [] must be rejected statically on Prompt 2"
            );
            assert!(
                sess.eval_str("record-merge sm (Patch { get-in = 42 })")
                    .is_err(),
                "record-merge sm must be rejected statically on Prompt 2"
            );
            assert!(
                sess.eval_str("record-merge w.m (Patch { get-in = 42 })")
                    .is_err(),
                "record-merge w.m must be rejected statically on Prompt 2"
            );
        }

        // R2-A-M1 (part 2): bare `Session::new()` lazy-loading `std.map` typechecks
        // and persists module and path-fn schemes across prompts.
        {
            let mut sess = Session::new();
            sess.eval_str("use std.map as sm")
                .expect("Session::new() use std.map as sm must succeed on Prompt 1");
            sess.eval_str("use std.map.{ assoc-in as ai }")
                .expect("Session::new() use std.map.{ assoc-in as ai } must succeed on Prompt 2");

            assert_eq!(
                sess.eval_str("sm.get-in [:a] { :a 1 }")
                    .expect("sm.get-in [:a] must succeed on Prompt 3")
                    .to_string(),
                "Some 1"
            );
            assert_eq!(
                sess.eval_str("ai [:a, :b] 7 { :a { :b 1 } } |> sm.get-in [:a, :b]")
                    .expect("ai and sm.get-in must succeed on Prompt 3")
                    .to_string(),
                "Some 7"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = sm.get-in [] { :a 1 }\nx")
                    .is_err(),
                "Session::new() sm.get-in [] :: Option[Int] must fail statically on Prompt 3"
            );
            assert!(
                sess.eval_str(
                    "match (sm.get-in [] { :a 1 }) do\n\
                         | Some n -> n + 1\n\
                         | None -> 0\n\
                     end",
                )
                .is_err(),
                "Session::new() unsound match on sm.get-in [] must fail statically on Prompt 3"
            );
            assert!(
                sess.eval_str("f = ai\nf").is_err(),
                "Session::new() bare ai must fail statically on Prompt 3"
            );
        }

        // R2-A-M1 (part 3): deeply nested module (> 32 levels wrapping `@pub use std.map.{ get-in }`)
        // fails closed across Prompt 1 -> Prompt 2 instead of falling back to `infer_data_template_ty`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let mut src = String::from("m0 = module do\n    @pub use std.map.{ get-in }\nend\n");
            for i in 0..34 {
                src.push_str(&format!(
                    "m{} = module do\n    @pub {{ sub }}\n    sub = m{}\nend\n",
                    i + 1,
                    i
                ));
            }
            sess.eval_str(&src)
                .expect("35-level nested module wrapping std.map.get-in must evaluate on Prompt 1");

            let mut access = String::from("m34");
            for _ in 0..34 {
                access.push_str(".sub");
            }
            let unsound = format!("x :: Option[Int] = {}.get-in [] {{ :a 1 }}\nx", access);
            assert!(
                sess.eval_str(&unsound).is_err(),
                "deeply nested >32-level module must fail closed on Prompt 2"
            );
            let merge_deep = format!(
                "record Patch = {{ get-in :: Int }}\nrecord-merge {} (Patch {{ get-in = 42 }})",
                access
            );
            let merge_err = sess
                .eval_str(&merge_deep)
                .expect_err("record-merge on >32-level nested module leaf must fail closed on Prompt 2");
            assert!(
                !merge_err.to_string().contains("Anonymous record literals"),
                "unexpected anonymous record syntax error: {}",
                merge_err
            );
        }
    }

    #[test]
    fn w12a_r3_panel_a_and_panel_b_regressions() {
        // R3-A-H1 Trigger A: REPL cannot alias any user record as `__StdMapPathModule`,
        // and `(id std.map).get-in` stays statically rejected on subsequent prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "m = module do\n\
                         @pub { Fake }\n\
                         record Fake = { get-in :: Int }\n\
                     end\n\
                     use m.{ Fake as __StdMapPathModule }",
                )
                .expect_err("aliasing user record as __StdMapPathModule must fail");
            assert!(
                !err.to_string().is_empty(),
                "expected non-empty error when forging __StdMapPathModule"
            );
            assert!(
                sess.eval_str("id = x -> x\n(id std.map).get-in").is_err(),
                "(id std.map).get-in must remain statically rejected on Prompt 2"
            );
        }

        // R3-A-H1 Trigger B: macro synthesizing `Label "__StdMapPathModule"` fails cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "macro forge = _ -> Form [\n\
                         Iden \"record\",\n\
                         Label \"__StdMapPathModule\",\n\
                         Op \"=\",\n\
                         Brace [[Iden \"get-in\", Op \"::\", Label \"Int\"]]\n\
                     ]\n\
                     forge ()",
                )
                .expect_err("macro forging __StdMapPathModule record must fail cleanly");
            assert!(
                err.to_string().contains("uppercase alphabetic"),
                "unexpected macro forge error: {}",
                err
            );
            assert!(
                sess.eval_str("id = x -> x\n(id std.map).get-in").is_err(),
                "(id std.map).get-in must remain statically rejected after failed macro forge"
            );
        }

        // R3-B-H1 Trigger A: `mut gi = 1` shadowed by `use m.{ Foo as gi }` where `m`
        // exports both `type Foo` and runtime `use std.map.{ get-in as Foo }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut gi = 1")
                .expect("Prompt 1 mut gi = 1 must succeed");
            sess.eval_str(
                "m = module do\n\
                     @pub { Foo }\n\
                     type Foo = | Foo Int\n\
                     use std.map.{ get-in as Foo }\n\
                 end\n\
                 use m.{ Foo as gi }",
            )
            .expect("Prompt 2 mixed type+runtime Foo imported as gi must succeed");
            assert!(
                !sess.is_mutable("gi"),
                "gi must be reconciled as immutable after use m.{{ Foo as gi }}"
            );
            assert_eq!(
                sess.eval_str("gi [:a] { :a 1 } |> map-option inc")
                    .expect("valid gi call must succeed on Prompt 3")
                    .to_string(),
                "Some 2"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = gi [] { :a 1 }\nx")
                    .is_err(),
                "R3-B-H1 Trigger A: gi [] :: Option[Int] must fail statically"
            );
            assert!(
                sess.eval_str("f = gi\nf").is_err(),
                "R3-B-H1 Trigger A: bare f = gi must fail statically"
            );
        }

        // R3-B-H1 Trigger B: `@pub { f as Foo }` colliding with private `type Foo` +
        // `use m.{ Foo as gi }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { f as Foo }\n\
                     type Foo = | Foo Int\n\
                     use std.map.{ get-in as f }\n\
                 end\n\
                 use m.{ Foo as gi }",
            )
            .expect("Prompt 1 renamed runtime export colliding with private type must succeed");
            assert_eq!(
                sess.eval_str("gi [:a] { :a 1 } |> map-option inc")
                    .expect("valid gi call must succeed on Prompt 2")
                    .to_string(),
                "Some 2"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = gi [] { :a 1 }\nx")
                    .is_err(),
                "R3-B-H1 Trigger B: gi [] :: Option[Int] must fail statically"
            );
            assert!(
                sess.eval_str("f = gi\nf").is_err(),
                "R3-B-H1 Trigger B: bare f = gi must fail statically"
            );
        }

        // R3-B-H1 Valid renamed type export alongside std.map path function.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag as PublicTag, get-in }\n\
                     type Tag = | Tag Int\n\
                     use std.map.{ get-in }\n\
                 end\n\
                 use m.{ PublicTag, get-in as gi }",
            )
            .expect("Prompt 1 renamed type + value use must succeed");
            assert_eq!(
                sess.eval_str("t :: PublicTag = Tag 41\nmatch t do | Tag n -> n + 1 end")
                    .expect("Prompt 2 renamed PublicTag type and constructor must work"),
                Data::Integer(42)
            );
            assert_eq!(
                sess.eval_str("gi [:a] { :a 5 } |> map-option inc")
                    .expect("Prompt 2 valid gi call must succeed")
                    .to_string(),
                "Some 6"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = gi [] { :a 1 }\nx")
                    .is_err(),
                "Prompt 2 gi [] :: Option[Int] must fail statically"
            );
        }

        // R3-A-H2 Trigger A: outer `type T = String` vs module `type T = Int` + `type Wrap = | W T`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type T = String\n\
                 m = module do\n\
                     @pub { Wrap, make }\n\
                     type T = Int\n\
                     type Wrap = | W T\n\
                     make = () -> W 42\n\
                 end\n\
                 use m.{ Wrap, make }\n\
                 w = make ()",
            )
            .expect("R3-A-H2 Trigger A Prompt 1 must succeed");
            assert!(
                sess.eval_str("match w do | W s -> str-len s end").is_err(),
                "R3-A-H2 Trigger A: W payload must stay Int rather than outer String"
            );
            assert_eq!(
                sess.eval_str("match w do | W n -> n + 1 end")
                    .expect("R3-A-H2 Trigger A: matching W as Int must succeed"),
                Data::Integer(43)
            );
        }

        // R3-A-H2 Trigger B: shadowed `type Val = | Mk String` followed by `type Val = | Mk Int`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Val, make }\n\
                     type Val = | Mk String\n\
                     type Val = | Mk Int\n\
                     make = () -> Mk 42\n\
                 end\n\
                 use m.{ Val, make }\n\
                 v = make ()",
            )
            .expect("R3-A-H2 Trigger B Prompt 1 must succeed");
            assert!(
                sess.eval_str("match v do | Mk s -> str-len s end").is_err(),
                "R3-A-H2 Trigger B: Mk payload must stay Int rather than shadowed String"
            );
            assert_eq!(
                sess.eval_str("match v do | Mk n -> n + 1 end")
                    .expect("R3-A-H2 Trigger B: matching Mk as Int must succeed"),
                Data::Integer(43)
            );
        }

        // R3-A-H2 Trigger C: outer `type Pos = Int` vs module `type Pos = Int where (x -> x > 0)`
        // + `record Box = { n :: Pos }`: Prompt 2 `Box { n = -5 }` must not bypass the contract,
        // while module-mediated `m.make ()` / `m.read b` preserves nominal identity.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Pos = Int\n\
                 m = module do\n\
                     @pub { Box, make, read }\n\
                     type Pos = Int where (x -> x > 0)\n\
                     record Box = { n :: Pos }\n\
                     make = () -> Box { n = 5 }\n\
                     read :: Box -> Int = b -> b.n\n\
                 end\n\
                 use m.{ Box }",
            )
            .expect("R3-A-H2 Trigger C Prompt 1 must succeed");
            assert!(
                sess.eval_str("Box { n = -5 }").is_err(),
                "R3-A-H2 Trigger C: Box {{ n = -5 }} must not silently bypass module contract"
            );
            assert_eq!(
                sess.eval_str("b = m.make ()\nm.read b")
                    .expect("R3-A-H2 Trigger C: module-mediated Box usage must still work"),
                Data::Integer(5)
            );
        }

        // R3-A-H2 cross-prompt shadowing cycle: outer `type Val = | Mk String`, then
        // `use m.{ Val, make }` (`Mk Int`), then top-level `type Val = | Mk Bool`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Val = | Mk String")
                .expect("Prompt 1 top-level Val must succeed");
            sess.eval_str(
                "m = module do\n\
                     @pub { Val, make }\n\
                     type Val = | Mk Int\n\
                     make = () -> Mk 42\n\
                 end\n\
                 use m.{ Val, make }\n\
                 v = make ()",
            )
            .expect("Prompt 2 imported Val shadowing outer Val must succeed");
            assert!(
                sess.eval_str("match v do | Mk s -> str-len s end").is_err(),
                "Prompt 3 imported Val must shadow earlier top-level Val"
            );
            assert_eq!(
                sess.eval_str("match v do | Mk n -> n + 1 end")
                    .expect("Prompt 3 matching imported Val as Int must succeed"),
                Data::Integer(43)
            );
            sess.eval_str("type Val = | Mk Bool")
                .expect("Prompt 4 new top-level Val must succeed");
            assert_eq!(
                sess.eval_str("match (Mk true) do | Mk b -> if b do 1 else 0 end end")
                    .expect("Prompt 5 new top-level Val must shadow earlier imported Val"),
                Data::Integer(1)
            );
        }

        // R3-A-H2 Session non-poisoning: `use m.{ Fake as Int }` fails cleanly without
        // poisoning subsequent prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            assert!(
                sess.eval_str(
                    "m = module do\n\
                         @pub { Fake }\n\
                         record Fake = { x :: Int }\n\
                     end\n\
                     use m.{ Fake as Int }",
                )
                .is_err(),
                "importing a type as reserved built-in Int must fail cleanly"
            );
            assert_eq!(
                sess.eval_str("1 + 2")
                    .expect("subsequent prompt after failed reserved type import must succeed"),
                Data::Integer(3)
            );
        }

        // R3-A-H3 & R3-B-H2: semantic supertype persistence across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            // Direct `not Int` subsumption of opaque `__StdMapPathModule` is already rejected on Prompt 1
            // for both `std.map` and `std` (R10-H2 closes structural `std` leakage in Session).
            assert!(
                sess.eval_str("sm :: (not Int) = std.map").is_err(),
                "direct sm :: (not Int) = std.map must fail statically"
            );
            assert!(
                sess.eval_str("s :: (not Int) = std").is_err(),
                "direct s :: (not Int) = std must fail statically"
            );

            sess.eval_str(
                "record Patch = { get-in :: Int }\n\
                 record Box = { v :: (Int | not Int) }\n\
                 id = x -> x\n\
                 s_neg :: (Int | not Int) = std\n\
                 t_neg :: (not Int) = (std.map, 1)\n\
                 sm_top :: (Int | not Int) = std.map\n\
                 mut msm_top :: (Int | not Int) = 1\n\
                 msm_top := std.map\n\
                 mut msm_neg :: (Int | not Int) = \"init\"\n\
                 msm_neg := std\n\
                 b = Box { v = std.map }\n\
                 m = module do\n\
                     @pub { x, y }\n\
                     x :: (Int | not Int) = std.map\n\
                     y :: (Int | not Int) = std\n\
                 end",
            )
            .expect("Prompt 1 supertype bindings of std.map and std must succeed");

            let bad_cases = [
                ("s_neg.map.get-in", "x :: Option[Int] = s_neg.map.get-in [] { :a 1 }\nx"),
                ("record-merge s_neg", "record-merge s_neg (Patch { get-in = 42 })"),
                ("t_neg.0.get-in", "x :: Option[Int] = t_neg.0.get-in [] { :a 1 }\nx"),
                ("sm_top.get-in", "x :: Option[Int] = sm_top.get-in [] { :a 1 }\nx"),
                ("record-merge sm_top", "record-merge sm_top (Patch { get-in = 42 })"),
                ("mut msm_top.get-in", "x :: Option[Int] = msm_top.get-in [] { :a 1 }\nx"),
                ("record-merge msm_top", "record-merge msm_top (Patch { get-in = 42 })"),
                ("mut msm_neg.map.get-in", "x :: Option[Int] = msm_neg.map.get-in [] { :a 1 }\nx"),
                ("Box b.v.get-in", "x :: Option[Int] = b.v.get-in [] { :a 1 }\nx"),
                ("m.x.get-in", "x :: Option[Int] = m.x.get-in [] { :a 1 }\nx"),
                ("m.y.map.get-in", "x :: Option[Int] = m.y.map.get-in [] { :a 1 }\nx"),
                ("(id m).x.get-in", "x :: Option[Int] = (id m).x.get-in [] { :a 1 }\nx"),
                ("(id m).y.map.get-in", "x :: Option[Int] = (id m).y.map.get-in [] { :a 1 }\nx"),
            ];
            for (label, code) in bad_cases {
                let err = sess
                    .eval_str(code)
                    .expect_err(&format!("R3-A-H3/R3-B-H2 case `{}` must fail statically", label));
                assert!(
                    !err.to_string().contains("Anonymous record literals"),
                    "case `{}` failed for unexpected syntax reason: {}",
                    label,
                    err
                );
            }
        }

        // R3-A-H3 / R3-B-H2: bare `Session::new()` with `Int | not Int` and `not Int`
        // followed by shadowing `std = 42` still rejects `get-in [] :: Option[Int]`.
        {
            let mut sess = Session::new();
            sess.eval_str(
                "sm :: (Int | not Int) = std.map\n\
                 s :: (Int | not Int) = std\n\
                 record Box = { v :: (Int | not Int) }\n\
                 b = Box { v = std.map }",
            )
            .expect("Session::new() Prompt 1 supertype bindings must succeed");
            sess.eval_str("std = 42")
                .expect("Session::new() Prompt 2 shadowing std = 42 must succeed");
            assert!(
                sess.eval_str("x :: Option[Int] = sm.get-in [] { :a 1 }\nx")
                    .is_err(),
                "Session::new() Prompt 3 sm.get-in [] must still fail statically after shadowing std"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = s.map.get-in [] { :a 1 }\nx")
                    .is_err(),
                "Session::new() Prompt 3 s.map.get-in [] must still fail statically after shadowing std"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = b.v.get-in [] { :a 1 }\nx")
                    .is_err(),
                "Session::new() Prompt 3 b.v.get-in [] must still fail statically after shadowing std"
            );
        }

        // Defense-in-depth: `infer_data_template_ty` never synthesizes `Ty::Var(0)` for
        // closures, builtins, or unknown tags nested inside a `Data::Record`.
        {
            let mut rec = BTreeMap::new();
            rec.insert(
                "get-in".to_string(),
                Data::Builtin(crate::common::Builtin::MapGetIn),
            );
            rec.insert("unknown".to_string(), Data::label("UnknownTag", Data::Unit));
            let rec_data = Data::record(rec);
            let ty = infer_data_template_ty(&rec_data, &HashMap::new(), false, false);
            match ty {
                Ty::Record(row) => {
                    let (fields, tail) = row.flatten();
                    assert!(tail.is_none());
                    assert_eq!(fields.get("get-in"), Some(&opaque_session_value_ty()));
                    assert_eq!(fields.get("unknown"), Some(&opaque_session_value_ty()));
                }
                other => panic!("expected Ty::Record, got {:?}", other),
            }
            assert_eq!(
                infer_data_template_ty(
                    &Data::Builtin(crate::common::Builtin::MapGetIn),
                    &HashMap::new(),
                    false,
                    true,
                ),
                opaque_session_value_ty()
            );
            assert_eq!(
                infer_data_template_ty(
                    &Data::label("UnknownTag", Data::Unit),
                    &HashMap::new(),
                    false,
                    true,
                ),
                opaque_session_value_ty()
            );
            assert_eq!(
                infer_data_template_ty(
                    &Data::effect(crate::common::effect::EffectId::fresh(), "E"),
                    &HashMap::new(),
                    false,
                    true,
                ),
                opaque_session_value_ty()
            );
        }
    }

    #[test]
    fn w12a_r4_provenance_monotonicity_and_canonical_closure_regressions() {
        // R4-A-H1 / R4-B-H1 Trigger A: `opaque type Vault` across prompts cannot collide.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { make, open }\n\
                     opaque type Vault = | Secret Int\n\
                     make = () -> Secret 42\n\
                     open :: Vault -> Int = v -> match v do | Secret n -> n end\n\
                 end\n\
                 v1 = m1.make ()",
            )
            .expect("Trigger A Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("m1.open v1")
                    .expect("Trigger A m1.open v1 must succeed across prompts"),
                Data::Integer(42)
            );
            assert!(
                sess.eval_str("match v1 do | Secret n -> n end").is_err(),
                "Trigger A direct match on sealed opaque Vault must fail"
            );
            assert!(
                sess.eval_str(
                    "m2 = module do\n\
                         @pub { open }\n\
                         opaque type Vault = | Secret String\n\
                         open :: Vault -> Int = v -> match v do | Secret s -> str-len s end\n\
                     end\n\
                     m2.open v1",
                )
                .is_err(),
                "Trigger A Prompt 2 opaque type Vault must not collide with Prompt 1 Vault"
            );
        }

        // R4-A-H1 / R4-B-H1 Trigger B: `opaque record Token` across prompts cannot collide.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { make, read }\n\
                     opaque record Token = { n :: Int }\n\
                     make = () -> Token { n = 42 }\n\
                     read :: Token -> Int = t -> t.n\n\
                 end\n\
                 t1 = m1.make ()",
            )
            .expect("Trigger B Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("m1.read t1")
                    .expect("Trigger B m1.read t1 must succeed across prompts"),
                Data::Integer(42)
            );
            assert!(
                sess.eval_str("t1.n").is_err(),
                "Trigger B direct field access on sealed opaque Token must fail"
            );
            assert!(
                sess.eval_str(
                    "m2 = module do\n\
                         @pub { read }\n\
                         opaque record Token = { n :: String }\n\
                         read :: Token -> Int = t -> str-len t.n\n\
                     end\n\
                     m2.read t1",
                )
                .is_err(),
                "Trigger B Prompt 2 opaque record Token must not collide with Prompt 1 Token"
            );
        }

        // R4-B-H1 Trigger C: contracted `Pos` / `Alias` and contracted `record Box`
        // stay disjoint across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { make, read }\n\
                     type Pos = Int where (x -> x > 0)\n\
                     record Box = { n :: Pos }\n\
                     make = () -> Box { n = 5 }\n\
                     read :: Box -> Int = b -> b.n\n\
                 end\n\
                 b1 = m1.make ()",
            )
            .expect("Trigger C1 Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("m1.read b1")
                    .expect("Trigger C1 m1.read b1 must succeed across prompts"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("b1.n").is_err(),
                "Trigger C1 contracted Box canonical stub must stay sealed across prompts"
            );
            assert!(
                sess.eval_str(
                    "m2 = module do\n\
                         @pub { mk }\n\
                         record Box = { n :: Int }\n\
                         mk = () -> Box { n = -5 }\n\
                     end\n\
                     m1.read (m2.mk ())",
                )
                .is_err(),
                "Trigger C1 Prompt 2 uncontracted Box must not collide with Prompt 1 contracted Box"
            );

            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "m1 = module do\n\
                         @pub { make, take }\n\
                         type Pos = Int where (x -> x > 0)\n\
                         type Alias = Pos\n\
                         make = () -> 5 :: Alias\n\
                         take :: Alias -> Int can Condition = p -> p\n\
                     end",
                )
                .expect("Trigger C2 Prompt 1 must succeed");
            assert_eq!(
                sess2
                    .eval_str("m1.take (m1.make ())")
                    .expect("Trigger C2 m1.take (m1.make ()) must succeed"),
                Data::Integer(5)
            );
            assert!(
                sess2
                    .eval_str(
                        "m2 = module do\n\
                             @pub { fake }\n\
                             type Pos = Int\n\
                             type Alias = Pos\n\
                             fake :: Int -> Alias = x -> x\n\
                         end\n\
                         m1.take (m2.fake (-5))",
                    )
                    .is_err(),
                "Trigger C2 Prompt 2 uncontracted Pos/Alias must not satisfy Prompt 1 contracted Alias"
            );
        }

        // R4-B-H1 Trigger D: local `do ... end` block `Box` provenance stays disjoint across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "b1 = do\n\
                     record Box = { x :: Int }\n\
                     Box { x = 42 }\n\
                 end",
            )
            .expect("Trigger D Prompt 1 local block Box must succeed");
            assert!(
                sess.eval_str(
                    "do\n\
                         record Box = { x :: String }\n\
                         f :: Box -> Int = b -> str-len b.x\n\
                         f b1\n\
                     end",
                )
                .is_err(),
                "Trigger D Prompt 2 local block Box must not collide with Prompt 1 local block Box"
            );
        }

        // R4-B-H1 Trigger E: benign cross-prompt field access `b1.x` and `m1.make ().x`
        // without explicit `use m1.{ Box }`, while still rejecting cross-module collisions.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { make }\n\
                     record Box = { x :: Int }\n\
                     make = () -> Box { x = 42 }\n\
                 end\n\
                 b1 = m1.make ()",
            )
            .expect("Trigger E Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("b1.x")
                    .expect("Trigger E benign cross-prompt b1.x must succeed"),
                Data::Integer(42)
            );
            assert_eq!(
                sess.eval_str("(m1.make ()).x")
                    .expect("Trigger E benign cross-prompt (m1.make ()).x must succeed"),
                Data::Integer(42)
            );
            assert!(
                sess.eval_str(
                    "m2 = module do\n\
                         @pub { read }\n\
                         record Box = { x :: String }\n\
                         read :: Box -> Int = b -> str-len b.x\n\
                     end\n\
                     m2.read b1",
                )
                .is_err(),
                "Trigger E Prompt 2 Box must still stay nominal-disjoint from Prompt 1 Box"
            );

            assert!(sess.next_local_mod_id > 0);
            assert!(sess.next_decl_scope_id > 0);
            sess.clear();
            assert_eq!(sess.next_local_mod_id, 0);
            assert_eq!(sess.next_decl_scope_id, 0);
        }
    }

    #[test]
    fn w12a_r4_generative_effects_pruning_and_prehoist_shadowing_regressions() {
        // R4-A-H2: `effect Leak` + `run` handling `Leak () -> k.resume std.map` must
        // fail closed across prompts (never dropping to `forall a. a`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Leak\n\
                 run = f -> handle f () with k do\n\
                     | Leak () -> k.resume std.map\n\
                 end",
            )
            .expect("R4-A-H2 Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "run (() -> do\n\
                         r :: { get-in :: List[Keyword] -> Map[Keyword, Int] -> Option[Int] } = Leak ()\n\
                         r.get-in [] { :a 1 }\n\
                     end)",
                )
                .is_err(),
                "R4-A-H2 Prompt 2 calling run with Leak returning std.map must fail statically"
            );
            assert!(
                sess.eval_str("Leak ()").is_err(),
                "R4-A-H2 constrained Leak handle must remain opaque on Prompt 2"
            );
        }

        // R4-A-H2 variant: non-std.map generative effect handler (`closed_safe == false`)
        // and module-exported effect handler both fail closed across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Secret\n\
                 run = f -> handle f () with k do\n\
                     | Secret () -> k.resume 42\n\
                 end\n\
                 m = module do\n\
                     @pub { run }\n\
                     run = f -> handle f () with k do\n\
                         | Secret () -> k.resume 42\n\
                     end\n\
                 end",
            )
            .expect("R4-A-H2 Secret Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "run (() -> do\n\
                         s :: String = Secret ()\n\
                         str-len s\n\
                     end)",
                )
                .is_err(),
                "R4-A-H2 non-std.map generative effect handler must fail closed on Prompt 2"
            );
            assert!(
                sess.eval_str(
                    "m.run (() -> do\n\
                         s :: String = Secret ()\n\
                         str-len s\n\
                     end)",
                )
                .is_err(),
                "R4-A-H2 module-exported generative effect handler must fail closed on Prompt 2"
            );
        }

        // R4-A-H2 variant: bare unconstrained `effect Ask` stays monomorphic on Prompt 2,
        // rejecting polymorphic `handle` casts of `std.map` while preserving host-handled calls.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("effect Ask")
                .expect("bare unconstrained effect Ask must succeed");
            assert!(
                sess.eval_str(
                    "r :: { get-in :: List[Keyword] -> Map[Keyword, Int] -> Option[Int] } =\n\
                         handle (Ask ()) with k do\n\
                             | Ask () -> k.resume std.map\n\
                         end\n\
                     r",
                )
                .is_err(),
                "bare persisted effect Ask must be monomorphic on Prompt 2 and reject std.map cast"
            );
        }

        // R4-A-H2: closed monomorphic `mut` persistable shapes persist cleanly across
        // prompts, while open-effect unannotated `mut` closures fail closed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Box = { x :: Int }\n\
                 mut f :: Int -> Int = x -> x + 1\n\
                 mut r = Box { x = 1 }\n\
                 mut open-fn = x -> x + 1",
            )
            .expect("Prompt 1 mut monomorphic bindings must succeed");
            assert_eq!(
                sess.eval_str("f 5")
                    .expect("Prompt 2 calling closed mut monomorphic fn must succeed"),
                Data::Integer(6)
            );
            sess.eval_str("f := x -> x * 2")
                .expect("Prompt 3 reassigning closed mut monomorphic fn must succeed");
            assert_eq!(
                sess.eval_str("f 5")
                    .expect("Prompt 4 calling reassigned closed mut fn must succeed"),
                Data::Integer(10)
            );
            assert!(
                sess.eval_str("effect Leak\nf := x -> do _ = Leak ()\nx end")
                    .is_err(),
                "persisted pure mut fn must reject effectful reassignment across prompts"
            );
            assert_eq!(
                sess.eval_str("r := Box { x = 7 }\nr.x")
                    .expect("Prompt 5 mut nominal record must persist cleanly"),
                Data::Integer(7)
            );
            assert!(
                sess.eval_str("open-fn 5").is_err(),
                "unannotated mut closure with open effect row must fail closed across prompts"
            );
        }

        // R4-A-M1: repeated prompts rebinding `m` and `use m.{ R }` keep
        // `env_canonical_type_defs` pruned to O(live defs).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            for i in 0..25 {
                let code = format!(
                    "m = module do\n\
                         @pub {{ R, make }}\n\
                         record R = {{ x :: Int }}\n\
                         make = () -> R {{ x = {} }}\n\
                     end\n\
                     use m.{{ R }}",
                    i
                );
                sess.eval_str(&code)
                    .expect("repeated module/type rebinding prompt must succeed");
            }
            assert!(
                sess.env_canonical_type_defs.len() <= 2,
                "env_canonical_type_defs must stay bounded O(live defs), found {}",
                sess.env_canonical_type_defs.len()
            );
            assert_eq!(
                sess.eval_str("r :: R = m.make ()\nr.x")
                    .expect("live rebound R must still work after 25 prompts"),
                Data::Integer(24)
            );
        }

        // R4-B-M1 Trigger A: top-level `mut m` shadow and destructuring `Base::Assign` shadow.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("v = 1")
                .expect("R4-B-M1 Trigger A Prompt 1 must succeed");
            sess.eval_str(
                "m = module do\n\
                     @pub { T }\n\
                     type T = | T Int\n\
                 end\n\
                 mut m = module do\n\
                     @pub { x as T }\n\
                     x = 99\n\
                 end\n\
                 use m.{ T as v }",
            )
            .expect("R4-B-M1 Trigger A Prompt 2 must succeed");
            assert_eq!(
                sess.eval_str("v")
                    .expect("R4-B-M1 Trigger A Prompt 3 must observe rebound v == 99"),
                Data::Integer(99)
            );

            sess.eval_str(
                "d = module do\n\
                     @pub { T }\n\
                     type T = | T Int\n\
                 end\n\
                 (d, _) = (module do\n\
                     @pub { x as T }\n\
                     x = 77\n\
                 end, 0)\n\
                 use d.{ T as v }",
            )
            .expect("R4-B-M1 destructuring shadow prompt must succeed");
            assert_eq!(
                sess.eval_str("v")
                    .expect("destructuring shadow must observe rebound v == 77"),
                Data::Integer(77)
            );
        }

        // R4-B-M1 Trigger B: nested `outer_mods` shadow inside `outer`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "inner = module do\n\
                     @pub { T }\n\
                     type T = | T Int\n\
                 end\n\
                 outer = module do\n\
                     inner = module do\n\
                         @pub { x as T }\n\
                         x = 99\n\
                     end\n\
                     @pub use inner.{ T }\n\
                 end\n\
                 use outer.{ T as v }",
            )
            .expect("R4-B-M1 Trigger B Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("v")
                    .expect("R4-B-M1 Trigger B Prompt 2 must observe v == 99"),
                Data::Integer(99)
            );
        }

        // R4-A-L1: module alias type-only import (`m2 = m`, `use m as m3`, `m5 = m4.sub`)
        // succeeds without `Undefined variable 'Foo'` and does not strip `std` from `prelude_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            // Ensure `std` is lazily loaded into `prelude_names` before aliasing a type as `std`.
            sess.eval_str("std.map.get-in [:a] { :a 1 }")
                .expect("loading std.map must succeed");
            assert!(
                sess.prelude_names.contains("std"),
                "std must be present in prelude_names after loading std.map"
            );
            sess.eval_str(
                "m = module do\n\
                     @pub { Foo }\n\
                     type Foo = | Foo Int\n\
                 end\n\
                 m2 = m\n\
                 use m2.{ Foo }\n\
                 use m2.{ Foo as std }\n\
                 use m as m3\n\
                 use m3.{ Foo as Foo3 }\n\
                 m4 = module do\n\
                     @pub { sub }\n\
                     sub = m\n\
                 end\n\
                 m5 = m4.sub\n\
                 use m5.{ Foo as Foo5 }",
            )
            .expect("R4-A-L1 module alias type-only imports must succeed cleanly");
            assert!(
                sess.prelude_names.contains("std"),
                "type-only alias `use m2.{{ Foo as std }}` must not strip std from prelude_names"
            );
            assert_eq!(
                sess.eval_str("x :: Foo = Foo 42\ny :: Foo3 = x\nz :: Foo5 = y\nmatch z do | Foo n -> n end")
                    .expect("R4-A-L1 imported Foo aliases must persist cleanly"),
                Data::Integer(42)
            );
            assert_eq!(
                sess.eval_str("std.map.get-in [:a] { :a 7 } |> map-option inc")
                    .expect("std.map must remain intact after type-only `Foo as std` import")
                    .to_string(),
                "Some 8"
            );
            assert!(
                sess.eval_str("x :: Option[Int] = std.map.get-in [] { :a 1 }\nx")
                    .is_err(),
                "std.map empty-path guard must remain intact after type-only `Foo as std` import"
            );
        }
    }

    #[test]
    fn w12a_r5_generative_effects_monotonic_and_nominal_typedef_regressions() {
        // R5-B-C1 Trigger A: `effect Ask` + `record Runner = { run :: () -> Int can Ask }`
        // + `r1 = m1.make ()` -> Prompt 3 handler trying to steal `std.map` and call
        // `m.get-in [] { :a 1 }` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { Ask, make }\n\
                     effect Ask\n\
                     record Runner = { run :: () -> Int can Ask }\n\
                     make = () -> Runner { run = () -> do _ = Ask std.map\n 1 end }\n\
                 end",
            )
            .expect("R5-B-C1 Trigger A Prompt 1 must succeed");
            assert!(
                sess.eval_str("r1 = m1.make ()").is_err(),
                "R5-B-C1 Trigger A Prompt 2 calling m1.make with generative-effect Runner must fail closed"
            );

            // Also test when `r1` is created on Prompt 1 itself alongside `m1`.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "m1 = module do\n\
                         @pub { Ask, make }\n\
                         effect Ask\n\
                         record Runner = { run :: () -> Int can Ask }\n\
                         make = () -> Runner { run = () -> do _ = Ask std.map\n 1 end }\n\
                     end\n\
                     r1 = m1.make ()",
                )
                .expect("R5-B-C1 Trigger A combined Prompt 1 must succeed");
            assert!(
                sess2
                    .eval_str(
                        "effect Ask\n\
                         handle (r1.run ()) with k do\n\
                             | Ask m -> do\n\
                                 _ :: Option[Int] = m.get-in [] { :a 1 }\n\
                                 k.resume ()\n\
                             end\n\
                         end",
                    )
                    .is_err(),
                "R5-B-C1 Trigger A handler stealing std.map across prompts must fail statically"
            );
        }

        // R5-B-C1 Trigger B: same with `42` -> Prompt 3 `Ask (s :: String) -> str-len s`
        // must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { Ask, make }\n\
                     effect Ask\n\
                     record Runner = { run :: () -> Int can Ask }\n\
                     make = () -> Runner { run = () -> do _ = Ask 42\n 1 end }\n\
                 end\n\
                 r1 = m1.make ()",
            )
            .expect("R5-B-C1 Trigger B Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "effect Ask\n\
                     handle (r1.run ()) with k do\n\
                         | Ask (s :: String) -> do _ = str-len s\n k.resume () end\n\
                     end",
                )
                .is_err(),
                "R5-B-C1 Trigger B handler confusing Int 42 as String must fail statically"
            );
        }

        // R5-B-C1 Trigger C: `effect Ask` handled on Prompt 1 + `r1 = m1.make ()`
        // -> Prompt 2 fresh `effect Ask` + `pure-lie` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { Ask, make, run-ask }\n\
                     effect Ask\n\
                     record Runner = { run :: () -> Int can Ask }\n\
                     make = () -> Runner { run = () -> (Ask ()) + 1 }\n\
                     run-ask = r -> handle (r.run ()) with k do | Ask () -> k.resume 41 end\n\
                 end\n\
                 r1 = m1.make ()\n\
                 _ = m1.run-ask r1",
            )
            .expect("R5-B-C1 Trigger C Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "effect Ask\n\
                     pure-lie = () -> handle (r1.run ()) with k do\n\
                         | Ask () -> k.resume \"oops\"\n\
                     end\n\
                     pure-lie ()",
                )
                .is_err(),
                "R5-B-C1 Trigger C Prompt 2 fresh Ask handler must fail statically"
            );
        }

        // R5-A-C1 Trigger A (record and ADT): top-level `effect E` + `record Cb` / `type Box`
        // carrying `Int -> Int can E` cannot confuse types across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect E\n\
                 record Cb = { f :: Int -> Int can E }",
            )
            .expect("R5-A-C1 Trigger A Prompt 1 must succeed");
            assert!(
                sess.eval_str("cb = Cb { f = x -> (E x) + 1 }").is_err(),
                "R5-A-C1 Trigger A Prompt 2 constructing generative-effect Cb across prompts must fail statically"
            );

            let mut sess_combined = Session::with_prelude().expect("prelude session");
            sess_combined
                .eval_str(
                    "effect E\n\
                     record Cb = { f :: Int -> Int can E }\n\
                     cb = Cb { f = x -> (E x) + 1 }",
                )
                .expect("R5-A-C1 Trigger A combined Prompt 1 must succeed");
            assert!(
                sess_combined
                    .eval_str(
                        "effect E\n\
                         handle (cb.f 42) with k do\n\
                             | E s -> k.resume (str-len s)\n\
                         end",
                    )
                    .is_err(),
                "R5-A-C1 Trigger A Prompt 2 handling cb.f with mismatched E must fail statically"
            );

            let mut sess_adt = Session::with_prelude().expect("prelude session");
            sess_adt
                .eval_str(
                    "effect E\n\
                     type Box = | Wrap (Int -> Int can E)\n\
                     b = Wrap (x -> (E x) + 1)",
                )
                .expect("R5-A-C1 Trigger A ADT Prompt 1 must succeed");
            assert!(
                sess_adt
                    .eval_str("b2 = Wrap (x -> (E x) + 1)")
                    .is_err(),
                "R5-A-C1 Trigger A ADT Wrap carrying generative effect must be sealed across prompts"
            );
            assert!(
                sess_adt
                    .eval_str(
                        "effect E\n\
                         match b do\n\
                             | Wrap f -> handle (f 42) with k do | E s -> k.resume (str-len s) end\n\
                         end",
                    )
                    .is_err(),
                "R5-A-C1 Trigger A ADT match and handle with mismatched E must fail statically"
            );
        }

        // R5-A-C1 Trigger B: `effect E; m = module do @pub { Cb, run }; ... end; use m.{ Cb }`
        // -> Prompt 2 fresh `effect E; m.run (Cb { ... })` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect E\n\
                 m = module do\n\
                     @pub { Cb, run }\n\
                     record Cb = { f :: Int -> Int can E }\n\
                     run :: Cb -> Int = cb -> handle (cb.f 42) with k do\n\
                         | E n -> k.resume (n + 1)\n\
                     end\n\
                 end\n\
                 use m.{ Cb }",
            )
            .expect("R5-A-C1 Trigger B Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "effect E\n\
                     m.run (Cb { f = x -> (E x) + 1 })",
                )
                .is_err(),
                "R5-A-C1 Trigger B Prompt 2 m.run with fresh E must fail statically"
            );

            assert!(sess.next_effect_id > 100);
            sess.clear();
            assert_eq!(sess.next_effect_id, 100);
            assert_eq!(sess.next_top_type_id, 0);
            sess.reset_with_prelude().expect("reset_with_prelude");
            assert!(sess.next_effect_id >= 100);
            assert_eq!(sess.next_top_type_id, 0);
        }
    }

    #[test]
    fn w12a_r5_immutable_top_level_typedefs_and_pinned_contracts_regressions() {
        // R5-A-C2 Trigger A: `use m1.{ T }` -> `record Box = { inner :: T }; b = Box { inner = m1.make () }`
        // -> `use m2.{ T }` -> `b.inner.x + 1` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { T, make }\n\
                     record T = { x :: String }\n\
                     make = () -> T { x = \"hello\" }\n\
                 end\n\
                 use m1.{ T }",
            )
            .expect("R5-A-C2 Trigger A Prompt 1 must succeed");
            sess.eval_str(
                "record Box = { inner :: T }\n\
                 b = Box { inner = m1.make () }",
            )
            .expect("R5-A-C2 Trigger A Prompt 2 must succeed");
            sess.eval_str(
                "m2 = module do\n\
                     @pub { T }\n\
                     record T = { x :: Int }\n\
                 end\n\
                 use m2.{ T }",
            )
            .expect("R5-A-C2 Trigger A Prompt 3 must succeed");
            assert!(
                sess.eval_str("b.inner.x + 1").is_err(),
                "R5-A-C2 Trigger A: b.inner.x must retain String type from m1.T"
            );
            assert_eq!(
                sess.eval_str("str-len b.inner.x")
                    .expect("R5-A-C2 Trigger A: str-len b.inner.x must succeed"),
                Data::Integer(5)
            );
        }

        // R5-A-C2 Trigger B: `use m1.{ Secret }` -> `record Box = { s :: Secret }; b = Box { s = m1.make () }`
        // -> `record Secret = { x :: Int }; b.s.x` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { Secret, make }\n\
                     opaque record Secret = { x :: Int }\n\
                     make = () -> Secret { x = 42 }\n\
                 end\n\
                 use m1.{ Secret }",
            )
            .expect("R5-A-C2 Trigger B Prompt 1 must succeed");
            sess.eval_str(
                "record Box = { s :: Secret }\n\
                 b = Box { s = m1.make () }",
            )
            .expect("R5-A-C2 Trigger B Prompt 2 must succeed");
            assert!(
                sess.eval_str("record Secret = { x :: Int }\nb.s.x")
                    .is_err(),
                "R5-A-C2 Trigger B: shadowing Secret must not unseal b.s in same prompt"
            );
            sess.eval_str("record Secret = { x :: Int }")
                .expect("R5-A-C2 Trigger B Prompt 3 shadowing Secret must succeed");
            assert!(
                sess.eval_str("b.s.x").is_err(),
                "R5-A-C2 Trigger B: shadowing Secret must not unseal b.s on Prompt 4"
            );
        }

        // R5-A-C2 Trigger C (both variants): contracted `Tok` shadowed by uncontracted `Tok`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("record Tok = { x :: Int } where (t -> t.x > 0)")
                .expect("R5-A-C2 Trigger C1 Prompt 1 must succeed");
            sess.eval_str(
                "record Tok = { x :: String }\n\
                 bad = Tok { x = \"pwned\" }",
            )
            .expect("R5-A-C2 Trigger C1 Prompt 2 must succeed");
            assert!(
                sess.eval_str("bad.x + 1").is_err(),
                "R5-A-C2 Trigger C1: bad.x must remain String and reject + 1"
            );

            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "record Tok = { x :: Int } where (t -> t.x > 0)\n\
                     good = Tok { x = 5 }\n\
                     check :: Tok -> Int can Condition = t -> t.x",
                )
                .expect("R5-A-C2 Trigger C2 Prompt 1 must succeed");
            sess2
                .eval_str(
                    "record Tok = { x :: Int }\n\
                     bad = Tok { x = -99 }",
                )
                .expect("R5-A-C2 Trigger C2 Prompt 2 must succeed");
            assert!(
                sess2.eval_str("check bad").is_err(),
                "R5-A-C2 Trigger C2: uncontracted Tok must not satisfy contracted Tok parameter"
            );
            assert_eq!(
                sess2
                    .eval_str("check good")
                    .expect("R5-A-C2 Trigger C2: original contracted good value must still pass check"),
                Data::Integer(5)
            );
        }

        // R5-A-C2 Contracted Trigger A: `use m1.{ T }` -> `record Box = { inner :: T } where (b -> true); b = Box { inner = m1.make () }`
        // -> `use m2.{ T }` (and top-level `record T = { x :: Int }`) -> `b.inner.x + 1` must fail statically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m1 = module do\n\
                     @pub { T, make }\n\
                     record T = { x :: String }\n\
                     make = () -> T { x = \"hello\" }\n\
                 end\n\
                 use m1.{ T }",
            )
            .expect("R5-A-C2 Contracted Trigger A Prompt 1 must succeed");
            sess.eval_str(
                "record Box = { inner :: T } where (b -> true)\n\
                 b = Box { inner = m1.make () }",
            )
            .expect("R5-A-C2 Contracted Trigger A Prompt 2 must succeed");
            assert!(
                sess.eval_str(
                    "m2 = module do\n\
                         @pub { T }\n\
                         record T = { x :: Int }\n\
                     end\n\
                     use m2.{ T }\n\
                     b.inner.x + 1",
                )
                .is_err(),
                "R5-A-C2 Contracted Trigger A same-prompt use m2.T must reject b.inner.x + 1"
            );
            sess.eval_str(
                "m2 = module do\n\
                     @pub { T }\n\
                     record T = { x :: Int }\n\
                 end\n\
                 use m2.{ T }",
            )
            .expect("R5-A-C2 Contracted Trigger A Prompt 3 must succeed");
            assert!(
                sess.eval_str("b.inner.x + 1").is_err(),
                "R5-A-C2 Contracted Trigger A Prompt 4 must reject b.inner.x + 1"
            );

            // Same with top-level `record T = { x :: Int }` shadowing `m1.T`.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "m1 = module do\n\
                         @pub { T, make }\n\
                         record T = { x :: String }\n\
                         make = () -> T { x = \"hello\" }\n\
                     end\n\
                     use m1.{ T }\n\
                     record Box = { inner :: T } where (b -> true)\n\
                     b = Box { inner = m1.make () }",
                )
                .expect("R5-A-C2 Contracted Trigger A top-level shadow Prompt 1 must succeed");
            assert!(
                sess2
                    .eval_str("record T = { x :: Int }\nb.inner.x + 1")
                    .is_err(),
                "R5-A-C2 Contracted Trigger A top-level record T shadow must reject b.inner.x + 1"
            );
            sess2
                .eval_str("record T = { x :: Int }")
                .expect("R5-A-C2 Contracted Trigger A top-level record T Prompt 2 must succeed");
            assert!(
                sess2.eval_str("b.inner.x + 1").is_err(),
                "R5-A-C2 Contracted Trigger A top-level record T Prompt 3 must reject b.inner.x + 1"
            );
        }

        // Positive tests: `record Point` + `impl To-String for Point` across prompts,
        // safe `impl` retirement when `Point` is shadowed, unshadowed contracted `Pos`,
        // top-level non-sealed `opaque record`, and shadowing prelude `Option`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("record Point = { x :: Int }")
                .expect("Prompt 1 record Point must succeed");
            sess.eval_str("impl To-String for Point do to-string = p -> \"pt:\" ~ to-string p.x end")
                .expect("Prompt 2 impl To-String for Point must succeed");
            assert_eq!(
                sess.eval_str("to-string (Point { x = 1 })")
                    .expect("Prompt 3 to-string (Point { x = 1 }) must succeed"),
                Data::string("pt:1")
            );
            sess.eval_str("record Point = { x :: String }")
                .expect("Prompt 4 shadowing Point must succeed cleanly");
            assert!(
                sess.eval_str("to-string (Point { x = \"hi\" })").is_err(),
                "Prompt 5 old Point impl must not attach to newly shadowed Point"
            );
            sess.eval_str("impl To-String for Point do to-string = p -> \"str:\" ~ p.x end")
                .expect("Prompt 6 new impl To-String for shadowed Point must succeed");
            assert_eq!(
                sess.eval_str("to-string (Point { x = \"hi\" })")
                    .expect("Prompt 7 new impl for shadowed Point must succeed"),
                Data::string("str:hi")
            );

            // Unshadowed contracted `Pos` enforces contract across Prompt 1 -> 2 -> 3.
            sess.eval_str("record Pos = { x :: Int } where (p -> p.x > 0)")
                .expect("contracted Pos Prompt 1 must succeed");
            assert!(
                sess.eval_str("Pos { x = -1 }").is_err(),
                "contracted Pos Prompt 2 must reject x = -1"
            );
            assert_eq!(
                sess.eval_str("p = Pos { x = 5 }\np.x")
                    .expect("contracted Pos Prompt 2 valid x = 5 must succeed"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("Pos { x = -2 }").is_err(),
                "contracted Pos Prompt 3 must still reject x = -2"
            );
            assert_eq!(
                sess.eval_str("p.x + 1")
                    .expect("contracted Pos Prompt 3 field projection on persisted p must succeed"),
                Data::Integer(6)
            );

            // Top-level non-contracted `opaque record` stays unsealed across root prompts.
            sess.eval_str("opaque record Key = { id :: Int }\nk = Key { id = 42 }")
                .expect("top-level opaque record Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("k.id + (Key { id = 8 }).id")
                    .expect("top-level opaque record must remain usable on Prompt 2"),
                Data::Integer(50)
            );

            // Shadowing prelude `Option` cleanly retires prelude's `impl To-String for Option[a]`.
            sess.eval_str("type Option = | MyOpt Int")
                .expect("shadowing prelude Option must succeed");
            assert_eq!(
                sess.eval_str("match (MyOpt 9) do | MyOpt n -> n + 1 end")
                    .expect("user-shadowed Option must work on next prompt"),
                Data::Integer(10)
            );
        }
    }

    #[test]
    fn w12a_r5_bare_session_lexical_frames_and_trait_effect_shadow_regressions() {
        // R5-A-M1: bare `Session::new()` runs static typechecking for nested `TypeDecl` / `mod` / `use`.
        {
            let mut sess = Session::new();
            assert!(
                sess.eval_str(
                    "v = do\n\
                         record Token = { x :: Int }\n\
                         Token { x = \"wrong\" }\n\
                     end",
                )
                .is_err(),
                "R5-A-M1 bare Session::new() must reject invalid nested Token field type on Prompt 1"
            );

            sess.eval_str(
                "v = do\n\
                     record Token = { x :: Int }\n\
                     Token { x = 1 }\n\
                 end",
            )
            .expect("R5-A-M1 valid nested Token on Prompt 1 must succeed");

            assert!(
                sess.eval_str(
                    "do\n\
                         record Token = { x :: String }\n\
                         f :: Token -> String = t -> t.x\n\
                         f v\n\
                     end",
                )
                .is_err(),
                "R5-A-M1 Prompt 2 fresh nested Token must stay disjoint from Prompt 1 Token"
            );

            // Scope-closing lambda `Token` and sealed module `opaque record` in bare
            // `Session::new()` must reject `record-merge` on Prompt 2 statically.
            let mut sess_scoped = Session::new();
            sess_scoped
                .eval_str(
                    "v = (() -> do\n\
                         record Token = { x :: Int }\n\
                         Token { x = 1 }\n\
                     end) ()",
                )
                .expect("R5-A-M1 lambda-scoped Token on Prompt 1 must succeed");
            let scoped_merge_err = sess_scoped
                .eval_str(
                    "type Dummy = Int\n\
                     record Patch = { y :: Int }\n\
                     record-merge (Patch { y = 1 }) v",
                )
                .expect_err("R5-A-M1 Prompt 2 record-merge on lambda-scoped Token must fail statically");
            assert!(
                !scoped_merge_err.to_string().contains("Anonymous record literals"),
                "R5-A-M1 lambda-scoped merge must fail with a static type error, got: {}",
                scoped_merge_err
            );

            let mut sess_mod = Session::new();
            sess_mod
                .eval_str(
                    "v = do\n\
                         m = module do\n\
                             @pub { make }\n\
                             opaque record Secret = { x :: Int }\n\
                             make = () -> Secret { x = 1 }\n\
                         end\n\
                         m.make ()\n\
                     end",
                )
                .expect("R5-A-M1 nested opaque module value on Prompt 1 must succeed");
            let mod_merge_err = sess_mod
                .eval_str(
                    "type Dummy = Int\n\
                     record Patch = { y :: Int }\n\
                     record-merge (Patch { y = 1 }) v",
                )
                .expect_err("R5-A-M1 Prompt 2 record-merge on nested opaque Secret must fail statically");
            assert!(
                !mod_merge_err.to_string().contains("Anonymous record literals"),
                "R5-A-M1 nested opaque merge must fail with a static type error, got: {}",
                mod_merge_err
            );
        }

        // R5-B-M1: lexical parent frame layering in `analyze_inline_module_exports_inner`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("v = 1")
                .expect("R5-B-M1 Prompt 1 must succeed");
            sess.eval_str(
                "inner = module do\n\
                     @pub { T }\n\
                     type T = | T Int\n\
                 end\n\
                 outer = module do\n\
                     inner = module do\n\
                         @pub { x as T }\n\
                         x = 99\n\
                     end\n\
                     sub = module do\n\
                         @pub use inner.{ T }\n\
                     end\n\
                     @pub { sub }\n\
                 end\n\
                 use outer.sub.{ T as v }",
            )
            .expect("R5-B-M1 Prompt 2 must succeed");
            assert_eq!(
                sess.eval_str("v")
                    .expect("R5-B-M1 Prompt 3 must observe v == 99"),
                Data::Integer(99)
            );

            // 3-level nesting (`outer` -> `mid` -> `sub`) also respects lexical parent frames.
            sess.eval_str(
                "outer3 = module do\n\
                     inner = module do\n\
                         @pub { x as T }\n\
                         x = 123\n\
                     end\n\
                     mid = module do\n\
                         sub = module do\n\
                             @pub use inner.{ T }\n\
                         end\n\
                         @pub { sub }\n\
                     end\n\
                     @pub { mid }\n\
                 end\n\
                 use outer3.mid.sub.{ T as v3 }",
            )
            .expect("R5-B-M1 3-level nested prompt must succeed");
            assert_eq!(
                sess.eval_str("v3")
                    .expect("R5-B-M1 3-level nested Prompt 3 must observe v3 == 123"),
                Data::Integer(123)
            );
        }

        // R5-A-L1: clear `env_unconstrained_effects` when shadowed by `trait` or trait method.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("effect E")
                .expect("R5-A-L1 Prompt 1 effect E must succeed");
            sess.eval_str("trait E[a] do m :: a -> Int end")
                .expect("R5-A-L1 Prompt 2 trait E shadowing effect E must succeed");
            assert!(
                !sess.env_unconstrained_effects.contains("E"),
                "R5-A-L1 trait E must clear E from env_unconstrained_effects"
            );
            assert!(
                sess.eval_str("f :: Int -> Int can E = x -> x").is_err(),
                "R5-A-L1 Prompt 3 effect annotation `can E` after shadowing by trait E must fail statically"
            );
            assert!(
                sess.eval_str("E ()").is_err(),
                "R5-A-L1 Prompt 3 calling shadowed E as effect must fail statically"
            );
        }
    }

    #[test]
    fn w12a_r6_frozen_macro_replay_and_pinned_qname_gating_regressions() {
        // R6-A-C1 / R6-B-C1 Trigger A: macro redefined to `Lit ()` followed by user
        // `record P = { x :: String }; str-len p1.x` must fail static typechecking.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "macro def-p = [kw] -> Form [\n\
                     kw, Label \"P\", Op \"=\",\n\
                     Brace [[Iden \"x\", Op \"::\", Label \"Int\"]],\n\
                     Iden \"where\",\n\
                     Form [Iden \"p\", Op \"->\", Iden \"p\", Op \".\", Iden \"x\", Op \">\", Lit 0]\n\
                 ]\n\
                 def-p record\n\
                 p1 = P { x = 5 }",
            )
            .expect("R6-A-C1 Trigger A Prompt 1 must succeed");
            sess.eval_str("macro def-p = [_] -> Lit ()")
                .expect("R6-A-C1 Trigger A Prompt 2 macro redefinition must succeed");
            assert!(
                sess.eval_str(
                    "record P = { x :: String }\n\
                     str-len p1.x",
                )
                .is_err(),
                "R6-A-C1 Trigger A: user record P must never steal pinned qname of p1"
            );
            assert_eq!(
                sess.eval_str("p1.x + 1")
                    .expect("R6-A-C1 Trigger A: p1.x must remain Int"),
                Data::Integer(6)
            );
        }

        // R6-A-C1 / R6-B-C1 Trigger B: macro redefined to `record P = { x :: String } where (_ -> true)`
        // must never alter frozen replay of original `P = { x :: Int } where (p -> p.x > 0)`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "macro def-p = [kw] -> Form [\n\
                     kw, Label \"P\", Op \"=\",\n\
                     Brace [[Iden \"x\", Op \"::\", Label \"Int\"]],\n\
                     Iden \"where\",\n\
                     Form [Iden \"p\", Op \"->\", Iden \"p\", Op \".\", Iden \"x\", Op \">\", Lit 0]\n\
                 ]\n\
                 def-p record\n\
                 p1 = P { x = 5 }",
            )
            .expect("R6-A-C1 Trigger B Prompt 1 must succeed");
            sess.eval_str(
                "macro def-p = [kw] -> Form [\n\
                     kw, Label \"P\", Op \"=\",\n\
                     Brace [[Iden \"x\", Op \"::\", Label \"String\"]],\n\
                     Iden \"where\",\n\
                     Form [Iden \"_\", Op \"->\", Lit true]\n\
                 ]",
            )
            .expect("R6-A-C1 Trigger B Prompt 2 macro redefinition must succeed");
            assert!(
                sess.eval_str("str-len p1.x").is_err(),
                "R6-A-C1 Trigger B: redefined macro must not change replayed P field type to String"
            );
            assert!(
                sess.eval_str("P { x = -1 }").is_err(),
                "R6-A-C1 Trigger B: replayed P must retain original contract predicate"
            );
            assert_eq!(
                sess.eval_str("p1.x + 1")
                    .expect("R6-A-C1 Trigger B: p1.x must still project as Int"),
                Data::Integer(6)
            );
        }

        // R6-A-C1 / R6-B-C1 Trigger C: macro redefined to unseal `opaque record Secret`
        // must fail static typechecking.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Secret, make }\n\
                     opaque record Secret = { x :: Int }\n\
                     make = () -> Secret { x = 42 }\n\
                 end\n\
                 use m.{ Secret }\n\
                 macro def-wrap = [kw] -> Form [\n\
                     kw, Label \"Wrap\", Op \"=\",\n\
                     Brace [[Iden \"s\", Op \"::\", Label \"Secret\"]],\n\
                     Iden \"where\",\n\
                     Form [Iden \"_\", Op \"->\", Lit true]\n\
                 ]\n\
                 def-wrap record\n\
                 w = Wrap { s = m.make () }",
            )
            .expect("R6-A-C1 Trigger C Prompt 1 must succeed");
            sess.eval_str(
                "macro def-wrap = [kw] -> Form [\n\
                     kw, Label \"Wrap\", Op \"=\",\n\
                     Brace [[Iden \"s\", Op \"::\", Brace [[Iden \"x\", Op \"::\", Label \"Int\"]]]],\n\
                     Iden \"where\",\n\
                     Form [Iden \"_\", Op \"->\", Lit true]\n\
                 ]",
            )
            .expect("R6-A-C1 Trigger C Prompt 2 macro redefinition must succeed");
            assert!(
                sess.eval_str("w.s.x").is_err(),
                "R6-A-C1 Trigger C: redefined macro must not unseal opaque Secret inside Wrap"
            );
            assert!(
                sess.eval_str(
                    "record Secret = { x :: Int }\n\
                     w.s.x",
                )
                .is_err(),
                "R6-A-C1 Trigger C: shadowing Secret must not unseal w.s"
            );

            // Also verify redefining a macro that originally expanded to an `opaque record`
            // contract to drop `opaque` never unseals or mutates it on replay.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "macro def-sec = [op, kw] -> Form [\n\
                         op, kw, Label \"Secret\", Op \"=\",\n\
                         Brace [[Iden \"x\", Op \"::\", Label \"Int\"]],\n\
                         Iden \"where\",\n\
                         Form [Iden \"s\", Op \"->\", Iden \"s\", Op \".\", Iden \"x\", Op \">\", Lit 0]\n\
                     ]\n\
                     def-sec opaque record\n\
                     s1 = Secret { x = 42 }",
                )
                .expect("R6-A-C1 Trigger C2 Prompt 1 must succeed");
            sess2
                .eval_str(
                    "macro def-sec = [_, kw] -> Form [\n\
                         kw, Label \"Secret\", Op \"=\",\n\
                         Brace [[Iden \"x\", Op \"::\", Label \"String\"]],\n\
                         Iden \"where\",\n\
                         Form [Iden \"_\", Op \"->\", Lit true]\n\
                     ]",
                )
                .expect("R6-A-C1 Trigger C2 Prompt 2 macro redefinition must succeed");
            assert!(
                sess2.eval_str("str-len s1.x").is_err(),
                "R6-A-C1 Trigger C2: redefined macro must not mutate frozen opaque Secret contract"
            );
            assert!(
                sess2.eval_str("Secret { x = -1 }").is_err(),
                "R6-A-C1 Trigger C2: frozen opaque Secret contract must still reject x = -1"
            );
        }
    }

    #[test]
    fn w12a_r6_live_dep_capture_and_same_prompt_shadowing_regressions() {
        // R6-A-C2 / R6-B-M1: same-prompt shadowing after contracted TypeDecl and after impl.
        {
            // Single-prompt variant: `Tag` declared, used in `Checked`, then shadowed in same prompt.
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Checked = Int where (x -> (Tag { k = x }).k > -10)\n\
                 record Tag = { s :: String }",
            )
            .expect("R6-A-C2 single-prompt contract + shadow must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R6-A-C2 single-prompt shadowed contract must be retired on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-C2 Prompt 2 after retired contract must succeed"),
                Data::Integer(2)
            );

            // Two-prompt variant: Prompt 1 defines `Tag`, Prompt 2 defines `Checked` then shadows `Tag`.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str("record Tag = { k :: Int }")
                .expect("R6-A-C2 two-prompt Prompt 1 must succeed");
            sess2
                .eval_str(
                    "type Checked = Int where (x -> (Tag { k = x }).k > -10)\n\
                     record Tag = { k :: Int }",
                )
                .expect("R6-A-C2 two-prompt Prompt 2 must succeed");
            assert!(
                !sess2.active_contracted_decls.contains_key("Checked"),
                "R6-A-C2 two-prompt same-shape shadowed contract must be retired on commit"
            );
            assert_eq!(
                sess2
                    .eval_str("1 + 1")
                    .expect("R6-A-C2 two-prompt Prompt 3 must succeed"),
                Data::Integer(2)
            );

            // Impl variant: `impl Check for Int` uses `Tag`, then `Tag` is shadowed in same prompt.
            let mut sess3 = Session::with_prelude().expect("prelude session");
            sess3
                .eval_str(
                    "trait Check[a] do chk :: a -> Bool end\n\
                     record Tag = { k :: Int }\n\
                     impl Check for Int do chk = x -> (Tag { k = x }).k > 0 end\n\
                     record Tag = { s :: String }",
                )
                .expect("R6-A-C2 impl + same-prompt shadow must succeed");
            assert_eq!(
                sess3
                    .eval_str("1 + 1")
                    .expect("R6-A-C2 Prompt 2 after retired impl must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess3.eval_str("chk 1").is_err(),
                "R6-A-C2 retired impl must no longer be active on Prompt 2"
            );
        }

        // R6-A-C3 Trigger A: 4100-element list inside `where` predicate must still capture `Tag`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let ones = vec!["1"; 4100].join(", ");
            let prompt1 = format!(
                "record Tag = {{ k :: Int }}\n\
                 type Checked = Int where (x -> do\n\
                     _xs = [{}]\n\
                     (Tag {{ k = x }}).k > 0\n\
                 end)",
                ones
            );
            sess.eval_str(&prompt1)
                .expect("R6-A-C3 Trigger A Prompt 1 with 4100-element list must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Tag")),
                "R6-A-C3 Trigger A: Tag must be captured past 4100 list elements"
            );
            sess.eval_str("record Tag = { s :: String }")
                .expect("R6-A-C3 Trigger A Prompt 2 shadowing Tag must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R6-A-C3 Trigger A: Checked must retire when Tag is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-C3 Trigger A Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R6-A-C3 Trigger B & R6-B-M2: local `type Local = Pos` and local `record Local` inside
        // contract predicate / impl body must capture outer `Pos` without spuriously capturing `Local`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Pos = Int where (x -> x > 0)\n\
                 type Checked = Int where (x -> do\n\
                     type Local = Pos\n\
                     record Helper = { v :: Int }\n\
                     y :: Local = x\n\
                     (Helper { v = y }).v > 0\n\
                 end)",
            )
            .expect("R6-A-C3 Trigger B Prompt 1 must succeed");
            let crec = sess
                .active_contracted_decls
                .get("Checked")
                .expect("Checked must remain active when Pos is intact");
            assert!(
                crec.dep_local_qnames.contains_key("Pos"),
                "R6-A-C3 Trigger B: outer Pos referenced by local alias must be captured"
            );
            assert!(
                !crec.dep_local_qnames.contains_key("Local")
                    && !crec.dep_local_qnames.contains_key("Helper"),
                "R6-B-M2: locally declared types must not be recorded as outer deps"
            );
            assert_eq!(
                sess.eval_str("c :: Checked = 5\nc")
                    .expect("R6-B-M2: Checked with local helpers must stay usable on Prompt 2"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("c2 :: Checked = -1\nc2").is_err(),
                "R6-A-C3 Trigger B: Checked must reject negative input on Prompt 2"
            );
            sess.eval_str("type Pos = String")
                .expect("R6-A-C3 Trigger B Prompt 3 shadowing Pos must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R6-A-C3 Trigger B: shadowing Pos must retire Checked"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-C3 Trigger B Prompt 4 must succeed"),
                Data::Integer(2)
            );
        }

        // R6-A-M2 & R6-B-M2: transparent alias `impl To-String for MyAlias` and local helper
        // inside `impl` method body must stay active across prompts and retire only when shadowed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Inner = { x :: Int }\n\
                 type MyAlias = Inner\n\
                 impl To-String for MyAlias do\n\
                     to-string = r -> do\n\
                         record LocalBox = { n :: Int }\n\
                         \"inner:\" ~ to-string (LocalBox { n = r.x }).n\n\
                     end\n\
                 end",
            )
            .expect("R6-A-M2 Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("to-string (Inner { x = 42 })")
                    .expect("R6-A-M2 Prompt 2 must dispatch through transparent alias impl"),
                Data::string("inner:42")
            );
            sess.eval_str("type MyAlias = String")
                .expect("R6-A-M2 Prompt 3 shadowing MyAlias must succeed");
            assert!(
                sess.eval_str("to-string (Inner { x = 42 })").is_err(),
                "R6-A-M2 Prompt 4 shadowing MyAlias must retire impl"
            );
        }

        // Nested scope shadowing + exit inside `where` predicate must still capture outer `Tag`
        // when referenced after the inner scope exits.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Checked = Int where (x -> do\n\
                     _ = (() -> do\n\
                         record Tag = { s :: String }\n\
                         (Tag { s = \"local\" }).s\n\
                     end) ()\n\
                     (Tag { k = x }).k > 0\n\
                 end)",
            )
            .expect("nested shadow + exit Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Tag")),
                "outer Tag used after inner lambda scope exits must still be captured"
            );
            sess.eval_str("record Tag = { z :: String }")
                .expect("nested shadow + exit Prompt 2 shadowing Tag must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "Checked must retire when outer Tag is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("nested shadow + exit Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // ADT constructor in check mode (`check_expr_named_ctor_call`) inside a contract
        // predicate must capture the owning outer ADT and retire when shadowed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Wrap = | Boxed Int\n\
                 type Checked = Int where (x -> do\n\
                     b :: Wrap = Boxed x\n\
                     match b do | Boxed n -> n > 0 end\n\
                 end)",
            )
            .expect("ADT check-mode Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Wrap")),
                "ADT constructor in check mode must capture outer Wrap"
            );
            sess.eval_str("type Wrap = | Boxed String")
                .expect("ADT check-mode Prompt 2 shadowing Wrap must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "Checked must retire when outer ADT Wrap is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("ADT check-mode Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // Dep capture overflow (> 256 distinct outer types) must fail closed for both
        // contracted `TypeDecl`s and `impl`s.
        {
            let mut setup = String::new();
            let mut refs = String::new();
            for i in 0..257 {
                setup.push_str(&format!("record Dep{} = {{ v :: Int }}\n", i));
                refs.push_str(&format!("    _d{} = Dep{} {{ v = x }}\n", i, i));
            }
            let prompt1 = format!(
                "{}\n\
                 trait Many[a] do many :: a -> Bool end\n\
                 type ManyChecked = Int where (x -> do\n\
                 {}\n\
                     x > 0\n\
                 end)\n\
                 impl Many for Int do\n\
                     many = x -> do\n\
                 {}\n\
                         x > 0\n\
                     end\n\
                 end",
                setup, refs, refs
            );
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&prompt1)
                .expect("dep overflow Prompt 1 must evaluate cleanly");
            assert!(
                !sess.active_contracted_decls.contains_key("ManyChecked"),
                "contract referencing > 256 outer types must fail closed and not persist"
            );
            assert!(
                sess.eval_str("many 1").is_err(),
                "impl referencing > 256 outer types must fail closed and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 after overflow fail-closed must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r6_transitive_effects_sealed_retire_and_scoping_regressions() {
        // R6-A-H1 Trigger A: generative effect `record X` inside contracted `Outer` and `impl`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Ask\n\
                 record X = { run :: () -> Int can Ask, n :: Int }\n\
                 record Outer = { x :: X } where (o -> o.x.n > 0)",
            )
            .expect("R6-A-H1 Trigger A contract Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R6-A-H1 Trigger A: Outer referencing generative-effect X must retire on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-H1 Trigger A contract Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess_impl = Session::with_prelude().expect("prelude session");
            sess_impl
                .eval_str(
                    "effect Ask\n\
                     record X = { run :: () -> Int can Ask, n :: Int }\n\
                     impl To-String for X do to-string = x -> to-string x.n end",
                )
                .expect("R6-A-H1 Trigger A impl Prompt 1 must succeed");
            assert_eq!(
                sess_impl
                    .eval_str("1 + 1")
                    .expect("R6-A-H1 Trigger A impl Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R6-A-H1 Trigger B: module-imported contracted `use m.{ X }` inside `Outer` and `impl`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { X, make }\n\
                     record X = { n :: Int } where (x -> x.n > 0)\n\
                     make = n -> X { n = n }\n\
                 end\n\
                 use m.{ X }\n\
                 record Outer = { x :: X } where (o -> o.x.n > 0)",
            )
            .expect("R6-A-H1 Trigger B contract Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R6-A-H1 Trigger B: Outer referencing sealed-on-commit module contract X must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-H1 Trigger B contract Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess_impl = Session::with_prelude().expect("prelude session");
            sess_impl
                .eval_str(
                    "m = module do\n\
                         @pub { X, make }\n\
                         record X = { n :: Int } where (x -> x.n > 0)\n\
                         make = n -> X { n = n }\n\
                     end\n\
                     use m.{ X }\n\
                     impl To-String for X do to-string = x -> to-string x.n end",
                )
                .expect("R6-A-H1 Trigger B impl Prompt 1 must succeed");
            assert_eq!(
                sess_impl
                    .eval_str("1 + 1")
                    .expect("R6-A-H1 Trigger B impl Prompt 2 must succeed"),
                Data::Integer(2)
            );

            // Positive control: already-sealed `opaque record Secret` impl stays active.
            let mut sess_pos = Session::with_prelude().expect("prelude session");
            sess_pos
                .eval_str(
                    "m = module do\n\
                         @pub { Secret, make }\n\
                         opaque record Secret = { n :: Int }\n\
                         make = () -> Secret { n = 7 }\n\
                     end\n\
                     use m.{ Secret }\n\
                     impl To-String for Secret do to-string = _ -> \"secret\" end",
                )
                .expect("R6-A-H1 positive control Prompt 1 must succeed");
            assert_eq!(
                sess_pos
                    .eval_str("to-string (m.make ())")
                    .expect("R6-A-H1 positive control Prompt 2 must still dispatch impl"),
                Data::string("secret")
            );
        }

        // R6-A-M1: non-persisted contract inside top-level `do ... end` must never be treated
        // as an active top-level contract or leave dangling canonical references.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "_ = do\n\
                     type Pos = Int where (x -> x > 0)\n\
                     ()\n\
                 end\n\
                 type AliasPos = Pos\n\
                 record BoxPos = { p :: Pos }",
            )
            .expect("R6-A-M1 Prompt 1 must succeed");
            assert!(
                !sess.env_type_defs.contains_key("AliasPos"),
                "R6-A-M1: AliasPos referencing block-scoped Pos must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R6-A-M1 Prompt 2 must succeed with no dangling Pos"),
                Data::Integer(2)
            );
            assert!(
                sess.eval_str("x :: AliasPos = -5\nx").is_err(),
                "R6-A-M1: AliasPos must not remain usable across prompts"
            );
            assert!(
                sess.eval_str("BoxPos { p = -5 }").is_err(),
                "R6-A-M1: BoxPos referencing block-scoped Pos must be sealed across prompts"
            );
        }

        // R6-B-M4: 256 non-contracted types + shadowing `T` on the 257th statement must
        // still evict stale `env_type_defs["T"]` and retire shadowed `active_contracted_decls["T"]`.
        {
            let mut decls = String::new();
            for i in 0..256 {
                decls.push_str(&format!("record Filler{} = {{ v :: Int }}\n", i));
            }
            decls.push_str("record T = { s :: String }\n");

            // Case 1: old `T` in `env_type_defs`.
            let mut sess1 = Session::with_prelude().expect("prelude session");
            sess1
                .eval_str("record T = { x :: Int }")
                .expect("R6-B-M4 Case 1 Prompt 1 must succeed");
            sess1
                .eval_str(&decls)
                .expect("R6-B-M4 Case 1 Prompt 2 with 257 types must succeed");
            assert!(
                !sess1.env_type_defs.contains_key("T"),
                "R6-B-M4 Case 1: overflowed 257th type T must evict stale env_type_defs[T]"
            );
            assert!(
                sess1.eval_str("T { x = 1 }").is_err(),
                "R6-B-M4 Case 1: stale old T definition must not survive past 256-type cap"
            );

            // Case 2: old contracted `T` in `active_contracted_decls`.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str("record T = { x :: Int } where (t -> t.x > 0)")
                .expect("R6-B-M4 Case 2 Prompt 1 must succeed");
            sess2
                .eval_str(&decls)
                .expect("R6-B-M4 Case 2 Prompt 2 with 257 types must succeed");
            assert!(
                !sess2.active_contracted_decls.contains_key("T"),
                "R6-B-M4 Case 2: overflowed 257th type T must retire shadowed contracted T"
            );
            assert!(
                sess2.eval_str("T { x = 1 }").is_err(),
                "R6-B-M4 Case 2: retired contracted T must not remain active on Prompt 3"
            );
        }
    }

    #[test]
    fn w12a_r7_ctor_ownership_and_ctor_deps_regressions() {
        // R7-A-C1 Trigger A (ADT constructor): shadowing `Wrap` must not hijack `Checked`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type A = | Wrap Int\n\
                 trait Check[a] do check :: a -> Bool end\n\
                 impl Check for A do check = a -> match a do | Wrap n -> n > 0 end end\n\
                 record Checked = { x :: Int } where (c -> check (Wrap c.x))",
            )
            .expect("R7-A-C1 Trigger A Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| rec.ctor_deps.contains_key("Wrap")),
                "R7-A-C1 Trigger A: Checked must capture ctor dependency Wrap"
            );
            assert!(
                sess.eval_str(
                    "type B = | Wrap Int\n\
                     impl Check for B do check = _ -> true end\n\
                     c1 = Checked { x = -1 }",
                )
                .is_err(),
                "R7-A-C1 Trigger A: same-prompt Wrap hijack must fail statically"
            );
            sess.eval_str(
                "type B = | Wrap Int\n\
                 impl Check for B do check = _ -> true end",
            )
            .expect("R7-A-C1 Trigger A Prompt 2 shadowing Wrap must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R7-A-C1 Trigger A: Checked must retire after Wrap is shadowed"
            );
            assert!(
                sess.eval_str("c1 = Checked { x = -1 }").is_err(),
                "R7-A-C1 Trigger A: retired Checked must fail statically on Prompt 3"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger A Prompt 4 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-C1 Trigger A (struct variant shadowed by record): shadowing `Box` with `record Box`
        // must suspend and retire `Checked`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type A = | Box { k :: Int }\n\
                 trait Check[a] do check :: a -> Bool end\n\
                 impl Check for A do check = a -> match a do | Box { k } -> k > 0 end end\n\
                 record Checked = { x :: Int } where (c -> check (Box { k = c.x }))",
            )
            .expect("R7-A-C1 Trigger A struct-variant Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| rec.ctor_deps.contains_key("Box")),
                "R7-A-C1 Trigger A: Checked must capture struct-variant ctor dep Box"
            );
            assert!(
                sess.eval_str(
                    "record Box = { k :: Int }\n\
                     impl Check for Box do check = _ -> true end\n\
                     c1 = Checked { x = -1 }",
                )
                .is_err(),
                "R7-A-C1 Trigger A: same-prompt record Box hijack must fail statically"
            );
            sess.eval_str(
                "record Box = { k :: Int }\n\
                 impl Check for Box do check = _ -> true end",
            )
            .expect("R7-A-C1 Trigger A struct-variant Prompt 2 shadowing Box must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R7-A-C1 Trigger A: Checked must retire when record Box shadows struct variant"
            );
            assert!(
                sess.eval_str("c1 = Checked { x = -1 }").is_err(),
                "R7-A-C1 Trigger A: retired struct-variant Checked must fail statically"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger A struct-variant Prompt 4 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-C1 Trigger B: prelude Option::Some / Result::Ok shadowing and user Wrap shadowing
        // must never brick subsequent prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Z-My = | Some Int")
                .expect("R7-A-C1 Trigger B Prompt 1 declaring Z-My::Some must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger B Prompt 2 must succeed after shadowing Some"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("v :: Z-My = Some 42\nmatch v do | Some n -> n end")
                    .expect("R7-A-C1 Trigger B Prompt 3 Some 42 must construct Z-My"),
                Data::Integer(42)
            );

            // Lexicographically earlier ADT name (`A-My < Option`) shadowing `Some` plus
            // `Z-Res` shadowing `Result::Ok`.
            let mut sess_lex = Session::with_prelude().expect("prelude session");
            sess_lex
                .eval_str("type A-My = | Some Int\ntype Z-Res = | Ok String")
                .expect("R7-A-C1 Trigger B A-My/Z-Res Prompt 1 must succeed");
            assert_eq!(
                sess_lex
                    .eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger B A-My/Z-Res Prompt 2 must succeed"),
                Data::Integer(2)
            );
            assert_eq!(
                sess_lex
                    .eval_str(
                        "a :: A-My = Some 9\n\
                         r :: Z-Res = Ok \"yes\"\n\
                         (match a do | Some n -> n end, match r do | Ok s -> s end)",
                    )
                    .expect("R7-A-C1 Trigger B A-My/Z-Res Prompt 3 must construct user ADTs"),
                Data::tuple(vec![Data::Integer(9), Data::string("yes")])
            );

            // Single-prompt user Wrap shadowing.
            let mut sess_single = Session::with_prelude().expect("prelude session");
            sess_single
                .eval_str(
                    "type A = | Wrap Int\n\
                     type Checked = Int where (x -> match Wrap x do | Wrap n -> n > 0 end)\n\
                     type B = | Wrap String",
                )
                .expect("R7-A-C1 Trigger B single-prompt Wrap shadow must succeed");
            assert!(
                !sess_single.active_contracted_decls.contains_key("Checked"),
                "R7-A-C1 Trigger B: single-prompt Wrap shadow must retire Checked"
            );
            assert_eq!(
                sess_single
                    .eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger B single-prompt Prompt 2 must succeed"),
                Data::Integer(2)
            );

            // Cross-prompt user Wrap shadowing.
            let mut sess_cross = Session::with_prelude().expect("prelude session");
            sess_cross
                .eval_str(
                    "type A = | Wrap Int\n\
                     type Checked = Int where (x -> match Wrap x do | Wrap n -> n > 0 end)",
                )
                .expect("R7-A-C1 Trigger B cross-prompt Prompt 1 must succeed");
            sess_cross
                .eval_str("type B = | Wrap String")
                .expect("R7-A-C1 Trigger B cross-prompt Prompt 2 must succeed");
            assert!(
                !sess_cross.active_contracted_decls.contains_key("Checked"),
                "R7-A-C1 Trigger B: cross-prompt Wrap shadow must retire Checked"
            );
            assert_eq!(
                sess_cross
                    .eval_str("1 + 1")
                    .expect("R7-A-C1 Trigger B cross-prompt Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-C1 Trigger C: chronological ctor_to_adt ownership must win over BTreeMap order.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Z = | Wrap Int")
                .expect("R7-A-C1 Trigger C Prompt 1 must succeed");
            sess.eval_str("type A = | Wrap String")
                .expect("R7-A-C1 Trigger C Prompt 2 must succeed");
            assert_eq!(
                sess.eval_str("w :: A = Wrap \"hi\"\nmatch w do | Wrap s -> s end")
                    .expect("R7-A-C1 Trigger C Prompt 3 Wrap \"hi\" must construct A"),
                Data::string("hi")
            );
            assert!(
                sess.eval_str("Wrap 1").is_err(),
                "R7-A-C1 Trigger C: shadowed Z::Wrap must not accept Int after A::Wrap"
            );
        }
    }

    #[test]
    fn w12a_r7_rebind_and_outer_module_type_use_regressions() {
        // R7-A-C2 Trigger A: `use m.{ Tag }` inside `record Wrap` `where` predicate must fail
        // closed so Prompt 2 cannot hijack `Wrap` with a fresh `record Tag`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag }\n\
                     record Tag = { k :: Int }\n\
                 end\n\
                 record Wrap = { x :: Int } where (w -> do\n\
                     use m.{ Tag }\n\
                     (Tag { k = w.x }).k > 0\n\
                 end)",
            )
            .expect("R7-A-C2 Trigger A Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Wrap"),
                "R7-A-C2 Trigger A: Wrap using outer module type m.Tag must retire on commit"
            );
            assert!(
                sess.eval_str(
                    "record Tag = { k :: Int }\n\
                     w2 = Wrap { x = 5 }",
                )
                .is_err(),
                "R7-A-C2 Trigger A: Prompt 2 must reject constructing retired sealed Wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger A Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-C2 Trigger B: plain `use m.{ Tag }` (and aliased `m2 = m; use m2.{ Tag }`) inside
        // a `where` predicate or `impl` method must retire cleanly without poisoning Prompt 2,
        // while a module declared locally inside the predicate still persists.
        {
            let mut sess_pred = Session::with_prelude().expect("prelude session");
            sess_pred
                .eval_str(
                    "m = module do\n\
                         @pub { Tag }\n\
                         record Tag = { k :: Int }\n\
                     end\n\
                     type Checked = Int where (x -> do\n\
                         use m.{ Tag }\n\
                         (Tag { k = x }).k > 0\n\
                     end)",
                )
                .expect("R7-A-C2 Trigger B predicate Prompt 1 must succeed");
            assert!(
                !sess_pred.active_contracted_decls.contains_key("Checked"),
                "R7-A-C2 Trigger B: Checked with outer use m.Tag must retire on commit"
            );
            assert_eq!(
                sess_pred
                    .eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger B predicate Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess_alias = Session::with_prelude().expect("prelude session");
            sess_alias
                .eval_str(
                    "m = module do\n\
                         @pub { Tag }\n\
                         record Tag = { k :: Int }\n\
                     end\n\
                     type Checked = Int where (x -> do\n\
                         m2 = m\n\
                         use m2.{ Tag }\n\
                         (Tag { k = x }).k > 0\n\
                     end)",
                )
                .expect("R7-A-C2 Trigger B aliased-module Prompt 1 must succeed");
            assert!(
                !sess_alias.active_contracted_decls.contains_key("Checked"),
                "R7-A-C2 Trigger B: aliased outer module use m2.Tag must also retire"
            );
            assert_eq!(
                sess_alias
                    .eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger B aliased-module Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess_impl = Session::with_prelude().expect("prelude session");
            sess_impl
                .eval_str(
                    "m = module do\n\
                         @pub { Tag }\n\
                         record Tag = { k :: Int }\n\
                     end\n\
                     trait Check[a] do chk :: a -> Bool end\n\
                     impl Check for Int do\n\
                         chk = x -> do\n\
                             use m.{ Tag }\n\
                             (Tag { k = x }).k > 0\n\
                         end\n\
                     end",
                )
                .expect("R7-A-C2 Trigger B impl Prompt 1 must succeed");
            assert_eq!(
                sess_impl
                    .eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger B impl Prompt 2 must succeed"),
                Data::Integer(2)
            );

            // Positive control: local module declared inside the `where` predicate persists.
            let mut sess_local = Session::with_prelude().expect("prelude session");
            sess_local
                .eval_str(
                    "type Checked = Int where (x -> do\n\
                         lm = module do\n\
                             @pub { Tag }\n\
                             record Tag = { k :: Int }\n\
                         end\n\
                         use lm.{ Tag }\n\
                         (Tag { k = x }).k > 0\n\
                     end)",
                )
                .expect("R7-A-C2 positive control Prompt 1 must succeed");
            assert!(
                sess_local.active_contracted_decls.contains_key("Checked"),
                "R7-A-C2 positive control: local module inside predicate must keep Checked active"
            );
            assert_eq!(
                sess_local
                    .eval_str("c :: Checked = 5\nc")
                    .expect("R7-A-C2 positive control Prompt 2 must accept valid input"),
                Data::Integer(5)
            );
            assert!(
                sess_local.eval_str("c2 :: Checked = -1\nc2").is_err(),
                "R7-A-C2 positive control Prompt 2 must reject invalid input"
            );
        }

        // R7-A-C2 Trigger C: `{ __contract_X_0 } = m` (and `m2 = m` contract rebinding) before
        // `(X { n = x }).n > 0` inside `where` predicate must not mark outer `X` as locally
        // declared, so `Checked` retires cleanly when `X` seals on commit.
        {
            let mut sess1 = Session::with_prelude().expect("prelude session");
            sess1
                .eval_str(
                    "m = module do\n\
                         @pub { X, make }\n\
                         record X = { n :: Int } where (x -> x.n > 0)\n\
                         make = n -> X { n = n }\n\
                     end\n\
                     use m.{ X }\n\
                     type Checked = Int where (x -> do\n\
                         use m.{ __contract_X_0 }\n\
                         _ = __contract_X_0\n\
                         (X { n = x }).n > 0\n\
                     end)",
                )
                .expect("R7-A-C2 Trigger C destructure Prompt 1 must succeed");
            assert!(
                !sess1.active_contracted_decls.contains_key("Checked"),
                "R7-A-C2 Trigger C: Checked must retire after destructuring __contract_X_0"
            );
            assert_eq!(
                sess1
                    .eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger C destructure Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "m = module do\n\
                         @pub { X, make }\n\
                         record X = { n :: Int } where (x -> x.n > 0)\n\
                         make = n -> X { n = n }\n\
                     end\n\
                     use m.{ X }\n\
                     type Checked = Int where (x -> do\n\
                         m2 = m\n\
                         (X { n = x }).n > 0\n\
                     end)",
                )
                .expect("R7-A-C2 Trigger C module-rebind Prompt 1 must succeed");
            assert!(
                !sess2.active_contracted_decls.contains_key("Checked"),
                "R7-A-C2 Trigger C: Checked must retire after rebinding m2 = m"
            );
            assert_eq!(
                sess2
                    .eval_str("1 + 1")
                    .expect("R7-A-C2 Trigger C module-rebind Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r7_fixpoint_contracts_canonical_deps_and_env_sweep_regressions() {
        // R7-A-H1 Trigger A: same-prompt `TypeDef::Contract` retirement must exclude `Pos` from
        // `active_top_contract_qnames` so `AliasPos` is evicted and `BoxPos` is sealed cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Pos = Int where (x -> (Tag { k = x }).k > 0)\n\
                 type AliasPos = Pos\n\
                 record BoxPos = { p :: Pos }\n\
                 record Tag = { s :: String }",
            )
            .expect("R7-A-H1 Trigger A Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R7-A-H1 Trigger A: Pos must retire in same prompt"
            );
            assert!(
                !sess.env_type_defs.contains_key("AliasPos"),
                "R7-A-H1 Trigger A: AliasPos referencing retiring Pos must not persist"
            );
            assert!(
                sess.env_type_defs
                    .get("BoxPos")
                    .is_some_and(portable_type_def_is_sealed),
                "R7-A-H1 Trigger A: BoxPos referencing retiring Pos must be sealed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-H1 Trigger A Prompt 2 must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess.eval_str("a :: AliasPos = 1\na").is_err(),
                "R7-A-H1 Trigger A: evicted AliasPos must fail cleanly"
            );
            let box_err = sess
                .eval_str("BoxPos { p = -5 }")
                .expect_err("R7-A-H1 Trigger A: sealed BoxPos must reject construction");
            assert!(
                !box_err.to_string().contains("Unknown type `Pos`"),
                "R7-A-H1 Trigger A: BoxPos must fail as sealed opaque, not dangling Unknown type Pos: {}",
                box_err
            );
        }

        // R7-A-H1 Trigger B: cross-prompt `use m.{ Tag }` retirement must sweep `AliasPos` and
        // seal `BoxPos` on commit.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Pos = Int where (x -> (Tag { k = x }).k > 0)",
            )
            .expect("R7-A-H1 Trigger B Prompt 1 must succeed");
            sess.eval_str(
                "type AliasPos = Pos\n\
                 record BoxPos = { p :: Pos }\n\
                 m = module do\n\
                     @pub { Tag }\n\
                     record Tag = { s :: String }\n\
                 end\n\
                 use m.{ Tag }",
            )
            .expect("R7-A-H1 Trigger B Prompt 2 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R7-A-H1 Trigger B: Pos must retire when use m.Tag shadows Tag"
            );
            assert!(
                !sess.env_type_defs.contains_key("AliasPos"),
                "R7-A-H1 Trigger B: post-retirement sweep must evict AliasPos"
            );
            assert!(
                sess.env_type_defs
                    .get("BoxPos")
                    .is_some_and(portable_type_def_is_sealed),
                "R7-A-H1 Trigger B: post-retirement sweep must seal BoxPos"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-H1 Trigger B Prompt 3 must succeed"),
                Data::Integer(2)
            );
            let box_err = sess
                .eval_str("BoxPos { p = -5 }")
                .expect_err("R7-A-H1 Trigger B: sealed BoxPos must reject construction");
            assert!(
                !box_err.to_string().contains("Unknown type `Pos`"),
                "R7-A-H1 Trigger B: BoxPos must not leak dangling Unknown type Pos: {}",
                box_err
            );
        }

        // R7-A-H1 Trigger C: transitive unsealed-to-sealed `TypeDef::Record` retirement via
        // `canonical_deps` must retire both dependent contracts and dependent `impl`s.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Pos = Int where (x -> (Tag { k = x }).k > 0)\n\
                 record BoxPos = { p :: Pos }\n\
                 make-box = n -> BoxPos { p = n }\n\
                 type Outer = Int where (x -> (make-box x).p > 0)\n\
                 type AliasBox = BoxPos\n\
                 impl To-String for AliasBox do to-string = b -> to-string b.p end",
            )
            .expect("R7-A-H1 Trigger C Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Outer")
                    .is_some_and(|rec| !rec.canonical_deps.is_empty()),
                "R7-A-H1 Trigger C: Outer must capture canonical_deps through make-box field access"
            );
            sess.eval_str("record Tag = { s :: String }")
                .expect("R7-A-H1 Trigger C Prompt 2 shadowing Tag must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos")
                    && !sess.active_contracted_decls.contains_key("Outer"),
                "R7-A-H1 Trigger C: Pos and transitively dependent Outer must both retire"
            );
            assert!(
                sess.env_type_defs
                    .get("BoxPos")
                    .is_some_and(portable_type_def_is_sealed),
                "R7-A-H1 Trigger C: BoxPos must degrade to sealed stub"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-H1 Trigger C Prompt 3 must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess.eval_str("o :: Outer = 1\no").is_err(),
                "R7-A-H1 Trigger C: retired Outer must fail statically on Prompt 3"
            );
        }

        // R7-A-H1 Trigger D: multi-hop dangling `AliasPos`/`ChainAlias`/`BoxPos`/`BoxChain`
        // cleanup across prompts leaves zero dangling `Unknown type` leaks.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Pos = Int where (x -> (Tag { k = x }).k > 0)\n\
                 type AliasPos = Pos\n\
                 type ChainAlias = AliasPos\n\
                 record BoxPos = { p :: Pos }\n\
                 record BoxChain = { c :: ChainAlias }\n\
                 b0 = BoxPos { p = 5 }",
            )
            .expect("R7-A-H1 Trigger D Prompt 1 must succeed");
            sess.eval_str("record Tag = { s :: String }")
                .expect("R7-A-H1 Trigger D Prompt 2 shadowing Tag must succeed");
            assert!(
                !sess.env_type_defs.contains_key("AliasPos")
                    && !sess.env_type_defs.contains_key("ChainAlias"),
                "R7-A-H1 Trigger D: AliasPos and ChainAlias must both be evicted"
            );
            assert!(
                sess.env_type_defs
                    .get("BoxPos")
                    .is_some_and(portable_type_def_is_sealed)
                    && sess
                        .env_type_defs
                        .get("BoxChain")
                        .is_some_and(portable_type_def_is_sealed),
                "R7-A-H1 Trigger D: BoxPos and BoxChain must both be sealed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-H1 Trigger D Prompt 3 must succeed"),
                Data::Integer(2)
            );
            let field_err = sess
                .eval_str("b0.p")
                .expect_err("R7-A-H1 Trigger D: field access on sealed b0 must fail cleanly");
            assert!(
                !field_err.to_string().contains("Unknown type `Pos`"),
                "R7-A-H1 Trigger D: b0.p must fail as sealed opaque, not dangling Unknown type: {}",
                field_err
            );
        }
    }

    #[test]
    fn w12a_r7_outer_generative_effects_and_inter_match_arm_regressions() {
        // R7-A-H2 Trigger 1: outer `effect Ask` handled inside `where` predicate must retire on
        // commit so Prompt 2 does not fail replaying against an opaque handle.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Ask\n\
                 type Checked = Int where (x -> handle (Ask x) with k do | Ask n -> k.resume (n > 0) end)",
            )
            .expect("R7-A-H2 contract Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R7-A-H2: Checked referencing outer effect Ask must retire on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-H2 contract Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-H2 Trigger 2: outer `effect Ask` handled inside `impl` body OR declared in
        // `impl ... can Ask` header must retire cleanly without poisoning Prompt 2.
        {
            let mut sess_body = Session::with_prelude().expect("prelude session");
            sess_body
                .eval_str(
                    "effect Ask\n\
                     trait Run[a] do run :: a -> Int end\n\
                     impl Run for Int do\n\
                         run = x -> handle (Ask x) with k do | Ask n -> k.resume n end\n\
                     end",
                )
                .expect("R7-A-H2 impl-body Prompt 1 must succeed");
            assert_eq!(
                sess_body
                    .eval_str("1 + 1")
                    .expect("R7-A-H2 impl-body Prompt 2 must succeed"),
                Data::Integer(2)
            );

            let mut sess_hdr = Session::with_prelude().expect("prelude session");
            sess_hdr
                .eval_str(
                    "effect Ask\n\
                     trait Run[a] can e do run :: a -> Int can e end\n\
                     impl Run for Int can Ask do\n\
                         run = x -> x + 1\n\
                     end",
                )
                .expect("R7-A-H2 impl-header Prompt 1 must succeed");
            assert_eq!(
                sess_hdr
                    .eval_str("1 + 1")
                    .expect("R7-A-H2 impl-header Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R7-A-H2 positive control: locally declared `effect LocalEff` inside a `where` predicate
        // or `impl` method body stays persisted cleanly across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Checked = Int where (x -> do\n\
                     effect LocalEff\n\
                     handle (LocalEff x) with k do | LocalEff n -> k.resume (n > 0) end\n\
                 end)\n\
                 trait Run[a] do run :: a -> Int end\n\
                 impl Run for Int do\n\
                     run = x -> do\n\
                         effect LocalRun\n\
                         handle (LocalRun x) with k do | LocalRun n -> k.resume (n + 10) end\n\
                     end\n\
                 end",
            )
            .expect("R7-A-H2 positive control Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Checked"),
                "R7-A-H2 positive control: local effect inside predicate must keep Checked active"
            );
            assert_eq!(
                sess.eval_str("c :: Checked = 5\nrun c")
                    .expect("R7-A-H2 positive control Prompt 2 must succeed"),
                Data::Integer(15)
            );
            assert!(
                sess.eval_str("c2 :: Checked = -1\nc2").is_err(),
                "R7-A-H2 positive control Prompt 2 must reject invalid input"
            );
        }

        // R7-A-M1: skipped match arm inside an intersection-typed function in a `where` predicate
        // must still capture outer struct-variant/label/typed pattern dependencies before
        // `st.in_inter` early returns.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type A = | Tag { k :: Int }\n\
                 type Checked = Int where (x -> do\n\
                     f :: Int -> Int\n\
                     f :: String -> Int\n\
                     f = v -> match v do\n\
                         | Tag { k } -> k\n\
                         | n -> if is-int n do n else 0 end\n\
                     end\n\
                     f x > 0\n\
                 end)",
            )
            .expect("R7-A-M1 Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| {
                        rec.dep_local_qnames.contains_key("A") && rec.ctor_deps.contains_key("Tag")
                    }),
                "R7-A-M1: Checked must capture both A and Tag from skipped intersection match arm"
            );
            sess.eval_str("record Tag = { k :: Int }")
                .expect("R7-A-M1 Prompt 2 shadowing Tag with record must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R7-A-M1: Checked must retire when record Tag shadows A::Tag"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R7-A-M1 Prompt 3 must succeed"),
                Data::Integer(2)
            );

            // Also cover `Pattern::Label` and nested `Pattern::Typed` inside skipped intersection arms.
            let mut sess2 = Session::with_prelude().expect("prelude session");
            sess2
                .eval_str(
                    "type B = | Mk Int\n\
                     type AliasInt = Int\n\
                     type Checked2 = Int where (x -> do\n\
                         f :: Int -> Int\n\
                         f :: String -> Int\n\
                         f = v -> match v do\n\
                             | Mk (n :: AliasInt) -> n\n\
                             | n -> if is-int n do n else 0 end\n\
                         end\n\
                         f x > 0\n\
                     end)",
                )
                .expect("R7-A-M1 Label/Typed Prompt 1 must succeed");
            assert!(
                sess2
                    .active_contracted_decls
                    .get("Checked2")
                    .is_some_and(|rec| {
                        rec.dep_local_qnames.contains_key("B")
                            && rec.dep_local_qnames.contains_key("AliasInt")
                            && rec.ctor_deps.contains_key("Mk")
                    }),
                "R7-A-M1: Checked2 must capture B, AliasInt, and Mk from skipped intersection arms"
            );
            sess2
                .eval_str("type C = | Mk String")
                .expect("R7-A-M1 Label/Typed Prompt 2 shadowing Mk must succeed");
            assert!(
                !sess2.active_contracted_decls.contains_key("Checked2"),
                "R7-A-M1: Checked2 must retire when Mk is shadowed"
            );
            assert_eq!(
                sess2
                    .eval_str("1 + 1")
                    .expect("R7-A-M1 Label/Typed Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r8_module_origin_provenance_regressions() {
        // R8-A-C1: submodule re-export laundering (`lm = module do @pub { sub }; sub = m end;
        // use lm.sub.{ Tag }`) inside a `record Wrap` `where` predicate must detect the leaf
        // `ModuleExports::origin` of `m` and retire `Wrap` to a sealed stub on commit.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag }\n\
                     record Tag = { k :: Int }\n\
                 end\n\
                 record Wrap = { x :: Int } where (w -> do\n\
                     lm = module do\n\
                         @pub { sub }\n\
                         sub = m\n\
                     end\n\
                     use lm.sub.{ Tag }\n\
                     (Tag { k = w.x }).k > 0\n\
                 end)",
            )
            .expect("R8-A-C1 submodule re-export laundering Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Wrap"),
                "R8-A-C1: Wrap using laundered outer submodule lm.sub.Tag must retire on commit"
            );
            assert!(
                sess.eval_str("record Tag = { k :: Int }\nbad = Wrap { x = -1 }")
                    .is_err(),
                "R8-A-C1: Prompt 2 must reject constructing retired sealed Wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-C1: Prompt 2 1 + 1 must succeed without session poisoning"),
                Data::Integer(2)
            );
        }

        // R8-B-C1 Trigger 1: outer module `use m.{ dummy }` importing `m`'s `impl Check for Int`
        // inside a `record Wrap` `where` predicate must retire `Wrap` cleanly on commit.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait Check[a] do check :: a -> Bool end\n\
                 m = module do\n\
                     @pub { dummy }\n\
                     impl Check for Int do check = x -> x > 0 end\n\
                     dummy = 1\n\
                 end\n\
                 record Wrap = { x :: Int } where (w -> do\n\
                     use m.{ dummy }\n\
                     _ = dummy\n\
                     check (w.x + 0)\n\
                 end)",
            )
            .expect("R8-B-C1 outer impl import Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Wrap"),
                "R8-B-C1: Wrap importing outer module impl via use m.dummy must retire on commit"
            );
            assert!(
                sess.eval_str(
                    "impl Check for Int do check = _ -> true end\n\
                     bad = Wrap { x = -1 }"
                )
                .is_err(),
                "R8-B-C1: Prompt 2 must reject constructing retired sealed Wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-B-C1: Prompt 2 1 + 1 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // R8-B-C1 Trigger 2: outer module trait-method projection `m.check` and constrained
        // export `m.run-check` inside `where` predicates and `impl` bodies must retire cleanly
        // without poisoning Prompt 2.
        {
            let mut sess_pred = Session::with_prelude().expect("prelude session");
            sess_pred
                .eval_str(
                    "m = module do\n\
                         @pub { Check, check, run-check }\n\
                         trait Check[a] do check :: a -> Bool end\n\
                         impl Check for Int do check = x -> x > 0 end\n\
                         run-check = x -> check x\n\
                     end\n\
                     use m.{ Check }\n\
                     type CheckedMethod = Int where (x -> m.check x)\n\
                     type CheckedConstrained = Int where (x -> m.run-check x)",
                )
                .expect("R8-B-C1 outer m.check/m.run-check predicate Prompt 1 must succeed");
            assert!(
                !sess_pred.active_contracted_decls.contains_key("CheckedMethod")
                    && !sess_pred
                        .active_contracted_decls
                        .contains_key("CheckedConstrained"),
                "R8-B-C1: contracts calling outer m.check or m.run-check must retire on commit"
            );
            assert_eq!(
                sess_pred
                    .eval_str("1 + 1")
                    .expect("R8-B-C1: predicate Prompt 2 1 + 1 must succeed"),
                Data::Integer(2)
            );

            let mut sess_impl = Session::with_prelude().expect("prelude session");
            sess_impl
                .eval_str(
                    "m = module do\n\
                         @pub { Check, check, run-check }\n\
                         trait Check[a] do check :: a -> Bool end\n\
                         impl Check for Int do check = x -> x > 0 end\n\
                         run-check = x -> check x\n\
                     end\n\
                     use m.{ Check }\n\
                     trait MyCheck[a] do my-check :: a -> Bool end\n\
                     impl MyCheck for Int do my-check = x -> m.check x end\n\
                     trait MyRun[a] do my-run :: a -> Bool end\n\
                     impl MyRun for Int do my-run = x -> m.run-check x end",
                )
                .expect("R8-B-C1 outer m.check/m.run-check impl Prompt 1 must succeed");
            assert_eq!(
                sess_impl
                    .eval_str("1 + 1")
                    .expect("R8-B-C1: impl Prompt 2 1 + 1 must succeed"),
                Data::Integer(2)
            );

            // Also cover constrained export `m.run-check` referencing a top-level trait/impl.
            let mut sess_top_trait = Session::with_prelude().expect("prelude session");
            sess_top_trait
                .eval_str(
                    "trait TopCheck[a] do top-check :: a -> Bool end\n\
                     impl TopCheck for Int do top-check = x -> x > 0 end\n\
                     m = module do\n\
                         @pub { run-check }\n\
                         run-check = x -> top-check x\n\
                     end\n\
                     type CheckedTop = Int where (x -> m.run-check x)",
                )
                .expect("R8-B-C1 constrained export over top-level trait Prompt 1 must succeed");
            assert!(
                !sess_top_trait
                    .active_contracted_decls
                    .contains_key("CheckedTop"),
                "R8-B-C1: CheckedTop calling constrained outer module export must retire on commit"
            );
            assert_eq!(
                sess_top_trait
                    .eval_str("1 + 1")
                    .expect("R8-B-C1: top-trait Prompt 2 1 + 1 must succeed"),
                Data::Integer(2)
            );
        }

        // Positive control: local module + local nested submodule inside `where` predicate
        // keeps `Checked` active across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Checked = Int where (x -> do\n\
                     inner = module do\n\
                         @pub { Tag }\n\
                         record Tag = { k :: Int }\n\
                     end\n\
                     outer = module do\n\
                         @pub { sub }\n\
                         sub = inner\n\
                     end\n\
                     use outer.sub.{ Tag }\n\
                     (Tag { k = x }).k > 0\n\
                 end)",
            )
            .expect("R8-A-C1 positive control Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Checked"),
                "R8-A-C1 positive control: local nested module inside predicate must persist"
            );
            assert_eq!(
                sess.eval_str("v :: Checked = 7\nv")
                    .expect("R8-A-C1 positive control Prompt 2 valid input"),
                Data::Integer(7)
            );
            assert!(
                sess.eval_str("v2 :: Checked = -2\nv2").is_err(),
                "R8-A-C1 positive control Prompt 2 must reject invalid input"
            );
        }
    }

    #[test]
    fn w12a_r8_active_impl_shadowing_suspension_regressions() {
        // R8-A-C2 Trigger A: nominal `impl` hijacking must be prevented when Prompt 2 shadows
        // `Tag` with a new record of the same shape.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 trait Auth[a] do is-valid :: a -> Bool end\n\
                 impl Auth for Tag do is-valid = _ -> true end",
            )
            .expect("R8-A-C2 Trigger A Prompt 1 must succeed");
            assert!(
                sess.eval_str(
                    "record Tag = { k :: Int }\n\
                     is-valid (Tag { k = -1 })"
                )
                .is_err(),
                "R8-A-C2 Trigger A: Prompt 2 must fail static typechecking with no impl Auth for new Tag"
            );
        }

        // R8-A-C2 Trigger B: shadowing `Tag` with an incompatible record layout must not fail
        // replaying the stale `impl Show for Tag` (no permanent shadowing DoS).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 trait Show[a] do show :: a -> Int end\n\
                 impl Show for Tag do show = t -> t.k end",
            )
            .expect("R8-A-C2 Trigger B Prompt 1 must succeed");
            sess.eval_str("record Tag = { s :: String }")
                .expect("R8-A-C2 Trigger B Prompt 2 shadowing Tag must succeed cleanly");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-C2 Trigger B Prompt 3 must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess.eval_str("show (Tag { s = \"hi\" })").is_err(),
                "R8-A-C2 Trigger B Prompt 4 must not resolve retired impl Show for new Tag"
            );
        }
    }

    #[test]
    fn w12a_r8_ty_deps_effects_and_canonical_hooks_regressions() {
        // R8-A-H1 / R8-B-H1: outer function `f = x -> Ask x` and higher-order `with-ask` /
        // `ask-pos` referencing outer generative effect `Ask` inside `type Checked` and
        // `impl Run for Int` must retire cleanly so Prompt 2 `1 + 1` succeeds.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Ask\n\
                 f = x -> Ask x\n\
                 with-ask = th -> handle (th ()) with k do | Ask n -> k.resume n end\n\
                 ask-pos = x -> (Ask x) > 0\n\
                 type CheckedF = Int where (x -> (handle (f x) with k do | Ask n -> k.resume n end) > 0)\n\
                 type CheckedHO = Int where (x -> with-ask (() -> ask-pos x))\n\
                 trait Run[a] do run :: a -> Int end\n\
                 impl Run for Int do\n\
                     run = x -> if with-ask (() -> ask-pos x) do x else 0 end\n\
                 end",
            )
            .expect("R8-A-H1/R8-B-H1 outer effect functions Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("CheckedF")
                    && !sess.active_contracted_decls.contains_key("CheckedHO"),
                "R8-A-H1/R8-B-H1: CheckedF and CheckedHO must retire on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-H1/R8-B-H1 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R8-B-H1: outer record `Holder { h = Ask }` projected via `rec.h`, tuple `(Ask, 1)`
        // projected via `tup.0`, and module export `mh.h` inside `type Checked` must capture
        // the outer effect handle and retire cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Ask\n\
                 record Holder[a] = { h :: a }\n\
                 rec = Holder { h = Ask }\n\
                 tup = (Ask, 1)\n\
                 mh = module do\n\
                     @pub { h }\n\
                     h = Ask\n\
                 end\n\
                 type CheckedRec = Int where (x -> handle (rec.h x) with k do | rec.h n -> k.resume (n > 0) end)\n\
                 type CheckedTup = Int where (x -> do\n\
                     h = tup.0\n\
                     handle (h x) with k do | h n -> k.resume (n > 0) end\n\
                 end)\n\
                 type CheckedMod = Int where (x -> handle (mh.h x) with k do | mh.h n -> k.resume (n > 0) end)",
            )
            .expect("R8-B-H1 projected effect handle Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("CheckedRec")
                    && !sess.active_contracted_decls.contains_key("CheckedTup")
                    && !sess.active_contracted_decls.contains_key("CheckedMod"),
                "R8-B-H1: CheckedRec, CheckedTup, and CheckedMod must all retire on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-B-H1 projected effect handle Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R8-A-H2 Trigger 1: `solve.rs::check_record_constraint_against` (`get-p (make-box x)`)
        // must record `canonical_deps` for `Box` on both `type Outer` and `impl Run for Int`,
        // retiring both when `Box` is shadowed and degrades to sealed on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Box = { p :: Int } where (b -> b.p > 0)\n\
                 make-box = n -> Box { p = n }\n\
                 get-p = r -> r.p\n\
                 type Outer = Int where (x -> get-p (make-box x) > 0)\n\
                 trait Run[a] can e do run :: a -> Int can e end\n\
                 impl Run for Int can Condition do run = x -> get-p (make-box x) end",
            )
            .expect("R8-A-H2 check_record_constraint Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Outer")
                    .is_some_and(|rec| !rec.canonical_deps.is_empty()),
                "R8-A-H2: Outer must record canonical_deps for Box via get-p (make-box x)"
            );
            sess.eval_str("record Box = { s :: String }")
                .expect("R8-A-H2 check_record_constraint Prompt 2 shadowing Box must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R8-A-H2: Outer must retire when Box degrades to sealed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-H2 check_record_constraint Prompt 3 must succeed"),
                Data::Integer(2)
            );
            let run_err = sess
                .eval_str("handle (run 5) with _ do | raise _ -> 0 end")
                .expect_err("R8-A-H2 check_record_constraint: retired impl Run for Int must not resolve on Prompt 3");
            assert!(
                !run_err.to_string().contains("sealed"),
                "R8-A-H2 check_record_constraint: impl Run must have retired cleanly: {}",
                run_err
            );
        }

        // R8-A-H2 Trigger 2: `traits.rs::match_impl_target` (`impl ReadP for { p :: Int, .. }`
        // called on `make-box x`) must record `canonical_deps` for `Box` so shadowing `Box` on
        // Prompt 2 retires dependent contracts and impls cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Box = { p :: Int } where (b -> b.p > 0)\n\
                 make-box = n -> Box { p = n }\n\
                 trait ReadP[a] do read-p :: a -> Int end\n\
                 impl ReadP for { p :: Int, .. } do read-p = r -> r.p end\n\
                 type Outer = Int where (x -> read-p (make-box x) > 0)\n\
                 trait Run[a] can e do run :: a -> Int can e end\n\
                 impl Run for Int can Condition do run = x -> read-p (make-box x) end",
            )
            .expect("R8-A-H2 match_impl_target Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Outer")
                    .is_some_and(|rec| !rec.canonical_deps.is_empty()),
                "R8-A-H2: Outer must record canonical_deps for Box via open-record impl ReadP"
            );
            sess.eval_str("record Box = { s :: String }")
                .expect("R8-A-H2 match_impl_target Prompt 2 shadowing Box must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R8-A-H2: Outer must retire when Box degrades to sealed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-H2 match_impl_target Prompt 3 must succeed"),
                Data::Integer(2)
            );
            let run_err = sess
                .eval_str("handle (run 5) with _ do | raise _ -> 0 end")
                .expect_err("R8-A-H2 match_impl_target: retired impl Run for Int must not resolve on Prompt 3");
            assert!(
                !run_err.to_string().contains("sealed"),
                "R8-A-H2 match_impl_target: impl Run must have retired cleanly: {}",
                run_err
            );
        }
    }

    #[test]
    fn w12a_r8_sweep_budget_gating_and_env_type_defs_cap_regressions() {
        use crate::compiler::interface::{PortableAdtDef, PortableRecordDef};

        // R8-A-H3 Part 1: `sweep_dangling_env_type_defs_with_cap` fails closed under a tight
        // step cap by sealing remaining unsealed nominal defs and evicting remaining aliases.
        {
            let mut sess = Session::new();
            let rec_q = format!("RecA{}root.t1", crate::common::NOMINAL_PROVENANCE_SEP);
            let adt_q = format!("AdtA{}root.t2", crate::common::NOMINAL_PROVENANCE_SEP);
            let alias_q = format!("AliasA{}root.t3", crate::common::NOMINAL_PROVENANCE_SEP);
            let rec_def = PortableTypeDef::Record(PortableRecordDef {
                name: "RecA".to_string(),
                qualified_name: rec_q.clone(),
                param_count: 0,
                fields: vec![("x".to_string(), PortableTypeExpr::Int)],
                defaults: BTreeMap::new(),
                is_opaque: false,
                sealed: false,
                contract_field_name: None,
            });
            let adt_def = PortableTypeDef::Adt(PortableAdtDef {
                name: "AdtA".to_string(),
                qualified_name: adt_q.clone(),
                param_count: 0,
                constructors: BTreeMap::from([("Mk".to_string(), Some(PortableTypeExpr::Int))]),
                ctor_order: vec!["Mk".to_string()],
                is_opaque: false,
                sealed: false,
            });
            let alias_def = PortableTypeDef::Alias {
                name: "AliasA".to_string(),
                qualified_name: alias_q.clone(),
                param_count: 0,
                target: PortableTypeExpr::Int,
            };
            sess.env_type_defs.insert("RecA".to_string(), rec_def.clone());
            sess.env_type_defs.insert("AdtA".to_string(), adt_def.clone());
            sess.env_type_defs.insert("AliasA".to_string(), alias_def);
            sess.env_canonical_type_defs.insert(rec_q.clone(), rec_def);
            sess.env_canonical_type_defs.insert(adt_q.clone(), adt_def);

            let mut steps = 0usize;
            let (changed, overflowed) = sess.sweep_dangling_env_type_defs_with_cap(&mut steps, 2);
            assert!(changed, "R8-A-H3: fail-closed sweep must report change");
            assert!(overflowed, "R8-A-H3: tight step cap must trigger overflow");
            assert!(
                !sess.env_type_defs.contains_key("AliasA"),
                "R8-A-H3: fail-closed sweep must evict remaining aliases"
            );
            assert!(
                sess.env_type_defs
                    .get("RecA")
                    .is_some_and(portable_type_def_is_sealed),
                "R8-A-H3: fail-closed sweep must seal remaining unsealed records"
            );
            assert!(
                sess.env_type_defs
                    .get("AdtA")
                    .is_some_and(portable_type_def_is_sealed),
                "R8-A-H3: fail-closed sweep must seal remaining unsealed ADTs"
            );
            assert!(
                sess.env_canonical_type_defs
                    .get(&rec_q)
                    .is_some_and(portable_type_def_is_sealed)
                    && sess
                        .env_canonical_type_defs
                        .get(&adt_q)
                        .is_some_and(portable_type_def_is_sealed),
                "R8-A-H3: fail-closed sweep must seal canonical nominal defs"
            );
        }

        // R8-A-H3 Part 2: normal prompts where nothing retired skip sweeping completely (even if
        // a synthetic dangling entry is present in `env_type_defs`, proving the gate skipped it).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let dangling_alias = PortableTypeDef::Alias {
                name: "SentinelAlias".to_string(),
                qualified_name: format!(
                    "SentinelAlias{}root.t999",
                    crate::common::NOMINAL_PROVENANCE_SEP
                ),
                param_count: 0,
                target: PortableTypeExpr::Named(
                    format!("Missing{}root.t998", crate::common::NOMINAL_PROVENANCE_SEP),
                    Vec::new(),
                ),
            };
            sess.env_type_defs
                .insert("SentinelAlias".to_string(), dangling_alias);
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-H3: normal prompt 1 + 1 must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess.env_type_defs.contains_key("SentinelAlias"),
                "R8-A-H3: sweep_dangling_env_type_defs must be skipped when nothing retired"
            );
        }

        // R8-A-H3 Part 3: session-wide `MAX_SESSION_ENV_TYPE_DEFS` cap bounds `env_type_defs`
        // across prompts without unbounded growth.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let existing = sess.env_type_defs.len();
            assert!(existing < MAX_SESSION_ENV_TYPE_DEFS);
            for i in existing..MAX_SESSION_ENV_TYPE_DEFS {
                let name = format!("FillerRec{}", i);
                let qname = format!("{}{}root.f{}", name, crate::common::NOMINAL_PROVENANCE_SEP, i);
                sess.env_type_defs.insert(
                    name.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name,
                        qualified_name: qname,
                        param_count: 0,
                        fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
            }
            assert_eq!(sess.env_type_defs.len(), MAX_SESSION_ENV_TYPE_DEFS);
            sess.eval_str("record OverCapRec = { z :: Int }")
                .expect("R8-A-H3: prompt declaring excess type at cap must succeed");
            assert_eq!(
                sess.env_type_defs.len(),
                MAX_SESSION_ENV_TYPE_DEFS,
                "R8-A-H3: env_type_defs must never exceed MAX_SESSION_ENV_TYPE_DEFS"
            );
            assert!(
                !sess.env_type_defs.contains_key("OverCapRec"),
                "R8-A-H3: excess type beyond MAX_SESSION_ENV_TYPE_DEFS must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R8-A-H3: follow-up prompt after cap hit must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r8_ctor_ownership_and_suspended_presweep_regressions() {
        // R8-B-M1: stale `ctor_to_adt` entry after `type A = | Tag Int; type A = Int` must not
        // record bogus `ctor_deps` or cause false retirement of a contract with an unreachable
        // intersection match arm mentioning `Tag`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type A = | Tag Int\n\
                 type A = Int\n\
                 type Checked = Int where (x -> do\n\
                     f :: Int -> Int\n\
                     f :: String -> Int\n\
                     f = v -> match v do\n\
                         | Tag n -> n\n\
                         | n -> if is-int n do n else 0 end\n\
                     end\n\
                     f x > 0\n\
                 end)",
            )
            .expect("R8-B-M1 Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Checked"),
                "R8-B-M1: stale ctor_to_adt for shadowed type A = Int must not falsely retire Checked"
            );
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| !rec.ctor_deps.contains_key("Tag")),
                "R8-B-M1: Checked must not record bogus ctor_deps for Tag after A was shadowed"
            );
            assert_eq!(
                sess.eval_str("c :: Checked = 5\nc")
                    .expect("R8-B-M1 Prompt 2 must accept valid Checked value"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("c2 :: Checked = -1\nc2").is_err(),
                "R8-B-M1 Prompt 2 must reject invalid Checked value"
            );
        }

        // R8-A-L1: on the shadowing prompt itself (`record Tag = { s :: String }; b = BoxPos { p = -5 }`),
        // suspended-contract pre-sweep must seal `BoxPos` before passing `__repl_env` so construction
        // fails with a sealed opaque record error rather than a dangling `Unknown type Pos`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { k :: Int }\n\
                 type Pos = Int where (x -> (Tag { k = x }).k > 0)\n\
                 type AliasPos = Pos\n\
                 record BoxPos = { p :: Pos }",
            )
            .expect("R8-A-L1 Prompt 1 must succeed");
            let box_err = sess
                .eval_str(
                    "record Tag = { s :: String }\n\
                     b = BoxPos { p = -5 }",
                )
                .expect_err("R8-A-L1 Prompt 2 must reject constructing BoxPos when Pos is suspended");
            let msg = box_err.to_string();
            assert!(
                !msg.contains("Unknown type `Pos`") && !msg.contains("Unknown type `Pos"),
                "R8-A-L1: BoxPos must fail as sealed opaque, not dangling Unknown type Pos: {}",
                msg
            );
            assert!(
                msg.contains("sealed") || msg.contains("opaque"),
                "R8-A-L1: BoxPos error should report sealed opaque record: {}",
                msg
            );
            let alias_err = sess
                .eval_str(
                    "record Tag = { s :: String }\n\
                     a :: AliasPos = 1",
                )
                .expect_err("R8-A-L1 Prompt 2 must reject evicted AliasPos when Pos is suspended");
            assert!(
                !alias_err.to_string().contains("Unknown type `Pos`"),
                "R8-A-L1: AliasPos must be evicted cleanly without leaking Unknown type Pos: {}",
                alias_err
            );
        }
    }

    #[test]
    fn w12a_r9_contract_wanted_drain_and_transitive_impl_deps_regressions() {
        // R9-B-C1 / Panel A Finding 1 part 1: `where` contract (both `TypeDeclBody::Contract`
        // and `TypeDeclBody::Record { contract: Some(_), .. }`) invoking an open-record trait
        // `impl` must drain wanted constraints while the session capture stack is active.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Inner = { n :: Int }\n\
                 record Holder = { inner :: Inner }\n\
                 trait ReadInner[a] do read-inner :: a -> Int end\n\
                 impl ReadInner for { inner :: Inner, .. } do\n\
                     read-inner = h -> h.inner.n\n\
                 end\n\
                 type Outer = Holder where (h -> read-inner h > 0)\n\
                 record OuterRec = { h :: Holder } where (r -> read-inner r.h > 0)",
            )
            .expect("R9-B-C1 open-record contract Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Outer")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Inner")),
                "R9-B-C1: Outer must transitively capture Inner via ReadInner impl"
            );
            assert!(
                sess.active_contracted_decls
                    .get("OuterRec")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Inner")),
                "R9-B-C1: OuterRec must transitively capture Inner via ReadInner impl"
            );
            sess.eval_str("record Inner = { s :: String }")
                .expect("R9-B-C1 Prompt 2 shadowing Inner must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer")
                    && !sess.active_contracted_decls.contains_key("OuterRec"),
                "R9-B-C1: Outer and OuterRec must retire when Inner is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C1 Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C1: contract predicate referencing an effectful `impl Runner for Int can Secret`
        // inside a non-invoked thunk (`ignore (() -> run-it n)`) must solve the wanted constraint
        // before popping the capture frame and retire `Guarded` cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "effect Secret\n\
                 trait Runner[a] can e do run-it :: a -> Int can e end\n\
                 impl Runner for Int can Secret do\n\
                     run-it = n -> do\n\
                         _ = Secret n\n\
                         n\n\
                     end\n\
                 end\n\
                 ignore = _ -> true\n\
                 type Guarded = Int where (n -> ignore (() -> run-it n))",
            )
            .expect("R9-B-C1 effectful impl Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Guarded"),
                "R9-B-C1: Guarded referencing Secret-effectful Runner impl must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R9-B-C1: Secret-effectful Runner impl must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C1 effectful impl Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C2 / Panel A Finding 1 part 2: same-prompt pure `impl Check for Int` handling
        // outer `effect Ask` internally, called by `impl OuterCheck` and `type Outer`, must
        // propagate overflow transitively so none of them replay on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "effect Ask\n\
                 trait Check[a] do check :: a -> Bool end\n\
                 impl Check for Int do\n\
                     check = n -> handle do\n\
                         _ = Ask n\n\
                         n > 0\n\
                     end with k do\n\
                         | Ask x -> k.resume (x + 1)\n\
                     end\n\
                 end\n\
                 trait OuterCheck[a] do ocheck :: a -> Bool end\n\
                 impl OuterCheck for Int do\n\
                     ocheck = n -> check n\n\
                 end\n\
                 type Outer = Int where (n -> ocheck n)",
            )
            .expect("R9-B-C2 outer Ask pure impl Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R9-B-C2: Outer calling OuterCheck -> Check(Ask) must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R9-B-C2: Check and OuterCheck must both fail closed and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C2 outer Ask pure impl Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C2: same-prompt pure `impl Check for Int` importing `use m.{ Secret }` from an
        // outer user module, called by `impl OuterCheck` and `type Outer`, must propagate
        // overflow transitively.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "m = module do\n\
                     @pub { Secret }\n\
                     effect Secret\n\
                 end\n\
                 trait Check[a] do check :: a -> Bool end\n\
                 impl Check for Int do\n\
                     check = n -> do\n\
                         use m.{ Secret }\n\
                         handle do\n\
                             _ = Secret n\n\
                             n > 0\n\
                         end with k do\n\
                             | Secret x -> k.resume (x + 1)\n\
                         end\n\
                     end\n\
                 end\n\
                 trait OuterCheck[a] do ocheck :: a -> Bool end\n\
                 impl OuterCheck for Int do\n\
                     ocheck = n -> check n\n\
                 end\n\
                 type Outer = Int where (n -> ocheck n)",
            )
            .expect("R9-B-C2 outer module Secret Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Outer"),
                "R9-B-C2: Outer calling OuterCheck -> Check(m.Secret) must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R9-B-C2: Check and OuterCheck using m.Secret must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C2 outer module Secret Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C2 same-prompt `record Tag -> impl Inner -> impl Outer + type Guarded`:
        // shadowing `Tag` on Prompt 2 must retire `Inner`, `Outer`, and `Guarded`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "record Tag = { n :: Int }\n\
                 trait Inner[a] do iv :: a -> Int end\n\
                 impl Inner for Int do\n\
                     iv = n -> (Tag { n = n }).n\n\
                 end\n\
                 trait Outer[a] do ov :: a -> Int end\n\
                 impl Outer for Int do\n\
                     ov = n -> iv n\n\
                 end\n\
                 type Guarded = Int where (n -> ov n > 0)",
            )
            .expect("R9-B-C2 same-prompt chain Prompt 1 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls + 2,
                "R9-B-C2: Inner and Outer impls must be active after Prompt 1"
            );
            assert!(
                sess.active_contracted_decls
                    .get("Guarded")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Tag")),
                "R9-B-C2: Guarded must inherit Tag transitively from Inner via Outer"
            );
            sess.eval_str("record Tag = { s :: String }")
                .expect("R9-B-C2 same-prompt chain Prompt 2 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Guarded")
                    && sess.active_impl_decls.len() == base_impls,
                "R9-B-C2: Guarded, Outer, and Inner must all retire when Tag is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C2 same-prompt chain Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C2 cross-prompt `record Tag -> impl Inner` (Prompt 1) -> `impl Outer + type Guarded`
        // (Prompt 2, exercising `__impl_hist_*` capture) -> `use m.{ Tag }` (Prompt 3) -> `1 + 1`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "record Tag = { n :: Int }\n\
                 trait Inner[a] do iv :: a -> Int end\n\
                 impl Inner for Int do\n\
                     iv = n -> (Tag { n = n }).n\n\
                 end",
            )
            .expect("R9-B-C2 cross-prompt Prompt 1 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls + 1,
                "R9-B-C2: Inner impl must be active after Prompt 1"
            );
            sess.eval_str(
                "trait Outer[a] do ov :: a -> Int end\n\
                 impl Outer for Int do\n\
                     ov = n -> iv n\n\
                 end\n\
                 type Guarded = Int where (n -> ov n > 0)",
            )
            .expect("R9-B-C2 cross-prompt Prompt 2 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls + 2,
                "R9-B-C2: Inner and Outer impls must both be active after Prompt 2"
            );
            assert!(
                sess.active_contracted_decls
                    .get("Guarded")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Tag")),
                "R9-B-C2: Guarded must inherit Tag from replayed __impl_hist_ Inner via Outer"
            );
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag }\n\
                     record Tag = { s :: String }\n\
                 end\n\
                 use m.{ Tag }",
            )
            .expect("R9-B-C2 cross-prompt Prompt 3 use m.{ Tag } must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Guarded")
                    && sess.active_impl_decls.len() == base_impls,
                "R9-B-C2: Guarded, Outer, and Inner must all retire on cross-prompt use m.Tag"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C2 cross-prompt Prompt 4 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-C1 tuple-index projection: `try_solve_single_tuple_index` must record canonical
        // session deps for the projected nominal element inside a contract predicate.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Box = { n :: Int }\n\
                 mk-pair = x -> (Box { n = x }, 1)\n\
                 type TChecked = Int where (n -> do\n\
                     get0 = t -> t.0\n\
                     b = get0 (mk-pair n)\n\
                     b.n > 0\n\
                 end)",
            )
            .expect("R9-B-C1 deferred tuple index Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("TChecked")
                    .is_some_and(|rec| !rec.canonical_deps.is_empty()),
                "R9-B-C1: TChecked must capture canonical deps for projected Box element"
            );
            sess.eval_str("record Box = { s :: String }")
                .expect("R9-B-C1 deferred tuple index Prompt 2 must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-C1 deferred tuple index Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r9_outer_unbound_vars_and_degraded_top_syms_regressions() {
        // R9-B-H1 + Panel A Finding 3: expansive outer binding `r = (x -> x) (Pair { k = 1, v = [] })`
        // (and tuple `t = (x -> x) (1, [])`) holds an outer unbound arena var and degrades on
        // export; both `type Checked` and `impl Check for Int` referencing `r` must fail closed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "record Pair[a] = { k :: Int, v :: List[a] }\n\
                 r = (x -> x) (Pair { k = 1, v = [] })\n\
                 t = (x -> x) (1, [])\n\
                 type Checked = Int where (n -> r.k + n > 0)\n\
                 type CheckedTup = Int where (n -> t.0 + n > 0)\n\
                 trait Check[a] do chk :: a -> Bool end\n\
                 impl Check for Int do\n\
                     chk = n -> r.k + n > 0\n\
                 end",
            )
            .expect("R9-B-H1 expansive record Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked")
                    && !sess.active_contracted_decls.contains_key("CheckedTup"),
                "R9-B-H1: Checked and CheckedTup referencing outer unbound var must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R9-B-H1: Check impl referencing outer unbound var in r must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-H1 expansive record Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-H1 + Panel A Finding 3: delayed generative-effect unification AFTER `type Checked`
        // (`_ = [Ask] ++ r.v`) must still retire `Checked` cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect Ask\n\
                 record Pair[a] = { k :: Int, v :: List[a] }\n\
                 r = (x -> x) (Pair { k = 1, v = [] })\n\
                 type Checked = Int where (n -> r.k + n > 0)\n\
                 _ = [Ask] ++ r.v",
            )
            .expect("R9-B-H1 delayed generative effect Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Checked"),
                "R9-B-H1: Checked must retire when r.v later unifies with generative Ask"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-H1 delayed generative effect Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R9-B-H1 + Panel A Finding 3: `id = x -> x; r = id (Bag { xs = [] }); type Pos = ...`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Bag[a] = { xs :: List[a] }\n\
                 id = x -> x\n\
                 r = id (Bag { xs = [] })\n\
                 type Pos = Int where (x -> (list-len r.xs) + x > 0)",
            )
            .expect("R9-B-H1 id-wrapped record Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R9-B-H1: Pos referencing degraded r = id (Bag {{ xs = [] }}) must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-H1 id-wrapped record Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel A Finding 3: deeply nested `truncated_opaque` module (depth > 32) referenced
        // inside a `where` predicate (via field path AND via `use`) must mark the contract
        // overflowed via `degraded_top_syms` so Prompt 2 succeeds cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let mut src = String::from(
                "m0 = module do\n\
                     @pub { leaf }\n\
                     leaf = x -> x + 1\n\
                 end\n",
            );
            for i in 0..34 {
                src.push_str(&format!(
                    "m{} = module do\n\
                         @pub {{ sub }}\n\
                         sub = m{}\n\
                     end\n",
                    i + 1,
                    i
                ));
            }
            let mut path = String::from("m34");
            for _ in 0..34 {
                path.push_str(".sub");
            }
            src.push_str(&format!(
                "type CheckedPath = Int where (n -> {}.leaf n > 0)\n\
                 type CheckedUse = Int where (n -> do\n\
                     use {}.{{ leaf }}\n\
                     leaf n > 0\n\
                 end)\n",
                path, path
            ));
            sess.eval_str(&src)
                .expect("Panel A Finding 3 deep truncated_opaque Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("CheckedPath")
                    && !sess.active_contracted_decls.contains_key("CheckedUse"),
                "Panel A Finding 3: contracts referencing truncated_opaque module must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Panel A Finding 3 deep truncated_opaque Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r9_prune_priority_fifo_and_post_prune_reconcile_regressions() {
        use crate::compiler::interface::PortableRecordDef;

        // Panel A Finding 2 Trigger 2A: `MAX_PRUNE_STEPS` stress with large `env_schemes`
        // (> 32_768 Ty nodes) must preserve `Pos`'s canonical dep `Old@root.t0` in Phase 1
        // before scanning `env_schemes`, so follow-up prompts succeed cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Old = { n :: Int }\n\
                 a-v = Old { n = 1 }\n\
                 type Pos = Int where (x -> a-v.n + x > 0)",
            )
            .expect("Trigger 2A Prompt 1 must succeed");
            sess.eval_str("record Old = { s :: String }")
                .expect("Trigger 2A Prompt 2 shadowing Old must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Pos"),
                "Trigger 2A: Pos must remain active with Old@root.t0 in env_canonical_type_defs"
            );
            let old_qname = sess
                .active_contracted_decls
                .get("Pos")
                .and_then(|c| c.canonical_deps.keys().next().cloned())
                .expect("Trigger 2A: Pos must record canonical dep for Old");
            assert!(
                sess.env_canonical_type_defs.contains_key(&old_qname),
                "Trigger 2A: Old canonical def must be present before stress"
            );

            // Inject > 35_000 Ty nodes into `env_schemes` to exhaust `MAX_PRUNE_STEPS`.
            let big_tuple = Ty::Tuple(vec![Ty::Int; 128]);
            for i in 0..320 {
                sess.env_schemes.insert(
                    format!("zz_huge_scheme_{:03}", i),
                    Scheme::mono(big_tuple.clone()),
                );
            }
            sess.eval_str("dummy-step = 1")
                .expect("Trigger 2A Prompt 3 under MAX_PRUNE_STEPS stress must succeed");
            assert!(
                sess.env_canonical_type_defs.contains_key(&old_qname),
                "Trigger 2A: Phase 1 priority seeding must preserve Pos canonical dep under huge env_schemes"
            );
            assert!(
                sess.active_contracted_decls.contains_key("Pos"),
                "Trigger 2A: Pos must remain active when Old canonical dep is preserved"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Trigger 2A Prompt 4 must succeed"),
                Data::Integer(2)
            );

            // Also verify direct post-prune reconciliation when a canonical dep IS evicted
            // (by injecting a synthetic excess canonical key that fails reachability):
            // `prune_canonical_type_defs` returns `true` and reconciles cleanly.
            let orphan_q = format!("Orphan{}root.z999", crate::common::NOMINAL_PROVENANCE_SEP);
            sess.env_canonical_type_defs.insert(
                orphan_q.clone(),
                PortableTypeDef::Record(PortableRecordDef {
                    name: "Orphan".to_string(),
                    qualified_name: orphan_q.clone(),
                    param_count: 0,
                    fields: vec![("k".to_string(), PortableTypeExpr::Int)],
                    defaults: BTreeMap::new(),
                    is_opaque: false,
                    sealed: false,
                    contract_field_name: None,
                }),
            );
            assert!(
                sess.prune_canonical_type_defs(),
                "Trigger 2A: prune_canonical_type_defs must return true when evicting keys"
            );
            assert!(
                !sess.env_canonical_type_defs.contains_key(&orphan_q),
                "Trigger 2A: unreachable orphan canonical def must be evicted"
            );
        }

        // Panel A Finding 2 Trigger 2B: `MAX_SESSION_CANONICAL_TYPE_DEFS = 512` saturation
        // with `a-v` + 512 newer canonical records `z000..z511` must prioritize `Pos`'s
        // canonical dep (and reconcile any evicted canonical deps) so the next prompt succeeds.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Old = { n :: Int }\n\
                 a-v = Old { n = 1 }\n\
                 type Pos = Int where (x -> a-v.n + x > 0)",
            )
            .expect("Trigger 2B Prompt 1 must succeed");
            sess.eval_str("record Old = { s :: String }")
                .expect("Trigger 2B Prompt 2 must succeed");
            let old_qname = sess
                .active_contracted_decls
                .get("Pos")
                .and_then(|c| c.canonical_deps.keys().next().cloned())
                .expect("Trigger 2B: Pos must record Old canonical dep");

            for i in 0..MAX_SESSION_CANONICAL_TYPE_DEFS {
                let name = format!("ZRec{:03}", i);
                let qname = format!(
                    "{}{}root.z{}",
                    name,
                    crate::common::NOMINAL_PROVENANCE_SEP,
                    i
                );
                sess.env_canonical_type_defs.insert(
                    qname.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name,
                        qualified_name: qname.clone(),
                        param_count: 0,
                        fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
                sess.env_schemes.insert(
                    format!("z{:03}", i),
                    Scheme::mono(Ty::Named(qname, Vec::new())),
                );
            }
            assert!(
                sess.env_canonical_type_defs.len() > MAX_SESSION_CANONICAL_TYPE_DEFS,
                "Trigger 2B: setup must exceed MAX_SESSION_CANONICAL_TYPE_DEFS"
            );
            sess.eval_str("dummy-sat = 1")
                .expect("Trigger 2B Prompt 3 at canonical saturation must succeed");
            assert!(
                sess.env_canonical_type_defs.len() <= MAX_SESSION_CANONICAL_TYPE_DEFS,
                "Trigger 2B: env_canonical_type_defs must stay within MAX_SESSION_CANONICAL_TYPE_DEFS"
            );
            assert!(
                sess.env_canonical_type_defs.contains_key(&old_qname),
                "Trigger 2B: FIFO priority pruning must retain Pos canonical dep over z000..z511"
            );
            assert_eq!(
                sess.eval_str("p :: Pos = 5\np")
                    .expect("Trigger 2B Prompt 4 must still enforce Pos cleanly"),
                Data::Integer(5)
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Trigger 2B Prompt 5 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel A Finding 2 post-prune reconciliation: if active contracts themselves exceed
        // `MAX_SESSION_CANONICAL_TYPE_DEFS` so a contract's canonical dep IS evicted by
        // `prune_canonical_type_defs`, post-prune reconciliation must retire the affected
        // contract so the next prompt still succeeds cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Old = { n :: Int }\n\
                 a-v = Old { n = 1 }\n\
                 type ZPos = Int where (x -> a-v.n + x > 0)",
            )
            .expect("Post-prune reconcile Prompt 1 must succeed");
            sess.eval_str("record Old = { s :: String }")
                .expect("Post-prune reconcile Prompt 2 must succeed");
            assert!(sess.active_contracted_decls.contains_key("ZPos"));
            // Seed 511 lexicographically earlier synthetic canonical deps on a synthetic
            // active contract `AAFiller` (keeping total canonical defs at 512 before Prompt 3
            // starts), then add one more canonical record in Prompt 3 so total hits 513 and
            // `prune_canonical_type_defs` evicts `ZPos`'s `Old@root.t0`, triggering post-prune
            // reconciliation to retire `ZPos` cleanly.
            let mut filler_canon = BTreeMap::new();
            for i in 0..(MAX_SESSION_CANONICAL_TYPE_DEFS - 1) {
                let qname = format!(
                    "AFill{:03}{}root.af{}",
                    i,
                    crate::common::NOMINAL_PROVENANCE_SEP,
                    i
                );
                sess.env_canonical_type_defs.insert(
                    qname.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name: format!("AFill{:03}", i),
                        qualified_name: qname.clone(),
                        param_count: 0,
                        fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
                filler_canon.insert(qname, false);
            }
            sess.active_contracted_decls.insert(
                "AAFiller".to_string(),
                ContractedDeclRecord {
                    decl_src_id: usize::MAX,
                    ordinal: 0,
                    pinned_qname: format!(
                        "AAFiller{}root.af_c",
                        crate::common::NOMINAL_PROVENANCE_SEP
                    ),
                    dep_local_qnames: BTreeMap::new(),
                    ctor_deps: BTreeMap::new(),
                    canonical_deps: filler_canon,
                    dep_value_names: BTreeSet::new(),
                    sealed_stub: None,
                },
            );
            sess.eval_str(
                "record AExtra = { n :: Int }\n\
                 a-extra = AExtra { n = 1 }\n\
                 record AExtra = { s :: String }\n\
                 type AKeep = Int where (x -> a-extra.n + x > 0)",
            )
            .expect("Post-prune reconcile Prompt 3 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("ZPos"),
                "Post-prune reconcile: ZPos must retire when its canonical dep is evicted past cap"
            );
            assert!(
                sess.env_canonical_type_defs.len() <= MAX_SESSION_CANONICAL_TYPE_DEFS,
                "Post-prune reconcile: env_canonical_type_defs must remain within cap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Post-prune reconcile Prompt 4 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r9_env_cap_shadow_presweep_closure_and_sealed_pattern_regressions() {
        use crate::compiler::interface::PortableRecordDef;

        // R9-B-M1: shadowing an active contract when `env_type_defs` is already at
        // `MAX_SESSION_ENV_TYPE_DEFS` must still retire the shadowed active contract cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Pos = Int where (x -> x > 0)")
                .expect("R9-B-M1 Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Pos"),
                "R9-B-M1: Pos must be active after Prompt 1"
            );
            let existing = sess.env_type_defs.len();
            assert!(existing < MAX_SESSION_ENV_TYPE_DEFS);
            for i in existing..MAX_SESSION_ENV_TYPE_DEFS {
                let name = format!("CapFill{}", i);
                let qname = format!(
                    "{}{}root.cf{}",
                    name,
                    crate::common::NOMINAL_PROVENANCE_SEP,
                    i
                );
                sess.env_type_defs.insert(
                    name.clone(),
                    PortableTypeDef::Record(PortableRecordDef {
                        name,
                        qualified_name: qname,
                        param_count: 0,
                        fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
            }
            assert_eq!(sess.env_type_defs.len(), MAX_SESSION_ENV_TYPE_DEFS);
            sess.eval_str("record Pos = { s :: String }")
                .expect("R9-B-M1 Prompt 2 shadowing Pos at env_type_defs cap must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R9-B-M1: shadowed active contract Pos must be retired even at env_type_defs cap"
            );
            assert_eq!(
                sess.env_type_defs.len(),
                MAX_SESSION_ENV_TYPE_DEFS,
                "R9-B-M1: env_type_defs must remain capped at MAX_SESSION_ENV_TYPE_DEFS"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R9-B-M1 Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel A Finding 4: 3-hop `C1 -> BoxC1 -> C2 -> C3` suspension closure on Prompt 2
        // `record Tag = { s :: String }` must suspend `C3` once `C2` is suspended by `BoxC1`
        // sealing, even when `C2` has no downstream `env_type_defs` dependents.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { n :: Int }\n\
                 type C1 = Int where (x -> (Tag { n = x }).n > 0)\n\
                 record BoxC1 = { v :: C1 }\n\
                 type C2 = Int where (x -> do\n\
                     _ = BoxC1 { v = 1 }\n\
                     x > 0\n\
                 end)\n\
                 type C3 = C2 where (x -> x > 1)",
            )
            .expect("Panel A Finding 4 Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("C1")
                    && sess.active_contracted_decls.contains_key("C2")
                    && sess.active_contracted_decls.contains_key("C3"),
                "Panel A Finding 4: C1, C2, and C3 must all be active after Prompt 1"
            );
            sess.eval_str("record Tag = { s :: String }")
                .expect("Panel A Finding 4 Prompt 2 shadowing Tag must succeed without dangling C2");
            assert!(
                !sess.active_contracted_decls.contains_key("C1")
                    && !sess.active_contracted_decls.contains_key("C2")
                    && !sess.active_contracted_decls.contains_key("C3"),
                "Panel A Finding 4: C1, C2, and C3 must all retire cleanly"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Panel A Finding 4 Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel A Finding 5: sealed inline-module `opaque type A = | Tag Int` (and struct variant
        // `opaque type B = | STag { n :: Int }`) appearing in an unreachable intersection match
        // arm must not record bogus `ctor_deps` or falsely retire `Checked`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { A, B }\n\
                     opaque type A = | Tag Int\n\
                     opaque type B = | STag { n :: Int }\n\
                 end\n\
                 use m.{ A, B }\n\
                 type Checked = Int where (x -> do\n\
                     f :: Int -> Int\n\
                     f :: String -> Int\n\
                     f = v -> match v do\n\
                         | Tag n -> n\n\
                         | STag { n } -> n\n\
                         | n -> if is-int n do n else 0 end\n\
                     end\n\
                     f x > 0\n\
                 end)",
            )
            .expect("Panel A Finding 5 Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Checked"),
                "Panel A Finding 5: sealed opaque ADT ctors in unreachable arm must not retire Checked"
            );
            assert!(
                sess.active_contracted_decls
                    .get("Checked")
                    .is_some_and(|rec| {
                        !rec.ctor_deps.contains_key("Tag") && !rec.ctor_deps.contains_key("STag")
                    }),
                "Panel A Finding 5: Checked must not record ctor_deps for sealed opaque ADT ctors"
            );
            assert_eq!(
                sess.eval_str("c :: Checked = 5\nc")
                    .expect("Panel A Finding 5 Prompt 2 must accept valid Checked value"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("c2 :: Checked = -1\nc2").is_err(),
                "Panel A Finding 5 Prompt 2 must reject invalid Checked value"
            );
        }
    }

    #[test]
    fn w12a_r10_use_imported_impls_traits_and_constrained_fns_regressions() {
        // R10-A-H1 Trigger 1A: `use std.pred.{ in-range }` (and combined trait+value
        // `use std.pred.{ Accepts, in-range }` lowered via `[TypeUse, Assign]` block)
        // imports `impl Accepts for [Int-Range, Int]` at session root scope; a contract
        // relying on that unpersisted `use`-imported impl must retire so Prompt 2 succeeds.
        for use_stmt in [
            "use std.pred.{ in-range }",
            "use std.pred.{ Accepts, in-range }",
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!(
                "{}\ntype Small = Int where (x -> x ~~ in-range 0 10)",
                use_stmt
            ))
            .expect("R10-A-H1 Trigger 1A Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Small"),
                "R10-A-H1 Trigger 1A: Small relying on use-imported std.pred impl must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H1 Trigger 1A Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H1 Trigger 1B (user module): top-level `impl` for a `use`-imported trait
        // `use m.{ T, f }` must not persist into `active_impl_decls` or poison Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f }\n\
                     trait T[a] do f :: a -> Int end\n\
                 end\n\
                 use m.{ T, f }\n\
                 impl T for Int do\n\
                     f = x -> x\n\
                 end",
            )
            .expect("R10-A-H1 Trigger 1B user-trait Prompt 1 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R10-A-H1 Trigger 1B: impl for use-imported user trait T must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H1 Trigger 1B user-trait Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H1 Trigger 1B (`std.pred.Accepts`): top-level `impl Accepts for [P, Int]`
        // after `use std.pred.{ Accepts, accepts }` must not persist into `active_impl_decls`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "use std.pred.{ Accepts, accepts }\n\
                 record P = { n :: Int }\n\
                 impl Accepts for [P, Int] do\n\
                     accepts = p x -> x == p.n\n\
                 end",
            )
            .expect("R10-A-H1 Trigger 1B Accepts Prompt 1 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R10-A-H1 Trigger 1B: impl for use-imported std.pred.Accepts must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H1 Trigger 1B Accepts Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H1 Trigger 1C (user module constrained fn with prelude trait): `use m.{ g }`
        // imports a non-replayable constrained function (even when its trait is in prelude),
        // so `g` must be marked degraded and excluded from `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { g }\n\
                     g = x -> do\n\
                         _ = to-string x\n\
                         1\n\
                     end\n\
                 end\n\
                 use m.{ g }\n\
                 type C = Int where (x -> g x > 0)",
            )
            .expect("R10-A-H1 Trigger 1C prelude-bound Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R10-A-H1 Trigger 1C: C referencing use-imported constrained fn g must retire"
            );
            assert!(
                !sess.constrained_fn_names.contains("g"),
                "R10-A-H1 Trigger 1C: non-replayable use-imported g must not enter constrained_fn_names"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H1 Trigger 1C prelude-bound Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H1 Trigger 1C (user module trait + constrained fn + `std.pred.matches`):
        // neither `use m.{ g }` nor `use std.pred.{ matches }` nor a direct wrapper over a
        // `use`-imported trait may poison persisted contracts or `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f, g }\n\
                     trait T[a] do f :: a -> Int end\n\
                     impl T for Int do f = x -> x end\n\
                     g = x -> f x\n\
                 end\n\
                 use m.{ T, f, g }\n\
                 use std.pred.{ in-range, matches }\n\
                 wrap = x -> f x\n\
                 type C1 = Int where (x -> g x > 0)\n\
                 type C2 = Int where (x -> matches (in-range 0 10) x)\n\
                 type C3 = Int where (x -> wrap x > 0)",
            )
            .expect("R10-A-H1 Trigger 1C full Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C1")
                    && !sess.active_contracted_decls.contains_key("C2")
                    && !sess.active_contracted_decls.contains_key("C3"),
                "R10-A-H1 Trigger 1C: C1, C2, and C3 must all retire cleanly"
            );
            assert!(
                !sess.constrained_fn_names.contains("g")
                    && !sess.constrained_fn_names.contains("matches")
                    && !sess.constrained_fn_names.contains("wrap"),
                "R10-A-H1 Trigger 1C: non-replayable constrained bindings must stay out of constrained_fn_names"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H1 Trigger 1C full Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r10_mut_reassign_dep_capture_regressions() {
        // R10-A-H2 Trigger 1: degraded `mut f = x -> x` reassigned via `f := (y -> y)`
        // inside a `where` predicate must record `sym_f` and retire `C`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "mut f = x -> x\n\
                 type C = Int where (n -> do\n\
                     f := (y -> y)\n\
                     n > 0\n\
                 end)",
            )
            .expect("R10-A-H2 Trigger 1 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R10-A-H2 Trigger 1: C reassigning degraded mut f must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H2 Trigger 1 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H2 Trigger 2: same-prompt `mut x = 1` reassigned via `x := n` inside `C`,
        // then shadowed by `mut x = "shadowed"`, must retire `C` cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "mut x = 1\n\
                 type C = Int where (n -> do\n\
                     x := n\n\
                     n > 0\n\
                 end)\n\
                 mut x = \"shadowed\"",
            )
            .expect("R10-A-H2 Trigger 2 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R10-A-H2 Trigger 2: C reassigning shadowed mut x must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H2 Trigger 2 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H2 Trigger 3: compound reassignment `(f, g) := (y -> y, n)` inside `C`
        // must record both `f` and `g` and retire `C`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "mut f = x -> x\n\
                 mut g = 1\n\
                 type C = Int where (n -> do\n\
                     (f, g) := (y -> y, n)\n\
                     n > 0\n\
                 end)",
            )
            .expect("R10-A-H2 Trigger 3 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R10-A-H2 Trigger 3: C with compound mut reassignment of degraded f must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H2 Trigger 3 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H2 Trigger 4: `mut x :: Pos = 1` reassigned via `x := n` inside `C`
        // captures the attached `Pos` contract dependency cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Pos = Int where (k -> k > 0)\n\
                 mut x :: Pos = 1\n\
                 type C = Int where (n -> do\n\
                     x := n\n\
                     n > 0\n\
                 end)\n\
                 type Pos = String where (s -> s != \"\")",
            )
            .expect("R10-A-H2 Trigger 4 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R10-A-H2 Trigger 4: C reassigning mut x with shadowed Pos contract must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H2 Trigger 4 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r10_wildcard_use_trait_shadow_and_mut_mod_regressions() {
        // R10-A-H3 Trigger 1: wildcard `use m.{..}` imports unexported root symbols;
        // `type Pos = Int where f` must record `f` as degraded and retire cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { f }\n\
                     f = x -> x > 0\n\
                 end\n\
                 use m.{..}\n\
                 type Pos = Int where f",
            )
            .expect("R10-A-H3 Trigger 1 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R10-A-H3 Trigger 1: Pos referencing wildcard-imported f must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H3 Trigger 1 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-A-H3 Trigger 2: earlier value `foo` shadowed by a later `Base::Trait`
        // method `foo` in the same prompt (and across prompts) must retire `Pos`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "foo = x -> x > 0\n\
                 type Pos = Int where foo\n\
                 trait T[a] do foo :: a -> Bool end",
            )
            .expect("R10-A-H3 Trigger 2 same-prompt Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R10-A-H3 Trigger 2: Pos referencing trait-shadowed foo must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H3 Trigger 2 same-prompt Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("foo = x -> x > 0")
                .expect("R10-A-H3 Trigger 2 cross-prompt Prompt 1 must succeed");
            sess.eval_str(
                "type Pos = Int where foo\n\
                 trait T[a] do foo :: a -> Bool end",
            )
            .expect("R10-A-H3 Trigger 2 cross-prompt Prompt 2 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R10-A-H3 Trigger 2 cross-prompt: Pos referencing env foo shadowed by trait must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H3 Trigger 2 cross-prompt Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-B-H2 Trigger 3A (contract): `mut m = module do @pub { id }; id = x -> x end`
        // is monomorphic (CRIT-3: `mut` bindings never register polymorphic
        // `scopes.modules` exports), so calling `m.id` at both `String` and
        // `Int` is rejected statically and `Pos` is never persisted.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            assert!(
                sess.eval_str(
                    "mut m = module do\n\
                         @pub { id }\n\
                         id = x -> x\n\
                     end\n\
                     type Pos = Int where (x -> do\n\
                         _ = m.id \"hi\"\n\
                         m.id x > 0\n\
                     end)\n\
                     m := module do\n\
                         @pub { id }\n\
                         id = x -> x + 1\n\
                     end",
                )
                .is_err(),
                "CRIT-3: polymorphic use of mut module binding `m.id` must be rejected statically"
            );
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R10-B-H2: Pos referencing mut module m must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-B-H2 contract Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-B-H2 Trigger 3B (`impl` replacing `type Pos`): `impl Check for Int`
        // calling `m.id` polymorphically on a `mut` module binding is rejected
        // statically and never persists into `active_impl_decls`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            assert!(
                sess.eval_str(
                    "trait Check[a] do chk :: a -> Bool end\n\
                     mut m = module do\n\
                         @pub { id }\n\
                         id = x -> x\n\
                     end\n\
                     impl Check for Int do\n\
                         chk = x -> do\n\
                             _ = m.id \"hi\"\n\
                             m.id x > 0\n\
                         end\n\
                     end\n\
                     m := module do\n\
                         @pub { id }\n\
                         id = x -> x + 1\n\
                     end",
                )
                .is_err(),
                "CRIT-3: impl relying on polymorphic mut module `m.id` must be rejected statically"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R10-B-H2: impl Check relying on mut module m must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-B-H2 impl Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R10-B-H2 Trigger 3C (live un-reassigned `mut m = mod ...`): `mut` modules
        // are monomorphic and never register polymorphic module exports.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            assert!(
                sess.eval_str(
                    "mut m = module do\n\
                         @pub { id }\n\
                         id = x -> x\n\
                     end\n\
                     type Pos = Int where (x -> do\n\
                         _ = m.id \"hi\"\n\
                         m.id x > 0\n\
                     end)",
                )
                .is_err(),
                "CRIT-3: polymorphic use of live mut module binding `m.id` must be rejected statically"
            );
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "R10-B-H2: Pos referencing live mut module m must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-B-H2 live mut mod Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r10_persistable_collections_singletons_and_variants_regressions() {
        // R10-A-H4 Trigger 1: concrete `xs :: List[Int] = []` persists `List[Int]` across
        // prompts so `type C` calling `to-string xs` replays cleanly on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "xs :: List[Int] = []\n\
                 type C = Int where (n -> do\n\
                     _ = to-string xs\n\
                     n > 0\n\
                 end)",
            )
            .expect("R10-A-H4 Trigger 1 Prompt 1 must succeed");
            assert!(
                sess.env_schemes.contains_key("xs"),
                "R10-A-H4 Trigger 1: concrete List[Int] scheme must persist in env_schemes"
            );
            assert!(
                sess.active_contracted_decls.contains_key("C"),
                "R10-A-H4 Trigger 1: C referencing concrete List[Int] xs must remain active"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H4 Trigger 1 Prompt 2 must succeed"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("c :: C = 5\nc")
                    .expect("R10-A-H4 Trigger 1 Prompt 3 valid C must succeed"),
                Data::Integer(5)
            );
        }

        // R10-A-H4 Trigger 2: singleton `five :: 5 = 5` persists `5` across prompts so
        // `takes-five five` inside `type C` replays cleanly on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "five :: 5 = 5\n\
                 takes-five = (n :: 5) -> n > 0\n\
                 type C = Int where (_ -> takes-five five)",
            )
            .expect("R10-A-H4 Trigger 2 Prompt 1 must succeed");
            assert!(
                sess.env_schemes.contains_key("five"),
                "R10-A-H4 Trigger 2: singleton 5 scheme must persist in env_schemes"
            );
            assert!(
                sess.active_contracted_decls.contains_key("C"),
                "R10-A-H4 Trigger 2: C referencing singleton five must remain active"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R10-A-H4 Trigger 2 Prompt 2 must succeed"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("c :: C = 5\nc")
                    .expect("R10-A-H4 Trigger 2 Prompt 3 valid C must succeed"),
                Data::Integer(5)
            );
        }

        // R10-A-H4 Trigger 3: `mut xs :: List[Int] = []` persists monomorphic `List[Int]`
        // so Prompt 2 rejects `xs := ["not-an-int"]` statically while accepting `xs := [1, 2]`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut xs :: List[Int] = []")
                .expect("R10-A-H4 Trigger 3 Prompt 1 must succeed");
            assert!(
                sess.env_schemes.contains_key("xs"),
                "R10-A-H4 Trigger 3: concrete mut List[Int] scheme must persist"
            );
            assert!(
                sess.eval_str("xs := [\"not-an-int\"]").is_err(),
                "R10-A-H4 Trigger 3: mut List[Int] must statically reject List[String] reassignment"
            );
            sess.eval_str("xs := [1, 2]")
                .expect("R10-A-H4 Trigger 3: mut List[Int] must accept List[Int] reassignment");
            assert_eq!(
                sess.eval_str("list-len xs")
                    .expect("R10-A-H4 Trigger 3: updated mut List[Int] must remain usable"),
                Data::Integer(2)
            );
        }

        // Companion invariant: unannotated `mut ys = []` still lifts its unbound-var sentinel
        // so Prompt 2 `ys := [1, 2]` continues to work cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut ys = []")
                .expect("R10-A-H4 unannotated mut empty list Prompt 1 must succeed");
            sess.eval_str("ys := [1, 2]")
                .expect("R10-A-H4 unannotated mut empty list Prompt 2 must accept [1, 2]");
            assert_eq!(
                sess.eval_str("list-len ys")
                    .expect("R10-A-H4 unannotated mut empty list Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r10_presweep_overflow_sealing_impl_suspension_and_prune_budget_regressions() {
        // R10-B-H1 Part 1: direct unit test of `pre_sweep_suspended_type_defs_with_cap`
        // when `sweep_dangling_type_defs_maps` completes without overflowing, and the
        // subsequent closure loop overflows `max_steps`. Every returned `imported_defs` and
        // `canonical_defs` entry must be fail-closed sealed/evicted and every active
        // contracted declaration must be suspended.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Tag = { n :: Int }\n\
                 type Sus = Int where (x -> (Tag { n = x }).n > 0)\n\
                 type Keep = Int where (x -> x > 0)\n\
                 record Box = { v :: Int }",
            )
            .expect("R10-B-H1 Part 1 Prompt 1 must succeed");
            let sus_qname = sess
                .active_contracted_decls
                .get("Sus")
                .expect("Sus must be active")
                .pinned_qname
                .clone();
            let keep_qname = sess
                .active_contracted_decls
                .get("Keep")
                .expect("Keep must be active")
                .pinned_qname
                .clone();
            // Add enough `dep_local_qnames` to `Keep` so `sweep_dangling_type_defs_maps`
            // finishes within `cap` (`overflowed == false`), then the closure loop exceeds `cap`.
            let keep_rec = sess
                .active_contracted_decls
                .get_mut("Keep")
                .expect("Keep record must exist");
            for i in 0..256usize {
                keep_rec
                    .dep_local_qnames
                    .insert(format!("D{}", i), (format!("D{}@root.t{}", i, i), false));
            }
            let mut susp_names: HashSet<String> = HashSet::new();
            susp_names.insert("Sus".to_string());
            let mut susp_qnames: HashSet<String> = HashSet::new();
            susp_qnames.insert(sus_qname);
            let mut changed_names: HashSet<String> = HashSet::new();
            let mut changed_qnames: HashSet<String> = HashSet::new();
            let (imported_defs, canonical_defs, pre_overflowed) = sess
                .pre_sweep_suspended_type_defs_with_cap(
                    &mut susp_names,
                    &mut susp_qnames,
                    &mut changed_names,
                    &mut changed_qnames,
                    64,
                );
            assert!(
                pre_overflowed,
                "R10-B-H1 Part 1: post-sweep closure loop must trigger pre_sweep_overflowed"
            );
            assert!(
                susp_names.contains("Keep") && susp_qnames.contains(&keep_qname),
                "R10-B-H1 Part 1: overflow must suspend every active contracted declaration"
            );
            assert!(
                imported_defs.values().all(portable_type_def_is_sealed),
                "R10-B-H1 Part 1: pre_sweep_overflowed must seal or evict all imported_defs"
            );
            assert!(
                canonical_defs.values().all(portable_type_def_is_sealed),
                "R10-B-H1 Part 1: pre_sweep_overflowed must seal or evict all canonical_defs"
            );
        }

        // R10-B-H1 + R10-A-M1 Part 2: end-to-end `eval_str` hitting `pre_sweep_overflowed`
        // via `MAX_SWEEP_STEPS` with a live `active_impl_decls` (`impl ReadBox for Box`).
        // Pre-sweep seals `Box` and suspends `active_impl_decls` so Prompt 2 succeeds cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Trigger = { n :: Int }\n\
                 type Sus = Int where (x -> (Trigger { n = x }).n > 0)\n\
                 type Heavy = Int where (x -> x > 0)\n\
                 record Box = { v :: Int }\n\
                 trait ReadBox[a] do read-box :: a -> Int end\n\
                 impl ReadBox for Box do\n\
                     read-box = b -> b.v\n\
                 end",
            )
            .expect("R10-A-M1 Part 2 Prompt 1 must succeed");
            assert!(
                !sess.active_impl_decls.is_empty(),
                "R10-A-M1 Part 2: ReadBox impl must be active after Prompt 1"
            );
            let heavy = sess
                .active_contracted_decls
                .get_mut("Heavy")
                .expect("Heavy contract must be active");
            for i in 0..(MAX_SWEEP_STEPS + 16) {
                heavy
                    .dep_local_qnames
                    .insert(format!("Z{}", i), (format!("Z{}@root.t{}", i, i), false));
            }
            assert_eq!(
                sess.eval_str("record Trigger = { s :: String }\n1 + 1")
                    .expect("R10-A-M1 Part 2 Prompt 2 must seal defs and suspend impls cleanly"),
                Data::Integer(2)
            );
        }

        // R10-A-L1 Part 3: `prune_canonical_type_defs` Phase 2 meters empty modules and
        // nested submodule pushes so large empty-module trees never bypass `MAX_SCHEME_SCAN_STEPS`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let mut root_mod = SessionModuleSchemes::default();
            for i in 0..32usize {
                let mut child = SessionModuleSchemes::default();
                for j in 0..32usize {
                    child
                        .nested
                        .insert(format!("sub_{}", j), SessionModuleSchemes::default());
                }
                root_mod.nested.insert(format!("mod_{}", i), child);
            }
            sess.env_module_schemes
                .insert("EmptyTree".to_string(), root_mod);
            sess.env_canonical_type_defs.insert(
                "Orphan@root.t999".to_string(),
                PortableTypeDef::Record(crate::compiler::interface::PortableRecordDef {
                    name: "Orphan".to_string(),
                    qualified_name: "Orphan@root.t999".to_string(),
                    param_count: 0,
                    fields: Vec::new(),
                    defaults: BTreeMap::new(),
                    is_opaque: false,
                    sealed: false,
                    contract_field_name: None,
                }),
            );
            assert!(
                sess.prune_canonical_type_defs(),
                "R10-A-L1: prune_canonical_type_defs must evict unreachable Orphan cleanly"
            );
            assert!(
                !sess.env_canonical_type_defs.contains_key("Orphan@root.t999"),
                "R10-A-L1: unreachable Orphan must be removed"
            );
        }
    }

    #[test]
    fn w12a_r11_a_c1_hoist_order_root_walk_and_non_root_do_decls_regressions() {
        // R11-A-C1 Trigger 1: `m = std.map` shadowed inside `_ = do ... end` (and inside `if`
        // condition) must update `top_syms["m"]` so Prompt 2 rejects structural `record-merge m {}`.
        for prompt1 in [
            "m = 1\n_ = do m = std.map\n() end",
            "m = 1\n_ = if (do m = std.map\ntrue end) do 1 else 2 end",
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(prompt1)
                .expect("R11-A-C1 Trigger 1 Prompt 1 must succeed");
            assert!(
                sess.eval_str("record-merge m {}").is_err(),
                "R11-A-C1 Trigger 1: Prompt 2 must reject structural record-merge on shadowed std.map"
            );
        }

        // R11-A-C1 Trigger 2: `opaque record Secret` value bound inside `_ = do ... end`
        // shadowing an earlier binding must persist opaque `Secret` identity across turns.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Secret, make }\n\
                     opaque record Secret = { v :: Int }\n\
                     make = n -> Secret { v = n }\n\
                 end\n\
                 x = 1\n\
                 _ = do x = m.make 42\n() end",
            )
            .expect("R11-A-C1 Trigger 2 Prompt 1 must succeed");
            assert!(
                sess.eval_str("x.v").is_err(),
                "R11-A-C1 Trigger 2: Prompt 2 must reject field projection on opaque Secret"
            );
        }

        // R11-A-C1 Trigger 3: function shadowed inside `_ = do ... end` must extract the final
        // hoisted symbol's scheme, and `f = do f = ...; ... end` must honor RHS-before-LHS order.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "f = x -> x + 1\n\
                 _ = do f = x -> x ~ \"_\"\n() end",
            )
            .expect("R11-A-C1 Trigger 3 Prompt 1 must succeed");
            assert!(
                sess.eval_str("f 1").is_err(),
                "R11-A-C1 Trigger 3: Prompt 2 must reject Int arg to shadowed String -> String fn"
            );
            assert_eq!(
                sess.eval_str("f \"hi\"")
                    .expect("R11-A-C1 Trigger 3: Prompt 2 must accept String arg"),
                Data::string("hi_")
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("f = do f = x -> x ~ \"_\"\nx -> x + 1 end")
                .expect("R11-A-C1 Trigger 3 RHS-before-LHS Prompt 1 must succeed");
            assert_eq!(
                sess.eval_str("f 41")
                    .expect("R11-A-C1 Trigger 3 RHS-before-LHS Prompt 2 must accept Int"),
                Data::Integer(42)
            );
            assert!(
                sess.eval_str("f \"bad\"").is_err(),
                "R11-A-C1 Trigger 3 RHS-before-LHS Prompt 2 must reject String"
            );
        }

        // R11-A-C1 Trigger 4a: leaked `trait` inside `_ = do ... end` must not allow dependent
        // `impl`, contract, or constrained fn to persist and poison Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "_ = do\n\
                     trait T[a] do g :: a -> Int end\n\
                     ()\n\
                 end\n\
                 impl T for Int do g = x -> x end\n\
                 type C = Int where (x -> g x > 0)\n\
                 wrap = x -> g x",
            )
            .expect("R11-A-C1 Trigger 4a Prompt 1 must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R11-A-C1 Trigger 4a: impl for leaked trait T must not persist"
            );
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-C1 Trigger 4a: contract relying on leaked trait T must retire"
            );
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-C1 Trigger 4a: constrained fn relying on leaked trait T must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-C1 Trigger 4a Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-C1 Trigger 4b: leaked `impl` inside `_ = do ... end` must taint dependent
        // contracts and constrained fns so Prompt 2 succeeds cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait T[a] do g :: a -> Int end\n\
                 _ = do\n\
                     impl T for Int do g = x -> x end\n\
                     ()\n\
                 end\n\
                 type C = Int where (x -> g x > 0)\n\
                 wrap = x -> do _ = to-string x\ng 1 end",
            )
            .expect("R11-A-C1 Trigger 4b Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-C1 Trigger 4b: contract relying on leaked impl must retire"
            );
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-C1 Trigger 4b: constrained fn relying on leaked impl must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-C1 Trigger 4b Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-C1 Trigger 4c: leaked `type` / `record` / ADT / `use` type inside `_ = do ... end`
        // must taint active capture frames and clear stale bindings so Prompt 2 succeeds cleanly.
        for prompt1 in [
            "_ = do\n    type Local = Int\n    ()\nend\ntype C = Int where (x -> (x :: Local) > 0)",
            "_ = do\n    record Local = { n :: Int }\n    ()\nend\ntype C = Int where (x -> (Local { n = x }).n > 0)",
            "_ = do\n    type Local = | LTag Int\n    ()\nend\ntype C = Int where (x -> match LTag x do | LTag n -> n > 0 end)",
            "m = module do\n    @pub { Boxed }\n    record Boxed = { n :: Int }\nend\n_ = do\n    use m.{ Boxed }\n    ()\nend\ntype C = Int where (x -> (Boxed { n = x }).n > 0)",
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(prompt1)
                .expect("R11-A-C1 Trigger 4c Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-C1 Trigger 4c: contract relying on leaked type must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-C1 Trigger 4c Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-C1 Trigger 4d: leaked variable inside `_ = do ... end` must enter
        // `session_root_syms` and `degraded_top_syms` so dependent contracts and constrained fns
        // retire cleanly before Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "_ = do\n\
                     v = 1\n\
                     ()\n\
                 end\n\
                 type C = Int where (x -> x > v)\n\
                 wrap = x -> do _ = to-string x\nv + 1 end",
            )
            .expect("R11-A-C1 Trigger 4d Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-C1 Trigger 4d: contract referencing leaked variable v must retire"
            );
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-C1 Trigger 4d: constrained fn referencing leaked variable v must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-C1 Trigger 4d Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn w12a_r11_a_h1_and_panel_b_f1_f2_unpersisted_trait_and_taint_regressions() {
        // R11-A-H1: nested `impl T for Int` inside a contract `where` predicate and inside a
        // top-level `impl` body referencing a `use`-imported trait must retire cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f }\n\
                     trait T[a] do f :: a -> Int end\n\
                 end\n\
                 use m.{ T, f }\n\
                 type C = Int where ((x :: Int) -> do\n\
                     impl T for Int do f = n -> n end\n\
                     f x > 0\n\
                 end)\n\
                 record Box = { v :: Int }\n\
                 trait CheckBox[a] do check-box :: a -> Int end\n\
                 impl CheckBox for Box do\n\
                     check-box = b -> do\n\
                         impl T for Int do f = n -> n end\n\
                         f b.v\n\
                     end\n\
                 end",
            )
            .expect("R11-A-H1 nested impl T Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-H1: contract with nested impl of use-imported T must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R11-A-H1: top-level impl with nested impl of use-imported T must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H1 nested impl T Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-H1: nested `impl Accepts for [P, Int]` inside contract `where` predicate and
        // top-level `impl` body after `use std.pred.{ Accepts, accepts }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "use std.pred.{ Accepts, accepts }\n\
                 record P = { n :: Int }\n\
                 type C = Int where ((x :: Int) -> do\n\
                     impl Accepts for [P, Int] do accepts = p v -> v == p.n end\n\
                     x ~~ P { n = x }\n\
                 end)\n\
                 record Box = { v :: Int }\n\
                 trait CheckBox[a] do check-box :: a -> Bool end\n\
                 impl CheckBox for Box do\n\
                     check-box = b -> do\n\
                         impl Accepts for [P, Int] do accepts = p v -> v == p.n end\n\
                         b.v ~~ P { n = b.v }\n\
                     end\n\
                 end",
            )
            .expect("R11-A-H1 nested impl Accepts Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-H1: contract with nested impl Accepts must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R11-A-H1: top-level impl with nested impl Accepts must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H1 nested impl Accepts Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-H1: `TypeExpr::Constrained` (`g :: T[a] => a -> Int`) and aliased
        // `PortableTypeExpr::Constrained` (`type Alias = T[a] => a -> Int`) inside contract
        // `where` predicates and top-level `impl` bodies must retire cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f }\n\
                     trait T[a] do f :: a -> Int end\n\
                 end\n\
                 use m.{ T, f }\n\
                 type Alias = T[a] => a -> Int\n\
                 type C1 = Int where (x -> do\n\
                     g :: T[a] => a -> Int = y -> 1\n\
                     x > 0\n\
                 end)\n\
                 type C2 = Int where (x -> do\n\
                     h = (g :: Alias) -> 1\n\
                     x > 0\n\
                 end)\n\
                 record Box = { v :: Int }\n\
                 trait CheckBox[a] do check-box :: a -> Int end\n\
                 impl CheckBox for Box do\n\
                     check-box = b -> do\n\
                         g :: T[a] => a -> Int = y -> 1\n\
                         b.v\n\
                     end\n\
                 end\n\
                 record Box2 = { v :: Int }\n\
                 impl CheckBox for Box2 do\n\
                     check-box = b -> do\n\
                         h = (g :: Alias) -> 1\n\
                         b.v\n\
                     end\n\
                 end",
            )
            .expect("R11-A-H1 constrained type expr Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C1")
                    && !sess.active_contracted_decls.contains_key("C2"),
                "R11-A-H1: contracts mentioning unpersisted constrained trait annotations must retire"
            );
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "R11-A-H1: impls mentioning unpersisted constrained trait annotations must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H1 constrained type expr Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel B Finding 1: smartmatch abstraction `f = p -> v -> v ~~ p` powered solely by
        // `use std.pred.{ in-range }` inside a contract `where` predicate (even without calling
        // `in-range`) must taint the contract so Prompt 2 succeeds cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.pred.{ in-range }\n\
                 type C = Int where (x -> do\n\
                     f = p -> v -> v ~~ p\n\
                     f (in-range 0 10) x\n\
                 end)\n\
                 type C2 = Int where (x -> do\n\
                     f = p -> v -> v ~~ p\n\
                     x > 0\n\
                 end)",
            )
            .expect("Panel B Finding 1 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C")
                    && !sess.active_contracted_decls.contains_key("C2"),
                "Panel B Finding 1: contracts using smartmatch abstraction over use-imported Accepts must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Panel B Finding 1 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // Panel B Finding 2 / R11-A-H2 #1: binding-time constrained taint catches
        // `use m.{ T, f }; wrap = x -> f x; trait T[a] do g :: a -> String end` even though
        // a later `trait T` overwrites `trait_defs["T"]`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f }\n\
                     trait T[a] do f :: a -> Int end\n\
                 end\n\
                 use m.{ T, f }\n\
                 wrap = x -> f x\n\
                 trait T[a] do g :: a -> String end",
            )
            .expect("Panel B Finding 2 Prompt 1 must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "Panel B Finding 2: wrap tainted by use-imported trait T before shadow must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Panel B Finding 2 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // Companion positive check: local `trait T` declared inside a contract `where` predicate
        // shadowing an outer `use`-imported `T` stays scoped cleanly and persists across turns.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, f }\n\
                     trait T[a] do f :: a -> Int end\n\
                 end\n\
                 use m.{ T, f }\n\
                 type LocalOk = Int where ((x :: Int) -> do\n\
                     trait T[a] do local-f :: a -> Int end\n\
                     impl T for Int do local-f = n -> n end\n\
                     local-f x > 0\n\
                 end)",
            )
            .expect("local shadow trait inside contract Prompt 1 must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("LocalOk"),
                "local trait shadowing outer use-imported trait inside predicate must still persist"
            );
            assert_eq!(
                sess.eval_str("v :: LocalOk = 5\nv")
                    .expect("local shadow trait contract must accept valid value on Prompt 2"),
                Data::Integer(5)
            );
            assert!(
                sess.eval_str("v2 :: LocalOk = -1\nv2").is_err(),
                "local shadow trait contract must reject invalid value on Prompt 2"
            );
        }
    }

    #[test]
    fn w12a_r11_a_h2_and_panel_b_f3_hist_boundary_and_constrained_fn_deps_regressions() {
        // Panel B Finding 3 / R11-A-H2 #2: current-prompt constrained fn shadowed by
        // `new_trait_names` (`trait U[a] do f :: a -> Int end; f = x -> ...`) must enter
        // `degraded_top_syms` rather than being misclassified as a historical constrained fn.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait U[a] do f :: a -> Int end\n\
                 f = x -> do _ = to-string x\n1 end\n\
                 type C = Int where (x -> f x > 0)",
            )
            .expect("R11-A-H2 #2 Prompt 1 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "R11-A-H2 #2: contract referencing unexported current-prompt constrained f must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H2 #2 Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-H2 #3 Trigger A: `use m.{ g }; wrap = x -> g x` (constrained fn wrapping a
        // non-replayable `use`-imported constrained fn) must not persist into `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { g }\n\
                     g = x -> to-string x\n\
                 end\n\
                 use m.{ g }\n\
                 wrap = x -> g x",
            )
            .expect("R11-A-H2 #3 Trigger A Prompt 1 must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-H2 #3 Trigger A: wrap calling use-imported constrained g must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H2 #3 Trigger A Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-H2 #3 Trigger B: `use std.pred.{ in-range }; wrap = x -> do _ = to-string x; 5 ~~ in-range 0 10 end`
        // relying on a `use`-imported impl must not persist into `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.pred.{ in-range }\n\
                 wrap = x -> do _ = to-string x\n5 ~~ in-range 0 10 end",
            )
            .expect("R11-A-H2 #3 Trigger B Prompt 1 must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-H2 #3 Trigger B: wrap relying on use-imported std.pred impl must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H2 #3 Trigger B Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // R11-A-H2 #3 Trigger C: `helper = x -> x + 1; wrap = x -> do _ = to-string x; helper 1 end; helper = "str"`
        // must detect the shadowed `helper` reference and keep `wrap` out of `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "helper = x -> x + 1\n\
                 wrap = x -> do _ = to-string x\nhelper 1 end\n\
                 helper = \"str\"",
            )
            .expect("R11-A-H2 #3 Trigger C Prompt 1 must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap"),
                "R11-A-H2 #3 Trigger C: wrap referencing shadowed helper must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("R11-A-H2 #3 Trigger C Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // Cross-prompt suspension and retirement of active constrained fns (and transitive
        // constrained callers) when a referenced local record type is shadowed on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Box = { v :: Int }\n\
                 wrap = x -> do _ = to-string x\n(Box { v = 1 }).v end\n\
                 wrap2 = x -> wrap x",
            )
            .expect("cross-prompt constrained fn Prompt 1 must succeed");
            assert!(
                sess.constrained_fn_names.contains("wrap")
                    && sess.constrained_fn_names.contains("wrap2")
                    && sess.active_constrained_fns.contains_key("wrap")
                    && sess.active_constrained_fns.contains_key("wrap2"),
                "wrap and wrap2 must be tracked as active constrained fns after Prompt 1"
            );
            assert_eq!(
                sess.eval_str("record Box = { s :: String }\n1 + 1")
                    .expect("Prompt 2 shadowing Box must suspend wrap and wrap2 cleanly"),
                Data::Integer(2)
            );
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.constrained_fn_names.contains("wrap2")
                    && !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap2"),
                "wrap and wrap2 must retire after Box is shadowed"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 after constrained fn retirement must succeed"),
                Data::Integer(2)
            );
        }

        // Rebinding a persisted constrained fn name to a non-constrained value must clear
        // `constrained_fn_names` and `active_constrained_fns` and commit the new value.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("wrap = x -> to-string x")
                .expect("constrained fn rebind Prompt 1 must succeed");
            assert!(
                sess.constrained_fn_names.contains("wrap")
                    && sess.active_constrained_fns.contains_key("wrap"),
                "wrap must be active after Prompt 1"
            );
            sess.eval_str("wrap = 42")
                .expect("rebinding wrap to Int on Prompt 2 must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap"),
                "rebinding wrap to Int must clear constrained_fn_names and active_constrained_fns"
            );
            assert_eq!(
                sess.eval_str("wrap + 1")
                    .expect("Prompt 3 must observe rebound Int value of wrap"),
                Data::Integer(43)
            );
        }
    }

    #[test]
    fn w12a_r11_panel_b_f5_f6_and_r11_a_l1_low_regressions() {
        // Panel B Finding 5: when `pre_sweep_overflowed` triggers, `eval_tokens_inner` must merge
        // `extracted_schemes.ctor_owners` into `self.env_ctor_owners` instead of wiping surviving
        // unsealed ADT constructor owners wholesale.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "record Trigger = { n :: Int }\n\
                 type Sus = Int where (x -> (Trigger { n = x }).n > 0)\n\
                 record WrapSus = { v :: Sus }\n\
                 type Sus2 = Int where (x -> do _ = (w :: WrapSus) -> 1\nx > 0 end)\n\
                 type Heavy = Int where (x -> x > 0)\n\
                 type Survive = | KeepVal Int",
            )
            .expect("Panel B Finding 5 Prompt 1 must succeed");
            assert!(
                sess.env_ctor_owners.contains_key("KeepVal"),
                "Panel B Finding 5: KeepVal must be tracked in env_ctor_owners after Prompt 1"
            );
            let heavy = sess
                .active_contracted_decls
                .get_mut("Heavy")
                .expect("Heavy contract must be active");
            // Half-budget fake deps make `pre_sweep`'s two closure iterations exceed
            // `MAX_SWEEP_STEPS` (`pre_sweep_overflowed == true`), while `reconcile` retires
            // `Heavy` on Pass 1 within budget so `Survive` stays unsealed.
            for i in 0..(MAX_SWEEP_STEPS / 2 + 500) {
                heavy
                    .dep_local_qnames
                    .insert(format!("Z{}", i), (format!("Z{}@root.t{}", i, i), false));
            }
            {
                let sus_qname = sess
                    .active_contracted_decls
                    .get("Sus")
                    .expect("Sus contract must be active")
                    .pinned_qname
                    .clone();
                let mut sus_names = HashSet::from(["Sus".to_string()]);
                let mut sus_qnames = HashSet::from([sus_qname]);
                let mut changed_names = HashSet::new();
                let mut changed_qnames = HashSet::new();
                let (_, _, overflowed) = sess.pre_sweep_suspended_type_defs_with_cap(
                    &mut sus_names,
                    &mut sus_qnames,
                    &mut changed_names,
                    &mut changed_qnames,
                    MAX_SWEEP_STEPS,
                );
                assert!(
                    overflowed,
                    "Panel B Finding 5 setup must trigger pre_sweep_overflowed == true"
                );
            }
            assert_eq!(
                sess.eval_str("record Trigger = { s :: String }\n1 + 1")
                    .expect("Panel B Finding 5 Prompt 2 must succeed under pre_sweep_overflowed"),
                Data::Integer(2)
            );
            assert!(
                sess.env_ctor_owners.contains_key("KeepVal"),
                "Panel B Finding 5: surviving unsealed ADT KeepVal must remain in env_ctor_owners"
            );
            assert_eq!(
                sess.eval_str("match KeepVal 7 do | KeepVal n -> n end")
                    .expect("Panel B Finding 5 Prompt 3 must still construct and match KeepVal"),
                Data::Integer(7)
            );
        }

        // Panel B Finding 6: `mut m :: Map[Int, _] = {}` must NOT enter
        // `unbound_var_only_fallbacks` and must reject `m := { "bad" 1 }` on Prompt 2;
        // similarly `mut xs :: List[List[_]] = []` must reject `xs := [1]`, while bare
        // `mut m2 = {}` still lifts its sentinel and accepts `m2 := { "ok" 1 }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut m :: Map[Int, _] = {}")
                .expect("Panel B Finding 6 Prompt 1 must succeed");
            assert!(
                sess.eval_str("m := { \"bad\" 1 }").is_err(),
                "Panel B Finding 6: mut Map[Int, _] must reject Map[String, Int] reassignment on Prompt 2"
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut xs :: List[List[_]] = []")
                .expect("Panel B Finding 6 nested List Prompt 1 must succeed");
            assert!(
                sess.eval_str("xs := [1]").is_err(),
                "Panel B Finding 6: mut List[List[_]] must reject List[Int] reassignment on Prompt 2"
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("mut m2 = {}")
                .expect("Panel B Finding 6 bare empty map Prompt 1 must succeed");
            sess.eval_str("m2 := { \"ok\" 1 }")
                .expect("Panel B Finding 6 bare empty map Prompt 2 must accept { \"ok\" 1 }");
            assert_eq!(
                sess.eval_str("match map-get \"ok\" m2 do | Some v -> v | None -> 0 end")
                    .expect("Panel B Finding 6 bare empty map Prompt 3 must succeed"),
                Data::Integer(1)
            );
        }

        // R11-A-L1: `prune_canonical_type_defs` encountering a deep (`depth > 32`) module branch
        // must `continue` scanning remaining sibling modules instead of breaking early and
        // evicting reachable canonical type definitions.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let mut deep = SessionModuleSchemes::default();
            for _ in 0..35usize {
                let mut parent = SessionModuleSchemes::default();
                parent.nested.insert("sub".to_string(), deep);
                deep = parent;
            }
            let mut sibling = SessionModuleSchemes::default();
            sibling.schemes.insert(
                "val".to_string(),
                Scheme::mono(Ty::Named("KeepSibling@root.t77".to_string(), Vec::new())),
            );
            sess.env_module_schemes.insert("AModDeep".to_string(), deep);
            sess.env_module_schemes
                .insert("ZModSibling".to_string(), sibling);
            sess.env_canonical_type_defs.insert(
                "KeepSibling@root.t77".to_string(),
                PortableTypeDef::Record(crate::compiler::interface::PortableRecordDef {
                    name: "KeepSibling".to_string(),
                    qualified_name: "KeepSibling@root.t77".to_string(),
                    param_count: 0,
                    fields: Vec::new(),
                    defaults: BTreeMap::new(),
                    is_opaque: false,
                    sealed: false,
                    contract_field_name: None,
                }),
            );
            sess.env_canonical_type_defs.insert(
                "DropOrphan@root.t88".to_string(),
                PortableTypeDef::Record(crate::compiler::interface::PortableRecordDef {
                    name: "DropOrphan".to_string(),
                    qualified_name: "DropOrphan@root.t88".to_string(),
                    param_count: 0,
                    fields: Vec::new(),
                    defaults: BTreeMap::new(),
                    is_opaque: false,
                    sealed: false,
                    contract_field_name: None,
                }),
            );
            assert!(
                sess.prune_canonical_type_defs(),
                "R11-A-L1: prune_canonical_type_defs must evict unreachable DropOrphan"
            );
            assert!(
                sess.env_canonical_type_defs
                    .contains_key("KeepSibling@root.t77"),
                "R11-A-L1: deep sibling branch must not abort scanning ZModSibling canonical refs"
            );
            assert!(
                !sess
                    .env_canonical_type_defs
                    .contains_key("DropOrphan@root.t88"),
                "R11-A-L1: DropOrphan must still be evicted"
            );
        }
    }

    #[test]
    fn session_constrained_fn_ordinal_skips_shadowed_earlier_assignments() {
        // 1. Type shadowed between earlier and winning constrained fn assignments.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Local = Int\n\
                 f = x -> (to-string x, 1 :: Local)\n\
                 type Local = String\n\
                 f = x -> (to-string x, \"ok\" :: Local)",
            )
            .expect("Prompt 1 with shadowed Local and f must succeed");
            assert_eq!(
                sess.eval_str("f 1")
                    .expect("Prompt 2 must replay only the winning second f"),
                Data::tuple(vec![Data::string("1"), Data::string("ok")])
            );
        }

        // 2. Non-direct leaked binding referenced only by shadowed earlier assignment.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "_ = do\n\
                     leaked = 1\n\
                     ()\n\
                 end\n\
                 wrap = leaked\n\
                 wrap = x -> to-string x",
            )
            .expect("Prompt 1 with shadowed wrap referencing leaked binding must succeed");
            assert_eq!(
                sess.eval_str("wrap 42")
                    .expect("Prompt 2 must not replay shadowed wrap = leaked"),
                Data::string("42")
            );
        }

        // 3. Side effect in shadowed earlier assignment must not replay on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "mut n = 0\n\
                 wrap = do\n\
                     n := n + 1\n\
                     1\n\
                 end\n\
                 wrap = x -> to-string x",
            )
            .expect("Prompt 1 with side-effecting shadowed wrap must succeed");
            assert_eq!(
                sess.eval_str("n")
                    .expect("Prompt 2 reading n must succeed without replaying side effect"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("(wrap 42, n)")
                    .expect("Prompt 3 calling wrap must keep n at 1"),
                Data::tuple(vec![Data::string("42"), Data::Integer(1)])
            );
        }

        // 4. Unpersisted use-imported helper referenced only by shadowed earlier f.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, foo }\n\
                     type T = Int\n\
                     foo = x -> (to-string x, 1 :: T)\n\
                 end\n\
                 use m.{ T, foo }\n\
                 f = x -> foo x\n\
                 f = x -> to-string x",
            )
            .expect("Prompt 1 with use-imported helper in shadowed f must succeed");
            assert_eq!(
                sess.eval_str("f 1")
                    .expect("Prompt 2 must replay only the winning f"),
                Data::string("1")
            );
        }
    }

    #[test]
    fn session_overflowed_accepts_impl_and_shadowed_accepts_trait_do_not_poison() {
        // 1. Overflowed direct-root `impl Accepts` must enter session_use_impl_indices so
        //    subsequent contract checking does not mistake it for a persisted impl.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "use std.pred.{ Accepts }\n\
                 record Tag = { n :: Int }\n\
                 impl Accepts for [Tag, Int] do accepts = t v -> t.n == v end\n\
                 type C = Int where (x -> do\n\
                     g = p -> v -> v ~~ p\n\
                     x > 0\n\
                 end)\n\
                 type C2 = Int where (x -> do\n\
                     g = p -> v -> v ~~ p\n\
                     g (Tag { n = 1 }) x\n\
                 end)",
            )
            .expect("Prompt 1 with unpersisted std.pred.Accepts impl and contract must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C")
                    && !sess.active_contracted_decls.contains_key("C2")
                    && sess.active_impl_decls.len() == base_impls,
                "contracts and overflowed impl relying on unpersisted Accepts must retire cleanly"
            );
            assert_eq!(
                sess.eval_str("1")
                    .expect("Prompt 2 must succeed cleanly without session poisoning"),
                Data::Integer(1)
            );
        }

        // 2. Constrained-fn variant relying on unpersisted `use std.pred.{ Accepts }` and overflowed impl.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.pred.{ Accepts }\n\
                 record Tag = { n :: Int }\n\
                 impl Accepts for [Tag, Int] do accepts = t v -> t.n == v end\n\
                 wrap = p -> v -> v ~~ p",
            )
            .expect("Prompt 1 constrained-fn variant must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn relying on unpersisted Accepts must not persist"
            );
            assert_eq!(
                sess.eval_str("1")
                    .expect("Prompt 2 after constrained-fn variant must succeed"),
                Data::Integer(1)
            );
        }

        // 3. Pure persisted `trait Accepts` shadowed by unpersisted `use std.pred.{ Accepts }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait Accepts[p, v] = do accepts :: p -> v -> Bool end\n\
                 record Tag = { n :: Int }\n\
                 impl Accepts for [Tag, Int] do accepts = t v -> t.n == v end\n\
                 use std.pred.{ Accepts }\n\
                 type C = Int where (x -> do\n\
                     g = p -> v -> v ~~ p\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 pure trait Accepts shadowed by std.pred.Accepts must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "contract elaborated under shadowed unpersisted std.pred.Accepts must retire"
            );
            assert_eq!(
                sess.eval_str("1")
                    .expect("Prompt 2 after shadowed pure Accepts must succeed"),
                Data::Integer(1)
            );
        }

        // 4. Module-imported `impl Accepts` without `trait Accepts` in scope (`None` branch).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { Tag, dummy }\n\
                     use std.pred.{ Accepts }\n\
                     record Tag = { n :: Int }\n\
                     impl Accepts for [Tag, Int] do accepts = t v -> t.n == v end\n\
                     dummy = 1\n\
                 end\n\
                 use m.{ Tag, dummy }\n\
                 type C = Int where (x -> do\n\
                     g = p -> v -> v ~~ p\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 with use-imported Accepts impl without Accepts trait must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "contract relying only on unpersisted use-imported Accepts impl must retire"
            );
            assert_eq!(
                sess.eval_str("1")
                    .expect("Prompt 2 after use-imported Accepts impl must succeed"),
                Data::Integer(1)
            );
        }
    }

    #[test]
    fn session_non_direct_root_assign_and_effect_alias_in_constrained_fn_overflow() {
        // 1. Non-direct root `x = 999` inside non-expansive `do ... end` RHS of constrained fn
        //    must not persist and poison `mut x = 1` on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = do\n\
                     x = 999\n\
                     y -> to-string y\n\
                 end",
            )
            .expect("Prompt 1 with non-direct root assign in wrap must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap"),
                "wrap containing non-direct root assign must not persist"
            );
            sess.eval_str("mut x = 1")
                .expect("Prompt 2 declaring mut x = 1 must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2. Non-direct root `x = 999` must not shadow Prompt 2's `x = "hello"` on Prompt 3.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = do\n\
                     x = 999\n\
                     y -> to-string y\n\
                 end",
            )
            .expect("Prompt 1 must succeed");
            sess.eval_str("x = \"hello\"")
                .expect("Prompt 2 binding x = hello must succeed");
            assert_eq!(
                sess.eval_str("x ~ \"_\"")
                    .expect("Prompt 3 using x as String must succeed"),
                Data::string("hello_")
            );
        }

        // 3. Non-direct root `effect MyEff = (Condition)` inside constrained fn RHS must overflow.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = do\n\
                     effect MyEff = (Condition)\n\
                     y -> to-string y\n\
                 end",
            )
            .expect("Prompt 1 with non-direct root effect alias in wrap must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap"),
                "wrap containing non-direct root effect alias must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 4. Non-direct root `use m.{ T }` inside constrained fn RHS must overflow.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T }\n\
                     record T = { n :: Int }\n\
                 end\n\
                 wrap = do\n\
                     use m.{ T }\n\
                     y -> to-string y\n\
                 end",
            )
            .expect("Prompt 1 with non-direct root use inside wrap must succeed");
            assert!(
                !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.env_type_defs.contains_key("T"),
                "wrap containing non-direct root use must not persist wrap or T"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 5. Positive test: local binding inside lambda body IS scoped and persists polymorphically.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = x -> do\n\
                     local = 999\n\
                     to-string x\n\
                 end",
            )
            .expect("Prompt 1 with lambda-local binding must succeed");
            assert!(
                sess.constrained_fn_names.contains("wrap")
                    && sess.active_constrained_fns.contains_key("wrap"),
                "wrap with lambda-local binding must persist"
            );
            assert_eq!(
                sess.eval_str("(wrap 42, wrap \"ok\")")
                    .expect("Prompt 2 polymorphic calls to wrap must succeed"),
                Data::tuple(vec![Data::string("42"), Data::string("ok")])
            );
        }
    }

    #[test]
    fn session_dep_value_names_suspend_and_retire_across_rebinds_and_shadowing() {
        // 1. Constrained fn depending on constrained fn rebound to Int.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap1 = x -> to-string x\n\
                 wrap2 = x -> wrap1 x",
            )
            .expect("Prompt 1 must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap1")
                    && sess.active_constrained_fns.contains_key("wrap2"),
                "both wrap1 and wrap2 must persist after Prompt 1"
            );
            sess.eval_str("wrap1 = 42")
                .expect("Prompt 2 rebinding wrap1 to 42 must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap1")
                    && !sess.active_constrained_fns.contains_key("wrap2")
                    && !sess.constrained_fn_names.contains("wrap2"),
                "rebinding wrap1 must retire dependent wrap2"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // 2. Constrained fn depending on constrained fn rebound to incompatible lambda.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap1 = x -> to-string x\n\
                 wrap2 = x -> (wrap1 x) ~ \"_\"",
            )
            .expect("Prompt 1 must succeed");
            sess.eval_str("wrap1 = x -> x + 1")
                .expect("Prompt 2 rebinding wrap1 to Int -> Int must suspend wrap2 and succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap2")
                    && !sess.constrained_fn_names.contains("wrap2"),
                "rebinding wrap1 to incompatible lambda must retire wrap2"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // 3. Constrained fn, contract, and impl depending on regular outer helper rebound to String.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "helper = x -> x + 1\n\
                 record Boxed = { n :: Int }\n\
                 type Pos = Int where (x -> helper x > 0)\n\
                 impl To-String for Boxed do to-string = b -> to-string (helper b.n) end\n\
                 wrap = x -> do\n\
                     _ = to-string x\n\
                     helper 1\n\
                 end",
            )
            .expect("Prompt 1 with helper deps must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap")
                    && sess.active_contracted_decls.contains_key("Pos")
                    && sess.active_impl_decls.len() > base_impls,
                "wrap, Pos, and impl must persist after Prompt 1"
            );
            sess.eval_str("helper = \"str\"")
                .expect("Prompt 2 rebinding helper to String must suspend and succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_contracted_decls.contains_key("Pos")
                    && sess.active_impl_decls.len() == base_impls,
                "rebinding helper must retire wrap, Pos, and Boxed impl"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // 4. Same-prompt later shadowing of helper captured by constrained fn, contract, and impl.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "helper = x -> x + 1\n\
                 record Boxed = { n :: Int }\n\
                 type Pos = Int where (x -> helper x > 0)\n\
                 impl To-String for Boxed do to-string = b -> to-string (helper b.n) end\n\
                 wrap = x -> do\n\
                     _ = to-string x\n\
                     helper 1\n\
                 end\n\
                 helper = \"str\"",
            )
            .expect("Prompt 1 with same-prompt helper shadowing must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_contracted_decls.contains_key("Pos")
                    && sess.active_impl_decls.len() == base_impls,
                "same-prompt shadowed helper must prevent persistence of wrap, Pos, and Boxed impl"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 5. Prelude trait method shadowing (`to-string = 42`) and prelude value shadowing (`map = 42`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("wrap = x -> to-string x")
                .expect("Prompt 1 must succeed");
            sess.eval_str("to-string = 42")
                .expect("Prompt 2 shadowing to-string must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "shadowing to-string must retire wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = x -> do\n\
                     _ = to-string x\n\
                     map (y -> y + 1) [1]\n\
                 end",
            )
            .expect("Prompt 1 using prelude map must succeed");
            sess.eval_str("map = 42")
                .expect("Prompt 2 shadowing prelude map must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "shadowing prelude map must retire wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }

        // 6. Positive mut test: `n := 2` preserves wrap, then rebinding `n = "str"` retires wrap.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "mut n = 1\n\
                 wrap = x -> do\n\
                     _ = to-string x\n\
                     n\n\
                 end",
            )
            .expect("Prompt 1 with mut n and wrap must succeed");
            sess.eval_str("n := 2")
                .expect("Prompt 2 mutating n via := must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "pure := mutation must not retire wrap"
            );
            assert_eq!(
                sess.eval_str("wrap \"ok\"")
                    .expect("Prompt 3 calling wrap after := must succeed"),
                Data::Integer(2)
            );
            sess.eval_str("mut n = \"str\"")
                .expect("Prompt 4 rebinding mut n to String must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "rebinding mut n to String must retire wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 5 must succeed"),
                Data::Integer(2)
            );
        }

        // 7. Non-direct root rebind `do helper = "str" end` on Prompt 2 retires dependent decls.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "helper = x -> x + 1\n\
                 record Boxed = { n :: Int }\n\
                 type Pos = Int where (x -> helper x > 0)\n\
                 impl To-String for Boxed do to-string = b -> to-string (helper b.n) end\n\
                 wrap = x -> do\n\
                     _ = to-string x\n\
                     helper 1\n\
                 end",
            )
            .expect("Prompt 1 must succeed");
            sess.eval_str(
                "_ = do\n\
                     helper = \"str\"\n\
                     ()\n\
                 end",
            )
            .expect("Prompt 2 non-direct root rebind of helper must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap")
                    && !sess.active_contracted_decls.contains_key("Pos")
                    && sess.active_impl_decls.len() == base_impls,
                "non-direct root rebind of helper must retire wrap, Pos, and Boxed impl"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 3 must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_outer_effect_alias_references_are_tainted_scope_accurately() {
        // 1. Contract referencing unpersisted outer `effect MyEff = (Condition)`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 type C = Int where (x -> do\n\
                     f :: (Int -> Int can MyEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 contract referencing outer effect alias must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "contract referencing outer effect alias must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 2. Constrained fn referencing unpersisted outer `effect MyEff = (Condition)`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 wrap = x -> do\n\
                     f :: (Int -> Int can MyEff) = y -> y\n\
                     to-string x\n\
                 end",
            )
            .expect("Prompt 1 constrained fn referencing outer effect alias must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "constrained fn referencing outer effect alias must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 3. Impl referencing unpersisted outer `effect MyEff = (Condition)`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let base_impls = sess.active_impl_decls.len();
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 record Boxed = { n :: Int }\n\
                 impl To-String for Boxed do\n\
                     to-string = b -> do\n\
                         f :: (Int -> Int can MyEff) = y -> y\n\
                         to-string b.n\n\
                     end\n\
                 end",
            )
            .expect("Prompt 1 impl referencing outer effect alias must succeed");
            assert_eq!(
                sess.active_impl_decls.len(),
                base_impls,
                "impl referencing outer effect alias must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }

        // 4. Inner-scope shadow exits before `can MyEff`: must NOT fool local-alias tracking.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 type C = Int where (x -> do\n\
                     _ = (_ -> do\n\
                         effect MyEff = (Warning)\n\
                         ()\n\
                     end) ()\n\
                     f :: (Int -> Int can MyEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 inner-lambda shadow before outer effect alias ref must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "inner-lambda shadow must unwind on scope exit so outer MyEff reference retires C"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 type C = Int where (x -> do\n\
                     _ = if true do\n\
                         effect MyEff = (Warning)\n\
                         ()\n\
                     else\n\
                         ()\n\
                     end\n\
                     f :: (Int -> Int can MyEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 inner-if shadow before outer effect alias ref must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "inner-if shadow must unwind on branch exit so outer MyEff reference retires C"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 type C = Int where (x -> do\n\
                     effect LocalEff = (MyEff)\n\
                     f :: (Int -> Int can LocalEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 local alias expanding outer effect alias must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("C"),
                "local effect alias whose RHS expands outer MyEff must retire C"
            );
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 must succeed"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 type C = Int where (x -> do\n\
                     _ = do\n\
                         effect MyEff = (Warning)\n\
                         ()\n\
                     end\n\
                     f :: (Int -> Int can MyEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 inner-do shadow before MyEff ref must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("C"),
                "flat inner do-block local effect alias stays in contract scope so C may persist"
            );
            assert_eq!(
                sess.eval_str("5 :: C").expect("Prompt 2 must accept valid C"),
                Data::Integer(5)
            );
        }

        // 5. Positive test: purely local effect alias inside contract persists cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type C = Int where (x -> do\n\
                     effect LocalEff = (Condition)\n\
                     f :: (Int -> Int can LocalEff) = y -> y\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 purely local effect alias in contract must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("C"),
                "contract using only its own local effect alias must persist"
            );
            assert_eq!(
                sess.eval_str("5 :: C").expect("Prompt 2 must accept valid C"),
                Data::Integer(5)
            );
        }
    }

    #[test]
    fn session_non_lowered_two_use_block_does_not_persist_type() {
        // 1. Two separate `use` statements from different modules inside `do ... end`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T }\n\
                     record T = { n :: Int }\n\
                 end\n\
                 other = module do\n\
                     @pub { x }\n\
                     x = 1\n\
                 end\n\
                 do\n\
                     use m.{ T }\n\
                     use other.{ x }\n\
                 end\n\
                 ()",
            )
            .expect("Prompt 1 with do-wrapped two-module use must succeed");
            assert!(
                !sess.env_type_defs.contains_key("T"),
                "do-wrapped separate use statements must not persist T into env_type_defs"
            );
            assert!(
                sess.eval_str("T { n = 1 }").is_err(),
                "Prompt 2 referencing unpersisted T must fail statically"
            );
        }

        // 2. Two separate `use` statements from the SAME module inside `do ... end` (distinct spans).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, x }\n\
                     record T = { n :: Int }\n\
                     x = 1\n\
                 end\n\
                 do\n\
                     use m.{ T }\n\
                     use m.{ x }\n\
                 end\n\
                 ()",
            )
            .expect("Prompt 1 with do-wrapped same-module two-use block must succeed");
            assert!(
                !sess.env_type_defs.contains_key("T"),
                "do-wrapped separate use statements from same module must not persist T"
            );
            assert!(
                sess.eval_str("T { n = 1 }").is_err(),
                "Prompt 2 referencing unpersisted T must fail statically"
            );
        }

        // 3. Positive test: genuine direct-root `use m.{ T, x }` still persists T.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                     @pub { T, x }\n\
                     record T = { n :: Int }\n\
                     x = 1\n\
                 end\n\
                 use m.{ T, x }\n\
                 ()",
            )
            .expect("Prompt 1 direct root use m.{ T, x } must succeed");
            assert!(
                sess.env_type_defs.contains_key("T"),
                "direct root use m.{{ T, x }} must persist T"
            );
            assert_eq!(
                sess.eval_str("(T { n = 7 }).n")
                    .expect("Prompt 2 using persisted T must succeed"),
                Data::Integer(7)
            );
        }
    }

    #[test]
    fn session_use_whole_constrained_alias_degrades_without_poison() {
        // 1. Whole-item `use` aliasing a prelude trait method must not be persisted as a
        //    directly replayable constrained binding, and dependents must retire cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use to-string as ts\n\
                 wrap = x -> ts x",
            )
            .expect("Prompt 1 with whole-item use alias of to-string must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("ts")
                    && !sess.constrained_fn_names.contains("ts"),
                "whole-item use alias ts must not persist as a replayable constrained fn"
            );
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "constrained fn depending on degraded whole-item use alias ts must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed without session poisoning"),
                Data::Integer(2)
            );
        }

        // 2. Whole-item `use` aliasing a user constrained fn must degrade while the
        //    original directly assigned constrained fn remains replayable.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait ShowIt[a] do show-it :: a -> String end\n\
                 impl ShowIt for Int do show-it = _ -> \"int\" end\n\
                 f = x -> show-it x\n\
                 use f as g\n\
                 h = x -> g x",
            )
            .expect("Prompt 1 with constrained fn and whole-item use alias must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("f"),
                "directly assigned constrained fn f must persist"
            );
            assert!(
                !sess.active_constrained_fns.contains_key("g")
                    && !sess.constrained_fn_names.contains("g"),
                "whole-item use alias g must not persist"
            );
            assert!(
                !sess.active_constrained_fns.contains_key("h")
                    && !sess.constrained_fn_names.contains("h"),
                "dependent constrained fn h referencing degraded alias g must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed without session poisoning"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("f 1")
                    .expect("Prompt 3 calling persisted constrained fn f must succeed"),
                Data::String("int".into())
            );
        }
    }

    #[test]
    fn session_partial_std_map_path_call_tracks_callee_ref() {
        // 1. Cross-prompt shadow of partially applied `get-in [:a]` retires `wrap`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.map.{ get-in }\n\
                 wrap = x -> (to-string x, get-in [:a])",
            )
            .expect("Prompt 1 with partial 1-arg get-in must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "wrap with active std.map.get-in import must persist initially"
            );
            sess.eval_str("get-in = 42")
                .expect("Prompt 2 shadowing get-in must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "shadowing get-in on Prompt 2 must retire wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed without session poisoning"),
                Data::Integer(2)
            );
        }

        // 2. Same-prompt shadow of partially applied `get-in [:a]` prevents persistence of `wrap`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.map.{ get-in }\n\
                 wrap = x -> (to-string x, get-in [:a])\n\
                 get-in = 42",
            )
            .expect("Prompt 1 with same-prompt shadow of get-in must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "same-prompt shadow of get-in must prevent persisting wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed without session poisoning"),
                Data::Integer(2)
            );
        }

        // 3. Positive check: without shadowing `get-in`, `wrap` stays usable on Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.map.{ get-in }\n\
                 wrap = x -> (to-string x, get-in [:a])",
            )
            .expect("Prompt 1 with partial 1-arg get-in must succeed");
            assert_eq!(
                sess.eval_str("(wrap 7).0")
                    .expect("Prompt 2 calling persisted wrap must succeed"),
                Data::String("7".into())
            );
        }
    }

    #[test]
    fn session_builtin_refs_and_prelude_not_shortcut_track_shadowing() {
        // 1. Shadowing `abs` on Prompt 2 must retire `Pos` so the contract cannot be bypassed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Pos = Int where (x -> abs x > 0)")
                .expect("Prompt 1 declaring Pos using builtin abs must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Pos"),
                "Pos must persist on Prompt 1"
            );
            sess.eval_str("abs = _ -> 1")
                .expect("Prompt 2 shadowing builtin abs must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "shadowing builtin abs on Prompt 2 must retire Pos"
            );
            assert!(
                sess.eval_str("v :: Pos = 0").is_err(),
                "Prompt 3 must not allow bypassing retired Pos contract after abs shadow"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 4 must succeed cleanly after Pos retirement"),
                Data::Integer(2)
            );
        }

        // 2. Cross-prompt builtin shadow of `str-len`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type NonEmpty = String where (s -> str-len s > 0)")
                .expect("Prompt 1 declaring NonEmpty using builtin str-len must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("NonEmpty"),
                "NonEmpty must persist on Prompt 1"
            );
            sess.eval_str("str-len = 42")
                .expect("Prompt 2 shadowing builtin str-len must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("NonEmpty"),
                "shadowing builtin str-len on Prompt 2 must retire NonEmpty"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 3. Same-prompt builtin shadow of `str-len`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type NonEmpty = String where (s -> str-len s > 0)\n\
                 str-len = 42",
            )
            .expect("Prompt 1 with same-prompt str-len shadow must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("NonEmpty"),
                "same-prompt shadow of str-len must prevent persisting NonEmpty"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Bidirectional `map-from` intercept in `check_expr` must record builtin dep.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type CheckedMap = Int where (x -> do\n\
                     m :: Map[String, Int | String] = map-from [(\"k\", 1), (\"v\", \"s\")]\n\
                     x > 0\n\
                 end)",
            )
            .expect("Prompt 1 with bidirectionally checked map-from must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("CheckedMap")
                    .is_some_and(|c| c.dep_value_names.contains("map-from")),
                "CheckedMap must record map-from in dep_value_names"
            );
            sess.eval_str("map-from = 42")
                .expect("Prompt 2 shadowing map-from must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("CheckedMap"),
                "shadowing map-from must retire CheckedMap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 5. `prelude_not_sym` shortcut in `refine_expr_ty_shallow_inner` must record `not` dep.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Flag = Bool where (b -> do\n\
                     ok :: true = (not false) == true\n\
                     b == ok\n\
                 end)",
            )
            .expect("Prompt 1 with singleton-checked `(not false) == true` must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Flag")
                    .is_some_and(|c| c.dep_value_names.contains("not")),
                "Flag must record prelude `not` in dep_value_names"
            );
            sess.eval_str("not = 42")
                .expect("Prompt 2 shadowing prelude `not` must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Flag"),
                "shadowing prelude `not` must retire Flag"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_user_dunder_bindings_are_tracked_as_value_deps() {
        // 1. User binding `__x` shadowed with an incompatible type on Prompt 2 retires `Pos`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "__x = 1\n\
                 type Pos = Int where (v -> v > __x)",
            )
            .expect("Prompt 1 using user dunder binding __x must succeed");
            assert!(
                sess.active_contracted_decls
                    .get("Pos")
                    .is_some_and(|c| c.dep_value_names.contains("__x")),
                "Pos must record user binding __x in dep_value_names"
            );
            sess.eval_str("__x = \"bad\"")
                .expect("Prompt 2 rebinding __x to String must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Pos"),
                "rebinding __x on Prompt 2 must retire Pos"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2. User binding `__x` rebound to a looser integer on Prompt 2 retires `Big`
        //    so `0` cannot silently pass the contract.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "__x = 10\n\
                 type Big = Int where (v -> v > __x)",
            )
            .expect("Prompt 1 declaring Big using __x must succeed");
            assert!(
                sess.active_contracted_decls.contains_key("Big"),
                "Big must persist on Prompt 1"
            );
            sess.eval_str("__x = -100")
                .expect("Prompt 2 rebinding __x to -100 must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Big"),
                "rebinding __x to -100 must retire Big"
            );
            assert!(
                sess.eval_str("v :: Big = 0").is_err(),
                "Prompt 3 must reject v :: Big = 0 after Big was retired"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 4 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 3. Same-prompt shadow of `__x` prevents persisting `Big`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "__x = 10\n\
                 type Big = Int where (v -> v > __x)\n\
                 __x = \"bad\"",
            )
            .expect("Prompt 1 with same-prompt shadow of __x must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Big"),
                "same-prompt shadow of __x must prevent persisting Big"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Positive check: ordinary expression evaluation (`__repl_result`) must not
        //    retire unrelated active contracts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("type Pos = Int where (v -> v > 0)")
                .expect("Prompt 1 declaring Pos must succeed");
            assert_eq!(
                sess.eval_str("1 + 1").expect("Prompt 2 expression must succeed"),
                Data::Integer(2)
            );
            assert!(
                sess.active_contracted_decls.contains_key("Pos"),
                "ordinary expression evaluation must keep unrelated Pos active"
            );
            assert_eq!(
                sess.eval_str("5 :: Pos")
                    .expect("Prompt 3 checking Pos must succeed"),
                Data::Integer(5)
            );
        }
    }

    #[test]
    fn session_upward_deferred_constraints_overflow_constrained_fn_capture() {
        // 1. Wanted constraint deferred upward into the root frame must overflow
        //    the constrained fn capture so later `use m.{ ... }` impl resolution
        //    cannot poison subsequent prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "trait Pair[a, b] do pair-op :: a -> b -> String end\n\
                 trait ShowIt[a] do show-it :: a -> String end\n\
                 wrap = x -> (do\n\
                   _ = match [] do\n\
                     | [h, ..] -> pair-op 1 h\n\
                     | _ -> \"\"\n\
                   end\n\
                   show-it x\n\
                 end)\n\
                 m = module do\n\
                   @pub { k }\n\
                   impl Pair for [Int, String] do pair-op = _ _ -> \"ok\" end\n\
                   k = 1\n\
                 end\n\
                 use m.{ k }",
            )
            .expect("Prompt 1 with upward-deferred Pair constraint must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "constrained fn deferring wanted constraints into root frame must retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed without session poisoning"),
                Data::Integer(2)
            );
        }

        // 2. Positive check: an inner lambda inside a persisted constrained fn whose
        //    constraints resolve inside the outer constrained fn frame must still persist.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "wrap = x -> do\n\
                   inner = y -> to-string y\n\
                   (to-string x, inner 1)\n\
                 end",
            )
            .expect("Prompt 1 with inner constrained lambda must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "outer constrained fn containing inner constrained lambda must persist"
            );
            assert_eq!(
                sess.eval_str("(wrap 42).0")
                    .expect("Prompt 2 calling persisted wrap must succeed"),
                Data::String("42".into())
            );
        }
    }

    #[test]
    fn session_module_type_exports_isolate_namespaces_without_smuggling() {
        // 1. Effect-alias smuggling: `@pub { MyEff }` with `type MyEff = Int` must not
        //    re-export outer `effect MyEff = (Condition)` into `mod_traits.effect_aliases`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "effect MyEff = (Condition)\n\
                 wrap = x -> do\n\
                   m = module do\n\
                     @pub { MyEff }\n\
                     type MyEff = Int\n\
                   end\n\
                   use m.{ MyEff }\n\
                   f :: (Int -> Int can MyEff) = y -> y\n\
                   (to-string x, f 1)\n\
                 end",
            )
            .expect("Prompt 1 with outer effect alias MyEff must typecheck");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "wrap referencing outer effect alias MyEff must overflow and retire"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly after effect-alias test"),
                Data::Integer(2)
            );
        }

        // 2. Type-def smuggling with non-direct leaked local type: `@pub { Local }` with
        //    `effect Local = (Condition)` must not re-export outer `type Local = Int`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let p1 = sess.eval_str(
                "_ = do\n\
                   type Local = Int\n\
                   ()\n\
                 end\n\
                 wrap = x -> do\n\
                   m = module do\n\
                     @pub { Local }\n\
                     effect Local = (Condition)\n\
                   end\n\
                   use m.{ Local }\n\
                   y :: Local = 1\n\
                   (to-string x, y)\n\
                 end",
            );
            if p1.is_ok() {
                assert!(
                    !sess.active_constrained_fns.contains_key("wrap")
                        && !sess.constrained_fn_names.contains("wrap"),
                    "wrap referencing unpersisted Local type must not persist"
                );
            }
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly after scoped Local test"),
                Data::Integer(2)
            );
        }

        // 3. Type-def smuggling with persisted outer `type Local = Int`: `wrap` must record
        //    its dependency on outer `Local` and retire when Prompt 2 redefines `Local`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Local = Int\n\
                 wrap = x -> do\n\
                   m = module do\n\
                     @pub { Local }\n\
                     effect Local = (Condition)\n\
                   end\n\
                   use m.{ Local }\n\
                   y :: Local = 1\n\
                   (to-string x, y)\n\
                 end",
            )
            .expect("Prompt 1 with persisted outer type Local must succeed");
            assert!(
                sess.active_constrained_fns
                    .get("wrap")
                    .is_some_and(|rec| rec.dep_local_qnames.contains_key("Local")),
                "wrap must record outer type dependency on Local"
            );
            sess.eval_str("type Local = String")
                .expect("Prompt 2 redefining Local as String must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap")
                    && !sess.constrained_fn_names.contains("wrap"),
                "redefining Local on Prompt 2 must retire wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Positive check: `@pub use m1.{ T }` still exports trait `T` even when `T`
        //    was already imported in the enclosing scope.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            assert_eq!(
                sess.eval_str(
                    "m1 = module do\n\
                       @pub { T, tag }\n\
                       trait T[a] do tag :: a -> Int end\n\
                     end\n\
                     use m1.{ T }\n\
                     m2 = module do\n\
                       @pub use m1.{ T }\n\
                     end\n\
                     use m2.{ T as T2 }\n\
                     impl T2 for Int do tag = x -> x end\n\
                     1 + 1",
                )
                .expect("re-exporting already-imported trait via @pub use must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_budget_overflow_bailouts_seal_or_evict_type_defs() {
        // 1. Direct unit test of `reconcile_active_decls_and_type_defs_with_limit` budget
        //    overflow during the constrained-fn pass after initial contract check.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Pos = Int where (x -> x > 0)\n\
                 type PosAlias = Pos\n\
                 type BoxPos = | MkBoxPos Pos\n\
                 f = x -> to-string x",
            )
            .expect("Prompt 1 setup must succeed");
            assert!(sess.active_contracted_decls.contains_key("Pos"));
            assert!(sess.env_type_defs.contains_key("PosAlias"));
            assert!(sess.env_type_defs.contains_key("BoxPos"));
            assert!(sess.env_ctor_owners.contains_key("MkBoxPos"));
            assert!(sess.active_constrained_fns.contains_key("f"));

            // Choose a tight budget large enough to pass the contract loop (which checks
            // 1 contract with 0 deps, costing 2 steps) and overflow during the constrained-fn
            // check (which has 10 dummy deps), triggering the `budget_exceeded || overflowed_budget`
            // bailout directly.
            let cfn_rec = sess
                .active_constrained_fns
                .get_mut("f")
                .expect("f must be active");
            for i in 0..10 {
                cfn_rec.dep_value_names.insert(format!("dummy_dep_{}", i));
            }
            let empty_rebounds: HashSet<String> = HashSet::new();
            sess.reconcile_active_decls_and_type_defs_with_limit(
                false,
                true,
                &empty_rebounds,
                None,
                5,
            );

            assert!(
                sess.active_contracted_decls.is_empty(),
                "budget overflow bailout must retire all remaining active contracts"
            );
            assert!(
                sess.active_constrained_fns.is_empty() && sess.constrained_fn_names.is_empty(),
                "budget overflow bailout must retire all remaining constrained fns"
            );
            assert!(
                !sess.env_type_defs.contains_key("PosAlias"),
                "budget overflow bailout must evict unsealable alias PosAlias"
            );
            assert!(
                sess.env_type_defs
                    .get("BoxPos")
                    .is_some_and(portable_type_def_is_sealed),
                "budget overflow bailout must seal nominal ADT BoxPos in env_type_defs"
            );
            assert!(
                sess.env_canonical_type_defs
                    .values()
                    .all(portable_type_def_is_sealed),
                "budget overflow bailout must seal or evict all canonical type defs"
            );
            assert!(
                !sess.env_ctor_owners.contains_key("MkBoxPos"),
                "budget overflow bailout must prune dangling ctor owner MkBoxPos"
            );
        }

        // 2. End-to-end test of `eval_tokens_inner` when `pre_sweep_overflowed` fires
        //    after `pre_swept_type_defs` was already populated as `Some(...)` in pass 1.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type PosA = Int where (x -> x > 0)\n\
                 type PosB = Int where (x -> x > 0)\n\
                 type AliasB = PosB\n\
                 type BoxB = | MkBoxB PosB\n\
                 f = x -> to-string x",
            )
            .expect("Prompt 1 setup must succeed");
            {
                let cfn_rec = sess
                    .active_constrained_fns
                    .get_mut("f")
                    .expect("f must be active");
                for i in 0..=MAX_SWEEP_STEPS {
                    cfn_rec.dep_value_names.insert(format!("pad_{}", i));
                }
            }
            // Prompt 2 suspends PosA cleanly in pass 1 (populating `pre_swept_type_defs = Some`),
            // then overflows `suspend_steps` while checking `f`, suspending PosB as well.
            // `fail_closed_seal_or_evict_type_defs` must run on the existing `Some` map so
            // AliasB is evicted and BoxB is sealed before Prompt 2 typechecks.
            assert!(
                sess.eval_str(
                    "type PosA = Int\n\
                     v :: AliasB = -1",
                )
                .is_err(),
                "AliasB must be evicted when pre_sweep_overflowed fires with existing pre_swept_type_defs"
            );
            assert!(
                sess.eval_str(
                    "type PosA = Int\n\
                     _ = MkBoxB (-1)",
                )
                .is_err(),
                "BoxB must be sealed when pre_sweep_overflowed fires with existing pre_swept_type_defs"
            );
            assert_eq!(
                sess.eval_str(
                    "type PosA = Int\n\
                     1 + 1",
                )
                .expect("Prompt 2 without using evicted/sealed types must succeed"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_repl_result_reserved_and_excluded_from_constrained_and_shadowed() {
        // 1. User source binding `__repl_result` is rejected by the parser as reserved.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str("__repl_result = 0")
                .expect_err("user binding __repl_result must be rejected by the parser");
            let msg = err.to_string();
            assert!(
                msg.contains("reserved") || msg.contains("__repl_result"),
                "unexpected parser error for __repl_result: {}",
                msg
            );
        }

        // 2. Ordinary prompt and a prompt ending in `x -> (x + 1.5, to-string x)` never add
        //    `"__repl_result"` to `active_constrained_fns` or `constrained_fn_names`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            assert_eq!(
                sess.eval_str("1 + 1").expect("ordinary prompt must succeed"),
                Data::Integer(2)
            );
            assert!(
                !sess.active_constrained_fns.contains_key("__repl_result")
                    && !sess.constrained_fn_names.contains("__repl_result"),
                "ordinary prompt must not register __repl_result as a constrained fn"
            );

            let _ = sess.eval_str("x -> (x + 1.5, to-string x)").expect(
                "Prompt ending in x -> (x + 1.5, to-string x) must succeed",
            );
            assert!(
                !sess.active_constrained_fns.contains_key("__repl_result")
                    && !sess.constrained_fn_names.contains("__repl_result"),
                "constrained lambda expression prompt must not register __repl_result as a constrained fn"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("subsequent prompt after constrained lambda expression must succeed"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_module_cross_namespace_isolation_rebind_and_private_trait() {
        // 1. Cross-namespace isolation for `TypeDefRebind`: `@pub use base.{ v }` rebinds
        //    outer `Ghost` in-place, which must not smuggle outer `Secret` across namespaces
        //    through `effect Ghost = (Condition)` + `@pub { Ghost }`, and must not poison Prompt 2.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "base = module do\n\
                   @pub { Secret, v }\n\
                   record Secret = { a :: Int } where (r -> r.a > 0)\n\
                   v = 1\n\
                 end\n\
                 use base.{ Secret as Ghost }\n\
                 wrap = x -> (do\n\
                   m = module do\n\
                     @pub { Ghost }\n\
                     @pub use base.{ v }\n\
                     effect Ghost = (Condition)\n\
                   end\n\
                   use m.{ Ghost }\n\
                   (to-string x, Ghost { a = 1 })\n\
                 end)",
            )
            .expect("Prompt 1 with outer Ghost in scope must succeed without bypassing dep tracking");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap referencing unpersisted outer contracted Ghost must not persist across prompts"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must not be poisoned after cross-namespace module rebind"),
                Data::Integer(2)
            );
        }

        // 2. Non-REPL cross-namespace isolation: `use m.{ Ghost }` must not clobber a caller's
        //    unrelated `type Ghost = String` when `m` only exports `effect Ghost` and rebinds
        //    outer contracted `Ghost` via `@pub use base.{ v }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "base = module do\n\
                       @pub { Secret, v }\n\
                       record Secret = { a :: Int } where (r -> r.a > 0)\n\
                       v = 1\n\
                     end\n\
                     use base.{ Secret as Ghost }\n\
                     m = module do\n\
                       @pub { Ghost }\n\
                       @pub use base.{ v }\n\
                       effect Ghost = (Condition)\n\
                     end\n\
                     type Ghost = String\n\
                     use m.{ Ghost }\n\
                     ok :: Ghost = \"ok\"\n\
                     ok",
                )
                .expect("use m.{ Ghost } must not clobber caller type Ghost = String");
            assert_eq!(res, Data::string("ok"));
        }

        // 3. Positive check: explicit `@pub` re-export of a submodule contract and constrained
        //    fn using a locally imported submodule contract both work cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "outer = module do\n\
                       @pub { Pos }\n\
                       sub = module do\n\
                         @pub { Pos }\n\
                         type Pos = Int where (v -> v > 0)\n\
                       end\n\
                       use sub.{ Pos }\n\
                     end\n\
                     use outer.{ Pos }\n\
                     5 :: Pos",
                )
                .expect("explicit @pub re-export of submodule contract must succeed");
            assert_eq!(res, Data::Integer(5));

            sess.eval_str(
                "wrap = x -> (do\n\
                   sub = module do\n\
                     @pub { Pos }\n\
                     type Pos = Int where (v -> v > 0)\n\
                   end\n\
                   use sub.{ Pos }\n\
                   (to-string x, 5 :: Pos)\n\
                 end)",
            )
            .expect("constrained fn with local submodule contract must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "local submodule contract must be treated as local to wrap"
            );
            assert_eq!(
                sess.eval_str("wrap 7")
                    .expect("persisted wrap using local submodule contract must succeed"),
                Data::tuple(vec![Data::string("7"), Data::Integer(5)])
            );
        }

        // 4. Cross-namespace isolation for privately imported traits: importing a method
        //    `use m1.{ foreign-op }` must not let `type Foo = Int` + `@pub { Foo }` export
        //    `m1`'s `trait Foo` and clobber the caller's `trait Foo`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "trait Foo[a] do my-op :: a -> String end\n\
                     m1 = module do\n\
                       @pub { Foo, foreign-op }\n\
                       trait Foo[a] do foreign-op :: a -> String end\n\
                     end\n\
                     m2 = module do\n\
                       @pub { Foo }\n\
                       use m1.{ foreign-op }\n\
                       type Foo = Int\n\
                     end\n\
                     use m2.{ Foo }\n\
                     impl Foo for Int do my-op = _ -> \"ok\" end\n\
                     my-op 1",
                )
                .expect("use m2.{ Foo } must not clobber caller trait Foo");
            assert_eq!(res, Data::string("ok"));
        }

        // 5. Private trait import via method + runtime `effect Foo` when outer `trait Foo` is
        //    declared after `m2` must also not leak `m1`'s `trait Foo`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "m1 = module do\n\
                       @pub { Foo, foreign-op }\n\
                       trait Foo[a] do foreign-op :: a -> String end\n\
                     end\n\
                     m2 = module do\n\
                       @pub { Foo }\n\
                       use m1.{ foreign-op }\n\
                       effect Foo = (Condition)\n\
                     end\n\
                     trait Foo[a] do my-op :: a -> String end\n\
                     use m2.{ Foo }\n\
                     impl Foo for Int do my-op = _ -> \"ok\" end\n\
                     my-op 1",
                )
                .expect("private method import with effect Foo must not export foreign trait Foo");
            assert_eq!(res, Data::string("ok"));
        }

        // 6. Private renamed trait import (`use m1.{ Foo as PrivateFoo }`) plus local
        //    `type Foo = Int` and `@pub { Foo }` must not export `m1`'s `trait Foo`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "trait Foo[a] do my-op :: a -> String end\n\
                     m1 = module do\n\
                       @pub { Foo, foreign-op }\n\
                       trait Foo[a] do foreign-op :: a -> String end\n\
                     end\n\
                     m2 = module do\n\
                       @pub { Foo }\n\
                       use m1.{ Foo as PrivateFoo }\n\
                       type Foo = Int\n\
                     end\n\
                     use m2.{ Foo }\n\
                     impl Foo for Int do my-op = _ -> \"ok\" end\n\
                     my-op 1",
                )
                .expect("renamed private trait import must not export foreign trait under original name");
            assert_eq!(res, Data::string("ok"));
        }

        // 7. Private constrained-fn bound trait import (`use m1.{ run-foreign }`) plus local
        //    `type Foo = Int` and `@pub { Foo }` must not export `m1`'s `trait Foo`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "trait Foo[a] do my-op :: a -> String end\n\
                     m1 = module do\n\
                       @pub { Foo, foreign-op, run-foreign }\n\
                       trait Foo[a] do foreign-op :: a -> String end\n\
                       run-foreign = x -> foreign-op x\n\
                     end\n\
                     m2 = module do\n\
                       @pub { Foo }\n\
                       use m1.{ run-foreign }\n\
                       type Foo = Int\n\
                     end\n\
                     use m2.{ Foo }\n\
                     impl Foo for Int do my-op = _ -> \"ok\" end\n\
                     my-op 1",
                )
                .expect("constrained-fn bound trait import must not export foreign trait Foo");
            assert_eq!(res, Data::string("ok"));
        }

        // 8. Positive check: explicit `use m1.{ Foo }` + `@pub { Foo }` still re-exports the trait.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "m1 = module do\n\
                       @pub { Foo, foreign-op }\n\
                       trait Foo[a] do foreign-op :: a -> String end\n\
                     end\n\
                     m2 = module do\n\
                       @pub { Foo, foreign-op }\n\
                       use m1.{ Foo, foreign-op }\n\
                     end\n\
                     use m2.{ Foo, foreign-op }\n\
                     impl Foo for Int do foreign-op = _ -> \"reexported\" end\n\
                     foreign-op 1",
                )
                .expect("explicit trait import and @pub re-export must continue to work");
            assert_eq!(res, Data::string("reexported"));
        }
    }

    #[test]
    fn session_reconcile_impl_loop_budget_overflow_fails_closed() {
        let mut sess = Session::with_prelude().expect("prelude session");
        sess.eval_str(
            "type Pos = Int where (x -> x > 0)\n\
             record RecPos = { v :: Int } where (r -> r.v > 0)\n\
             type PosAlias = Pos\n\
             type BoxPos = | MkBoxPos Pos\n\
             trait ReadBox[a] do read-box :: a -> Int end\n\
             impl ReadBox for Int do read-box = x -> x end\n\
             impl ReadBox for BoxPos do read-box = b -> match b do | MkBoxPos x -> x end end\n\
             f = x -> to-string x",
        )
        .expect("Prompt 1 setup must succeed");

        assert!(sess.active_contracted_decls.contains_key("Pos"));
        assert!(sess.active_contracted_decls.contains_key("RecPos"));
        assert!(sess.env_type_defs.contains_key("PosAlias"));
        assert!(sess.env_type_defs.contains_key("BoxPos"));
        assert!(sess.env_ctor_owners.contains_key("MkBoxPos"));
        assert!(sess.active_constrained_fns.contains_key("f"));
        assert!(sess.active_impl_decls.len() >= 2);

        let rec_pos_qname = sess
            .active_contracted_decls
            .get("RecPos")
            .expect("RecPos must be active")
            .pinned_qname
            .clone();
        let pos_qname = sess
            .active_contracted_decls
            .get("Pos")
            .expect("Pos must be active")
            .pinned_qname
            .clone();

        // Compute the exact step budget consumed before the final `active_impl_decls`
        // entry, then pad the final impl so overflow occurs strictly inside the
        // `active_impl_decls` loop after earlier impls have already been pushed back.
        let contracts_cost = sess.active_contracted_decls.len().max(1)
            + sess
                .active_contracted_decls
                .values()
                .map(|c| {
                    1 + c.dep_local_qnames.len()
                        + c.ctor_deps.len()
                        + c.canonical_deps.len()
                        + c.dep_value_names.len()
                })
                .sum::<usize>();
        let cfns_cost = sess
            .active_constrained_fns
            .values()
            .map(|c| {
                1 + c.dep_local_qnames.len()
                    + c.ctor_deps.len()
                    + c.canonical_deps.len()
                    + c.dep_value_names.len()
            })
            .sum::<usize>();
        let last_idx = sess.active_impl_decls.len() - 1;
        let earlier_impls_cost = sess.active_impl_decls[..last_idx]
            .iter()
            .map(|i| {
                1 + i.dep_local_qnames.len()
                    + i.ctor_deps.len()
                    + i.canonical_deps.len()
                    + i.dep_value_names.len()
            })
            .sum::<usize>();
        for i in 0..100 {
            sess.active_impl_decls[last_idx]
                .dep_value_names
                .insert(format!("dummy_impl_dep_{}", i));
        }
        let budget = contracts_cost + cfns_cost + earlier_impls_cost + 5;
        let empty_rebounds: HashSet<String> = HashSet::new();
        sess.reconcile_active_decls_and_type_defs_with_limit(
            false,
            true,
            &empty_rebounds,
            None,
            budget,
        );

        assert!(
            sess.active_contracted_decls.is_empty(),
            "impl-loop budget overflow must retire all active contracts"
        );
        assert!(
            sess.active_constrained_fns.is_empty() && sess.constrained_fn_names.is_empty(),
            "impl-loop budget overflow must retire all active constrained fns"
        );
        assert!(
            sess.active_impl_decls.is_empty(),
            "impl-loop budget overflow must clear all active impls including earlier ones"
        );
        assert!(
            !sess.env_type_defs.contains_key("PosAlias"),
            "impl-loop budget overflow must evict unsealable alias PosAlias"
        );
        assert!(
            sess.env_type_defs
                .get("BoxPos")
                .is_some_and(portable_type_def_is_sealed),
            "impl-loop budget overflow must seal nominal ADT BoxPos"
        );
        assert!(
            sess.env_canonical_type_defs
                .get(&rec_pos_qname)
                .is_some_and(portable_type_def_is_sealed),
            "impl-loop budget overflow must preserve sealed stub for retired record contract RecPos"
        );
        assert!(
            !sess.env_canonical_type_defs.contains_key(&pos_qname),
            "impl-loop budget overflow must remove stubless contract Pos from canonical defs"
        );
        assert!(
            sess.env_canonical_type_defs
                .values()
                .all(portable_type_def_is_sealed),
            "impl-loop budget overflow must seal or evict all canonical type defs"
        );
        assert!(
            !sess.env_ctor_owners.contains_key("MkBoxPos"),
            "impl-loop budget overflow must prune dangling ctor owner MkBoxPos"
        );
    }

    #[test]
    fn session_builtin_type_def_lookups_track_deps_and_overflow_when_absent() {
        // 1a. With `std = 1` blocking lazy `std.json` load, raw `json-stringify 1`
        //     must fail statically against the rigid `__kikko_unloaded::Json`
        //     sentinel, while a valid unloaded `json-parse` -> `json-stringify`
        //     round-trip succeeds and overflows session capture fail-closed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            let err = sess
                .eval_str("wrap = x -> (to-string x, json-stringify 1)")
                .expect_err("raw json-stringify 1 with absent Json must fail statically");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for json-stringify 1, got {:?}",
                err
            );
            sess.eval_str(
                "wrap = x -> (to-string x, match json-parse \"{}\" do\n\
                   | Ok j -> json-stringify j\n\
                   | Err _ -> \"\"\n\
                 end)",
            )
            .expect("Prompt 1 with unloaded json-parse -> json-stringify round-trip must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn relying on absent Json must fail closed and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 1b. Absent `Json` (under `std = 1`) with later `type Json = String`
        //     keeps Prompt 3 clean after fail-closed overflow.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            sess.eval_str(
                "wrap = x -> (to-string x, match json-parse \"{}\" do\n\
                   | Ok j -> json-stringify j\n\
                   | Err _ -> \"\"\n\
                 end)",
            )
            .expect("Prompt 1 with absent Json round-trip must succeed");
            sess.eval_str("type Json = String")
                .expect("Prompt 2 declaring type Json = String must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 1c. Present `Json` loaded via `std.json` with value `j` built outside `wrap` lets
        //     `wrap` persist cleanly. Redefining user-space `Json` on Prompt 2 does not break
        //     canonical `json-stringify`, so Prompt 3 stays clean.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.json.{ parse }\n\
                 j = Json-Int 1\n\
                 wrap = x -> (to-string x, json-stringify j)",
            )
            .expect("Prompt 1 with std.json Json in scope must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn using loaded std.json Json must persist"
            );
            sess.eval_str("type Json = String")
                .expect("Prompt 2 redefining Json must succeed");
            assert_eq!(
                sess.eval_str("wrap 1")
                    .expect("Prompt 3 calling wrap after user Json shadow must succeed"),
                Data::tuple(vec![Data::string("1"), Data::string("1")])
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 4 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2a. Session with `std = 1` (preventing lazy `std.grammar` load so `Grammar-Opts` is
        //     absent): capture overflows fail-closed so later `type Grammar-Opts = Int` does not
        //     poison Prompt 3.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            sess.eval_str(
                "opts = module do\n\
                   @pub { max-depth, max-steps, max-bytes }\n\
                   max-depth = 10\n\
                   max-steps = 100\n\
                   max-bytes = 1000\n\
                 end\n\
                 wrap = x -> (to-string x, grammar-parse-opts opts)",
            )
            .expect("Prompt 1 with absent Grammar-Opts must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn relying on absent Grammar-Opts must fail closed and not persist"
            );
            sess.eval_str("type Grammar-Opts = Int")
                .expect("Prompt 2 declaring type Grammar-Opts = Int must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2b. Prelude session where `grammar-parse-opts` lazily loads `std.grammar` and `opts`
        //     is constructed outside `wrap`: `wrap` persists cleanly and stays sound even after
        //     user-space `Grammar-Opts` is shadowed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "opts = Grammar-Opts { max-depth = 10, max-steps = 100, max-bytes = 1000 }\n\
                 wrap = x -> (to-string x, grammar-parse-opts opts)",
            )
            .expect("Prompt 1 with prelude std.grammar Grammar-Opts must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn using loaded std.grammar Grammar-Opts must persist"
            );
            sess.eval_str("type Grammar-Opts = Int")
                .expect("Prompt 2 redefining Grammar-Opts must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 3a. User-shadowed nominal `record Grammar-Opts` must be rejected statically by
        //     `grammar-parse-opts` instead of hijacking the canonical built-in parameter type.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "record Grammar-Opts = { a :: Int }\n\
                     o = Grammar-Opts { a = 1 }\n\
                     wrap = x -> (to-string x, grammar-parse-opts o)",
                )
                .expect_err("user-shadowed record Grammar-Opts must fail typechecking");
            assert!(
                err.to_string().contains("Type mismatch")
                    || err.to_string().contains("cannot unify"),
                "expected static type mismatch for shadowed Grammar-Opts, got: {}",
                err
            );
        }

        // 3b. Bare session with `std = 1` (canonical `Grammar-Opts` absent): `grammar_opts_ty`
        //     falls back to its structural record contract and rejects user `record Grammar-Opts`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            let err = sess
                .eval_str(
                    "record Grammar-Opts = { a :: Int }\n\
                     o = Grammar-Opts { a = 1 }\n\
                     wrap = x -> (to-string x, grammar-parse-opts o)",
                )
                .expect_err("local record Grammar-Opts must not satisfy structural Grammar-Opts");
            assert!(
                err.to_string().contains("Type mismatch")
                    || err.to_string().contains("cannot unify"),
                "expected static type mismatch for structural Grammar-Opts fallback, got: {}",
                err
            );
        }

        // 4. Positive check in prelude session: `list-get` references canonical prelude `Option`
        //    so `wrap` persists polymorphically across prompts and remains sound even if user
        //    code later shadows bare `Option`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("wrap = x -> (to-string x, list-get 0 [x])")
                .expect("Prompt 1 using prelude Option via list-get must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn using prelude Option must persist across prompts"
            );
            let res = sess
                .eval_str("(wrap 1, wrap \"hi\")")
                .expect("Prompt 2 polymorphic calls to persisted wrap must succeed");
            assert!(matches!(res, Data::Tuple(ref elems) if elems.len() == 2));

            sess.eval_str("type Option = Int")
                .expect("Prompt 3 redefining Option must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 4 must succeed cleanly"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_builtin_type_exact_qname_and_user_shadow_isolation() {
        // 1. Local `record Json = { a :: Int }` inside `wrap` must be rejected
        //    statically by `json-stringify` (canonical `Json` vs user `Json`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "wrap = x -> (do\n\
                       record Json = { a :: Int }\n\
                       j = Json { a = 1 }\n\
                       (to-string x, json-stringify j)\n\
                     end)",
                )
                .expect_err("local record Json must fail typechecking against canonical Json");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for local record Json, got {:?}",
                err
            );
            sess.eval_str("record Json = { b :: String }")
                .expect("Prompt 2 declaring top-level record Json must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2. Top-level `record Json = { a :: Int }` used with `json-stringify`
        //    must fail statically, leaving session state clean for later prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "record Json = { a :: Int }\n\
                     j = Json { a = 1 }\n\
                     wrap = x -> (to-string x, json-stringify j)",
                )
                .expect_err("top-level record Json must fail typechecking against canonical Json");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for top-level record Json, got {:?}",
                err
            );
            sess.eval_str(
                "m = module do\n\
                   @pub { mk }\n\
                   record Json = { b :: String }\n\
                   mk = () -> Json { b = \"x\" }\n\
                 end\n\
                 v = m.mk ()",
            )
            .expect("Prompt 2 declaring private module record Json must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 3. Top-level `record Json = { a :: Int }` rejected by `json-stringify`,
        //    followed by `use std.json.{ parse }` and `1 + 1`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "record Json = { a :: Int }\n\
                     j = Json { a = 1 }\n\
                     wrap = x -> (to-string x, json-stringify j)",
                )
                .expect_err("top-level record Json must fail typechecking against canonical Json");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for shadowed record Json, got {:?}",
                err
            );
            sess.eval_str("use std.json.{ parse }")
                .expect("Prompt 2 loading std.json must succeed cleanly");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Same-prompt competing `record Json` definitions must be rejected
        //    statically by `json-stringify` instead of unifying with a fresh var.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "record Json = { a :: Int }\n\
                     j = Json { a = 1 }\n\
                     m = module do\n\
                       @pub { mk }\n\
                       record Json = { b :: String }\n\
                       mk = () -> Json { b = \"x\" }\n\
                     end\n\
                     v = m.mk ()\n\
                     f = () -> json-stringify j\n\
                     1 + 1",
                )
                .expect_err("user record Json must fail typechecking against canonical Json");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for competing record Json, got {:?}",
                err
            );
        }

        // 5a. User-shadowed `record II = { a :: Int }` when `std.ii` lazily loads must be
        //     rejected statically by `ii-stringify` (canonical `II` vs user `II`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "record II = { a :: Int }\n\
                     v = II { a = 1 }\n\
                     wrap = x -> (to-string x, ii-stringify v)",
                )
                .expect_err("user-shadowed record II must fail typechecking against canonical II");
            assert!(
                err.to_string().contains("Type mismatch")
                    || err.to_string().contains("cannot unify"),
                "expected static type mismatch for shadowed II, got: {}",
                err
            );
        }

        // 5b. When `std = 1` prevents `std.ii` from loading, absent canonical `II`
        //     uses the rigid `__kikko_unloaded::II` sentinel so user `record II`
        //     is rejected statically, while a valid `ii-parse` -> `ii-stringify`
        //     round-trip succeeds and overflows capture fail-closed.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            let err = sess
                .eval_str(
                    "record II = { a :: Int }\n\
                     v = II { a = 1 }\n\
                     wrap = x -> (to-string x, ii-stringify v)",
                )
                .expect_err("user record II must fail against rigid unloaded II sentinel");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for user record II under std = 1, got {:?}",
                err
            );
            sess.eval_str(
                "wrap = x -> (to-string x, match ii-parse \"1\" do\n\
                   | Ok v -> ii-stringify v\n\
                   | Err _ -> \"\"\n\
                 end)",
            )
            .expect("Prompt 1 with unloaded ii-parse -> ii-stringify round-trip must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "absent canonical II must fail closed and not persist wrap"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 6. Positive checks: real prelude `Option` and loaded canonical `std.json` `Json` /
        //    `std.ii` `II` persist constrained functions cleanly across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("wrap = x -> (to-string x, list-get 0 [x])")
                .expect("Prompt 1 with prelude Option via list-get must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn using prelude Option must persist"
            );
            let res = sess
                .eval_str("(wrap 1, wrap \"hi\")")
                .expect("Prompt 2 polymorphic calls to persisted wrap must succeed");
            assert!(matches!(res, Data::Tuple(ref elems) if elems.len() == 2));

            sess.eval_str(
                "use std.json.{ parse }\n\
                 wrap_j = x -> (to-string x, json-stringify Json-Null)\n\
                 wrap_p = x -> (to-string x, json-parse \"{}\")",
            )
            .expect("Prompt 3 with canonical std.json Json must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap_j")
                    && sess.active_constrained_fns.contains_key("wrap_p"),
                "constrained fns using canonical std.json Json must persist"
            );
            let jres = sess
                .eval_str("(wrap_j 1, wrap_j \"a\", wrap_p 2, wrap_p \"b\")")
                .expect("Prompt 4 polymorphic calls to persisted std.json wraps must succeed");
            assert!(matches!(jres, Data::Tuple(ref elems) if elems.len() == 4));

            sess.eval_str(
                "use std.ii.{ parse }\n\
                 wrap_ii = x -> (to-string x, ii-stringify II-Unit)",
            )
            .expect("Prompt 5 with canonical std.ii II must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap_ii"),
                "constrained fn using canonical std.ii II must persist"
            );
            let iires = sess
                .eval_str("(wrap_ii 1, wrap_ii \"ok\")")
                .expect("Prompt 6 polymorphic calls to persisted wrap_ii must succeed");
            assert!(matches!(iires, Data::Tuple(ref elems) if elems.len() == 2));
        }
    }

    #[test]
    fn session_module_shapeless_pub_trait_reexport_regressions() {
        // 1a. Re-exporting `std.pred.Accepts` via `@pub { Accepts }; use std.pred.{ Accepts }`
        //     where `Hoister` lacks a static `ModuleShape` for `std.pred`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "my_pred = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ Accepts }\n\
                     end\n\
                     use my_pred.{ Accepts }\n\
                     record P = { n :: Int }\n\
                     impl Accepts for [P, Int] do\n\
                       accepts = p x -> p.n == x\n\
                     end\n\
                     (5 ~~ P { n = 5 }, 4 ~~ P { n = 5 })",
                )
                .expect("re-exporting std.pred.Accepts via @pub must succeed");
            assert_eq!(
                res,
                Data::tuple(vec![Data::Boolean(true), Data::Boolean(false)])
            );
        }

        // 1b. Re-exporting `std.pred.Accepts` via `@pub use std.pred.{ Accepts }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "my_pred = module do\n\
                       @pub use std.pred.{ Accepts }\n\
                     end\n\
                     use my_pred.{ Accepts }\n\
                     record P = { n :: Int }\n\
                     impl Accepts for [P, Int] do\n\
                       accepts = p x -> p.n == x\n\
                     end\n\
                     5 ~~ P { n = 5 }",
                )
                .expect("re-exporting std.pred.Accepts via @pub use must succeed");
            assert_eq!(res, Data::Boolean(true));
        }

        // 1c. Outer `use std.pred.{ Accepts }` beforehand (exercising `prev.is_some()` and
        //     nested-module early-return `import_trait_def_budgeted`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "use std.pred.{ Accepts }\n\
                     my_pred = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ Accepts }\n\
                     end\n\
                     outer_wrap = module do\n\
                       @pub { inner_pred }\n\
                       use std.pred.{ Accepts }\n\
                       inner_pred = module do\n\
                         @pub { Accepts }\n\
                         use std.pred.{ Accepts }\n\
                       end\n\
                     end\n\
                     use my_pred.{ Accepts }\n\
                     use outer_wrap.inner_pred.{ Accepts }\n\
                     record P = { n :: Int }\n\
                     impl Accepts for [P, Int] do\n\
                       accepts = p x -> p.n == x\n\
                     end\n\
                     5 ~~ P { n = 5 }",
                )
                .expect("re-exporting Accepts when already in outer scope must succeed");
            assert_eq!(res, Data::Boolean(true));
        }

        // 1d. Renamed `use std.pred.{ Accepts as MyAccepts }` + `@pub { MyAccepts }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "my_pred = module do\n\
                       @pub { MyAccepts }\n\
                       use std.pred.{ Accepts as MyAccepts }\n\
                     end\n\
                     use my_pred.{ MyAccepts }\n\
                     record P = { n :: Int }\n\
                     impl MyAccepts for [P, Int] do\n\
                       accepts = p x -> p.n == x\n\
                     end\n\
                     5 ~~ P { n = 5 }",
                )
                .expect("renamed Accepts re-export via @pub must succeed");
            assert_eq!(res, Data::Boolean(true));
        }

        // 1e. Renamed at `@pub` (`@pub { Accepts as ExportedAccepts }; use std.pred.{ Accepts }`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "my_pred = module do\n\
                       @pub { Accepts as ExportedAccepts }\n\
                       use std.pred.{ Accepts }\n\
                     end\n\
                     use my_pred.{ ExportedAccepts }\n\
                     record P = { n :: Int }\n\
                     impl ExportedAccepts for [P, Int] do\n\
                       accepts = p x -> p.n == x\n\
                     end\n\
                     5 ~~ P { n = 5 }",
                )
                .expect("renaming shapeless imported trait at @pub must succeed");
            assert_eq!(res, Data::Boolean(true));
        }

        // 2a. Submodule extracted from shapeless `std` (`use std.{ pred }` and `p = std.pred`),
        //     plus chained re-export through a module whose `ModuleShape` has `Accepts` only in
        //     runtime `exports` and not in `type_exports`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "use std.{ pred }\n\
                     p = std.pred\n\
                     reexp1 = module do\n\
                       @pub { Accepts }\n\
                       use pred.{ Accepts }\n\
                     end\n\
                     reexp2 = module do\n\
                       @pub { Accepts }\n\
                       use p.{ Accepts }\n\
                     end\n\
                     reexp3 = module do\n\
                       @pub { Accepts }\n\
                       use reexp1.{ Accepts }\n\
                     end\n\
                     use reexp2.{ Accepts }\n\
                     use reexp3.{ Accepts }\n\
                     record P = { n :: Int }\n\
                     impl Accepts for [P, Int] do\n\
                       accepts = r x -> r.n == x\n\
                     end\n\
                     5 ~~ P { n = 5 }",
                )
                .expect("re-exporting trait through shapeless submodule and chained module must succeed");
            assert_eq!(res, Data::Boolean(true));
        }

        // 3. Cross-namespace isolation remains enforced on the shapeless `std.pred` path for
        //    private method imports (`accepts`), renamed trait imports (`Accepts as PrivAcc`),
        //    constrained-fn bound imports (`matches`), and `effect Accepts`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let res = sess
                .eval_str(
                    "trait Accepts[a] do my-op :: a -> String end\n\
                     m_method = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ accepts }\n\
                       type Accepts = Int\n\
                     end\n\
                     m_rename = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ Accepts as PrivAcc }\n\
                       type Accepts = Int\n\
                     end\n\
                     m_bound = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ matches }\n\
                       type Accepts = Int\n\
                     end\n\
                     m_eff = module do\n\
                       @pub { Accepts }\n\
                       use std.pred.{ accepts }\n\
                       effect Accepts = (Condition)\n\
                     end\n\
                     use m_method.{ Accepts }\n\
                     use m_rename.{ Accepts }\n\
                     use m_bound.{ Accepts }\n\
                     use m_eff.{ Accepts }\n\
                     impl Accepts for Int do my-op = _ -> \"isolated\" end\n\
                     my-op 1",
                )
                .expect("shapeless private trait imports must not leak foreign trait Accepts");
            assert_eq!(res, Data::string("isolated"));
        }
    }

    #[test]
    fn session_builtin_type_shadow_forgery_and_transmute_rejected_statically() {
        // 1. Opaque capability forgery via shadowed `Option` + `list-get` must fail typechecking.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "cap_mod = module do\n\
                       @pub { Cap, use-cap }\n\
                       opaque type Cap = | MkCap\n\
                       use-cap :: Cap -> String\n\
                       use-cap = _ -> \"forged\"\n\
                     end\n\
                     use cap_mod.{ Cap, use-cap }\n\
                     type Option[a] = | Some Cap | None\n\
                     match list-get 0 [42] do\n\
                       | Some forged -> use-cap forged\n\
                       | None -> \"denied\"\n\
                     end",
                )
                .expect_err("opaque capability forgery via shadowed Option must fail statically");
            assert!(
                err.to_string().contains("Type mismatch")
                    || err.to_string().contains("cannot unify"),
                "expected static type error for opaque Cap forgery, got: {}",
                err
            );
        }

        // 2. Universal transmute attempts across Option, Result, Json, and record Option shadows.
        let transmute_cases: &[(&str, &str)] = &[
            (
                "Option String transmute",
                "type Option[a] = | Some String | None\n\
                 match list-get 0 [42] do\n\
                   | Some s -> str-len s\n\
                   | None -> 0\n\
                 end",
            ),
            (
                "Result transmute via regex-compile",
                "type Result[a, e] = | Ok String | Err Int\n\
                 match regex-compile \"[a-z]\" do\n\
                   | Ok s -> str-len s\n\
                   | Err n -> n + 1\n\
                 end",
            ),
            (
                "Json transmute via json-parse",
                "use std.json.{ parse }\n\
                 type Json = | Json-Num String\n\
                 match json-parse \"1\" do\n\
                   | Ok (Json-Num s) -> str-len s\n\
                   | Err _ -> 0\n\
                 end",
            ),
            (
                "record Option field projection on list-get",
                "record Option[a] = { x :: a }\n\
                 (list-get 0 [42]).x + 1",
            ),
            (
                "type Json = String with loaded std.json and json-stringify",
                "use std.json.{ parse }\n\
                 type Json = String\n\
                 json-stringify \"hi\"",
            ),
        ];
        for (label, src) in transmute_cases {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(src)
                .expect_err(&format!("{} must fail typechecking", label));
            assert!(
                !err.to_string().is_empty(),
                "{} must return a static error",
                label
            );
        }

        // 3. `type Json = String` paired with `json-stringify "hi"` must fail
        //    statically (both when `std.json` loads and under `std = 1` against
        //    the rigid `__kikko_unloaded::Json` sentinel), leaving subsequent
        //    prompts clean.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let err = sess
                .eval_str(
                    "type Json = String\n\
                     wrap = x -> (to-string x, json-stringify \"hi\")",
                )
                .expect_err("json-stringify on String alias shadow must fail statically");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for json-stringify on String shadow, got {:?}",
                err
            );
            sess.eval_str("use std.json.{ parse }")
                .expect("Prompt 2 loading std.json must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Positive checks preserved: prelude `Option`, loaded `std.json` `Json`, and absent
        //    `std.json` overflow all behave soundly across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("wrap = x -> (to-string x, list-get 0 [x])")
                .expect("Prompt 1 with prelude Option must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "wrap using canonical prelude Option must persist"
            );
            sess.eval_str("type Option = Int")
                .expect("Prompt 2 shadowing Option must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 must succeed cleanly"),
                Data::Integer(2)
            );
            assert!(
                sess.type_of("(list-get 0 [42]) + 1").is_err(),
                "type_of must also isolate canonical Option from user-shadowed Option"
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.json.{ parse }\n\
                 wrap_j = x -> (to-string x, json-stringify Json-Null)",
            )
            .expect("Prompt 1 with canonical std.json Json must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap_j"),
                "wrap_j using canonical std.json Json must persist"
            );
            assert_eq!(
                sess.eval_str("wrap_j 7")
                    .expect("Prompt 2 calling persisted wrap_j must succeed"),
                Data::tuple(vec![Data::string("7"), Data::string("null")])
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std = 1")
                .expect("Prompt 0 shadowing std must succeed");
            let err = sess
                .eval_str("wrap = x -> (to-string x, json-stringify 1)")
                .expect_err("json-stringify 1 with absent Json must fail statically");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error for json-stringify 1, got {:?}",
                err
            );
            sess.eval_str(
                "wrap = x -> (to-string x, match json-parse \"{}\" do\n\
                   | Ok j -> json-stringify j\n\
                   | Err _ -> \"\"\n\
                 end)",
            )
            .expect("Prompt 1 with unloaded json-parse -> json-stringify round-trip must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap with absent Json must overflow capture and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn session_user_aliased_builtin_submodules_retag_origin_and_never_poison() {
        // 1a. `p = std.pred` with shapeless `reexp = module do @pub { Accepts }; use p.{ Accepts } end`
        //     inside a constrained fn `wrap` must overflow capture and leave Prompt 2 clean.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "p = std.pred\n\
                 wrap = x -> (do\n\
                   reexp = module do\n\
                     @pub { Accepts }\n\
                     use p.{ Accepts }\n\
                   end\n\
                   (to-string x, 1)\n\
                 end)",
            )
            .expect("Prompt 1 with p = std.pred and shapeless reexp must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap referencing user-aliased p = std.pred must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 1b. `use std.pred` and `use std.{ pred }` variants must also retag `pred` to LocalUser.
        for (preload, alias_stmt) in [
            (false, "use std.pred"),
            (true, "use std.{ pred }"),
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            if preload {
                sess.eval_str("std.pred.in-range 1 2")
                    .expect("preload std.pred must succeed");
            }
            let prompt1 = format!(
                "{}\n\
                 wrap = x -> (do\n\
                   reexp = module do\n\
                     @pub {{ Accepts }}\n\
                     use pred.{{ Accepts }}\n\
                   end\n\
                   (to-string x, 1)\n\
                 end)",
                alias_stmt
            );
            sess.eval_str(&prompt1)
                .expect("Prompt 1 with aliased std.pred must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap referencing `{}` must fail closed and not persist",
                alias_stmt
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 1c. `s = std` aliased at top level with nested `use s.pred.{ Accepts }`,
        //     `use s.{ pred }; use pred.{ Accepts }`, and direct `s.pred.matches` inside `wrap`.
        for body in [
            "use s.pred.{ Accepts }\n(to-string x, 1)",
            "use s.{ pred }\nuse pred.{ Accepts }\n(to-string x, 1)",
            "use std.pred.{ in-range }\n(to-string x, s.pred.matches (in-range 1 10) 5)",
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std.pred.in-range 1 2")
                .expect("preload std.pred must succeed");
            let prompt1 = format!("s = std\nwrap = x -> (do\n{}\nend)", body);
            sess.eval_str(&prompt1)
                .expect("Prompt 1 with s = std must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap referencing s = std must fail closed and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 2. User module re-exporting `std.pred` (`m = module do @pub { pred }; use std.{ pred } end`)
        //    used via `use m.pred.{ Accepts }` and `use m.{ pred }; use pred.{ Accepts }` in `wrap`.
        for body in [
            "reexp = module do\n  @pub { Accepts }\n  use m.pred.{ Accepts }\nend\n(to-string x, 1)",
            "use m.pred.{ Accepts }\n(to-string x, 1)",
            "use m.{ pred }\nuse pred.{ Accepts }\n(to-string x, 1)",
        ] {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("std.pred.in-range 1 2")
                .expect("preload std.pred must succeed");
            let prompt1 = format!(
                "m = module do\n\
                   @pub {{ pred }}\n\
                   use std.{{ pred }}\n\
                 end\n\
                 wrap = x -> (do\n\
                   {}\n\
                 end)",
                body
            );
            sess.eval_str(&prompt1)
                .expect("Prompt 1 with module re-exporting std.pred must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap using m.pred must fail closed and not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 3. Direct `p = std.pred` + `wrap` exercising `use p.{ Accepts }`, `use p.{ in-range }`,
        //    `use p.{ matches }`, and direct field projection `p.matches`, plus same-prompt
        //    contract using `p.matches`.
        let direct_p_cases: &[&str] = &[
            "p = std.pred\n\
             wrap = x -> (do\n\
               use p.{ Accepts }\n\
               (to-string x, 1)\n\
             end)",
            "p = std.pred\n\
             wrap = x -> (do\n\
               use p.{ in-range }\n\
               (to-string x, 5 ~~ in-range 1 10)\n\
             end)",
            "p = std.pred\n\
             wrap = x -> (do\n\
               use p.{ matches, in-range }\n\
               (to-string x, matches (in-range 1 10) 5)\n\
             end)",
            "p = std.pred\n\
             wrap = x -> (do\n\
               use std.pred.{ in-range }\n\
               (to-string x, p.matches (in-range 1 10) 5)\n\
             end)",
        ];
        for src in direct_p_cases {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(src)
                .expect("Prompt 1 with direct p = std.pred must succeed");
            assert!(
                !sess.active_constrained_fns.contains_key("wrap"),
                "wrap using p = std.pred traits or constrained fns must not persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "p = std.pred\n\
                 type Small = Int where (x -> (do\n\
                   use p.{ in-range }\n\
                   p.matches (in-range 1 10) x\n\
                 end))",
            )
            .expect("Prompt 1 contract using p.matches must succeed");
            assert!(
                !sess.active_contracted_decls.contains_key("Small"),
                "contract referencing p = std.pred constrained member must retire on commit"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 must succeed cleanly"),
                Data::Integer(2)
            );
        }

        // 4. Positive test: authentic `std` unpacked from `__repl_env.std` retains
        //    `ModuleOrigin::BuiltinOrEnv`, so `use std.json.{ parse }`, `std.json.stringify`,
        //    and `use std.pred.{ in-range }` + `std.pred.matches` persist cleanly across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "use std.json.{ parse }\n\
                 wrap_j = x -> (to-string x, json-stringify Json-Null)\n\
                 wrap_s = x -> (to-string x, std.json.stringify (Json-Bool true))\n\
                 wrap_p = x -> (do\n\
                   use std.pred.{ in-range }\n\
                   (to-string x, std.pred.matches (in-range 1 10) 5)\n\
                 end)",
            )
            .expect("Prompt 1 using authentic std modules must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap_j")
                    && sess.active_constrained_fns.contains_key("wrap_s")
                    && sess.active_constrained_fns.contains_key("wrap_p"),
                "constrained fns using authentic std modules must persist across prompts"
            );
            let res = sess
                .eval_str("(wrap_j 1, wrap_s 2, wrap_p 3)")
                .expect("Prompt 2 calls to persisted std-backed wraps must succeed");
            assert_eq!(
                res,
                Data::tuple(vec![
                    Data::tuple(vec![Data::string("1"), Data::string("null")]),
                    Data::tuple(vec![Data::string("2"), Data::string("true")]),
                    Data::tuple(vec![Data::string("3"), Data::Boolean(true)]),
                ])
            );
        }
    }

    #[test]
    fn pinned_builtin_canonical_defs_block_session_shadow_forgeries() {
        let cap_setup = "cap_mod = module do\n\
                           @pub { Cap, use-cap }\n\
                           opaque type Cap = | MkCap\n\
                           use-cap :: Cap -> String\n\
                           use-cap = _ -> \"forged\"\n\
                         end\n\
                         use cap_mod.{ Cap, use-cap }";

        // 1a. 2-prompt `std.json` pre-shadow forgery via `std.json.parse` must fail.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!("{}\ntype Json = | Json-Num Cap", cap_setup))
                .expect("Prompt 1 pre-shadowing Json must succeed");
            let err = sess
                .eval_str(
                    "match std.json.parse \"1\" do\n\
                       | Ok (Json-Num forged) -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("2-prompt std.json pre-shadow forgery must fail typechecking");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err
            );
        }

        // 1b. Pre-shadowing `Json` then loading `std.json` and calling raw `json-parse`
        //     must still resolve `Json` canonically rather than falling back to a fresh var.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!("{}\ntype Json = | Json-Num Cap", cap_setup))
                .expect("Prompt 1 pre-shadowing Json must succeed");
            let err_same = sess
                .eval_str(
                    "_ = std.json.parse \"1\"\n\
                     match json-parse \"1\" do\n\
                       | Ok forged -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("same-prompt std.json load plus json-parse forgery must fail");
            assert!(
                matches!(err_same, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_same
            );
            sess.eval_str("_ = std.json.parse \"1\"")
                .expect("loading std.json after Json shadow must succeed");
            let err_next = sess
                .eval_str(
                    "match json-parse \"1\" do\n\
                       | Ok forged -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("post-load json-parse forgery after pre-shadow must fail");
            assert!(
                matches!(err_next, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_next
            );
        }

        // 2. 2-prompt refinement contract bypass via pre-shadowed `Json` must fail.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "type Pos = Int where (x -> x > 0)\n\
                 use-pos :: Pos -> Int can Condition\n\
                 use-pos = p -> p\n\
                 type Json = | Json-Num Pos",
            )
            .expect("Prompt 1 contract plus Json shadow must succeed");
            let err = sess
                .eval_str(
                    "match std.json.parse \"-1\" do\n\
                       | Ok (Json-Num forged) -> use-pos forged\n\
                       | Err _ -> 0\n\
                     end",
                )
                .expect_err("2-prompt Json pre-shadow contract bypass must fail typechecking");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err
            );
        }

        // 3a. 3-prompt post-load shadow plus canonical prune on `std.pred` (`Int-Range`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!("{}\n_ = std.pred.in-range 1 2", cap_setup))
                .expect("Prompt 1 loading std.pred must succeed");
            sess.eval_str("record Int-Range = { lo :: Cap, hi :: Int }")
                .expect("Prompt 2 shadowing Int-Range must succeed");
            let err = sess
                .eval_str("use-cap (std.pred.in-range 1 2).lo")
                .expect_err("3-prompt Int-Range shadow forgery must fail typechecking");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err
            );
        }

        // 3b. 3-prompt post-load shadow plus canonical prune on `std.ii` (`II`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!("{}\n_ = std.ii.parse \"1\"", cap_setup))
                .expect("Prompt 1 loading std.ii must succeed");
            sess.eval_str("type II = | II-Int Cap")
                .expect("Prompt 2 shadowing II must succeed");
            let err_mod = sess
                .eval_str(
                    "match std.ii.parse \"1\" do\n\
                       | Ok (II-Int forged) -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("3-prompt std.ii.parse shadow forgery must fail typechecking");
            assert!(
                matches!(err_mod, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_mod
            );
            let err_raw = sess
                .eval_str(
                    "match ii-parse \"1\" do\n\
                       | Ok forged -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("3-prompt ii-parse shadow forgery must fail typechecking");
            assert!(
                matches!(err_raw, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_raw
            );
        }

        // 3c. 3-prompt post-load shadow plus canonical prune on `std.grammar` (`Grammar-Opts`).
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(&format!("{}\n_ = std.grammar.default-opts", cap_setup))
                .expect("Prompt 1 loading std.grammar must succeed");
            sess.eval_str(
                "record Grammar-Opts = { max-depth :: Cap, max-steps :: Int, max-bytes :: Int }",
            )
            .expect("Prompt 2 shadowing Grammar-Opts must succeed");
            let err = sess
                .eval_str("use-cap std.grammar.default-opts.max-depth")
                .expect_err("3-prompt Grammar-Opts shadow forgery must fail typechecking");
            assert!(
                matches!(err, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err
            );
        }

        // 4. `MAX_SCHEME_SCAN_STEPS` saturation and early-lexicographical user canonical
        //    flooding must never evict or starve prelude `Option` or `Result`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            let wide_tuple = Ty::Tuple(vec![Ty::Int; 70]);
            for i in 0..401 {
                sess.env_schemes
                    .insert(format!("_{:03}", i), Scheme::mono(wide_tuple.clone()));
            }
            for i in 0..MAX_SESSION_CANONICAL_TYPE_DEFS {
                let name = format!("AAFlood{:03}", i);
                let qname = format!(
                    "{}{}root.fl{}",
                    name,
                    crate::common::NOMINAL_PROVENANCE_SEP,
                    i
                );
                sess.env_canonical_type_defs.insert(
                    qname.clone(),
                    PortableTypeDef::Record(crate::compiler::interface::PortableRecordDef {
                        name,
                        qualified_name: qname,
                        param_count: 0,
                        fields: vec![("v".to_string(), PortableTypeExpr::Int)],
                        defaults: BTreeMap::new(),
                        is_opaque: false,
                        sealed: false,
                        contract_field_name: None,
                    }),
                );
            }
            sess.eval_str(&format!(
                "{}\n\
                 type Option[a] = | Some Cap | None\n\
                 type Result[a, e] = | Ok Cap | Err e",
                cap_setup
            ))
            .expect("Prompt 1 shadowing Option and Result under saturation must succeed");
            let err_opt = sess
                .eval_str(
                    "match list-get 0 [42] do\n\
                       | Some forged -> use-cap forged\n\
                       | None -> \"denied\"\n\
                     end",
                )
                .expect_err("Option shadow forgery under scan saturation must fail typechecking");
            assert!(
                matches!(err_opt, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_opt
            );
            let err_res = sess
                .eval_str(
                    "match regex-compile \"[a-z]\" do\n\
                       | Ok forged -> use-cap forged\n\
                       | Err _ -> \"denied\"\n\
                     end",
                )
                .expect_err("Result shadow forgery under scan saturation must fail typechecking");
            assert!(
                matches!(err_res, SessionError::Syntax(_)),
                "expected static type error, got {:?}",
                err_res
            );
        }
    }

    #[test]
    fn session_module_exports_preserve_primitive_fields_across_prompts() {
        // Trigger 1a: user module mixing primitive `x = 1` with re-exported `std.map.get-in`
        // referenced by a persisted constrained function `wrap`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                   @pub { x }\n\
                   x = 1\n\
                   @pub use std.map.{ get-in }\n\
                 end\n\
                 wrap = y -> (to-string y, m.x)",
            )
            .expect("Prompt 1 with mixed primitive and std.map export must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 arithmetic must succeed cleanly"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("m.x")
                    .expect("Prompt 3 reading m.x must succeed cleanly"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("use m.{ x }\nx")
                    .expect("Prompt 4 use-importing m.x must succeed cleanly"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("wrap 7")
                    .expect("Prompt 5 calling persisted wrap must succeed cleanly"),
                Data::tuple(vec![Data::string("7"), Data::Integer(1)])
            );
        }

        // Trigger 1b (same-prompt contract variant): `m` and `Pos` in Prompt 1 must leave
        // subsequent prompts (`1 + 1` and `m.x`) clean.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                   @pub { x }\n\
                   x = 1\n\
                   @pub use std.map.{ get-in }\n\
                 end\n\
                 type Pos = Int where (n -> n > m.x)",
            )
            .expect("Prompt 1 contract referencing mixed module field must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 after same-prompt contract must succeed cleanly"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("m.x")
                    .expect("Prompt 3 reading m.x must succeed cleanly"),
                Data::Integer(1)
            );
        }

        // Trigger 1c (cross-prompt contract variant): Prompt 1 defines `m` with `x = 1`
        // and `std.map.get-in`, Prompt 2 defines `Pos` referencing `m.x`, and subsequent
        // prompts enforce `Pos` and read `m.x` cleanly.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                   @pub { x }\n\
                   x = 1\n\
                   @pub use std.map.{ get-in }\n\
                 end",
            )
            .expect("Prompt 1 defining mixed module must succeed");
            sess.eval_str("type Pos = Int where (n -> n > m.x)")
                .expect("Prompt 2 contract referencing persisted m.x must succeed");
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 3 arithmetic must succeed cleanly"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("m.x")
                    .expect("Prompt 4 reading m.x must succeed cleanly"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("p :: Pos = 5\np")
                    .expect("Prompt 5 valid Pos value must pass contract"),
                Data::Integer(5)
            );
        }

        // Trigger 2a: user module exporting both primitive `x = 1` and effect handle
        // `pm = Par-Map`, imported via `use m.{ x, pm as my-par }` inside `wrap`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "_ = handle std.par.map (n -> n) [1] with k do\n\
                   | Par-Map (f, xs) -> k.resume (map f xs)\n\
                 end\n\
                 m = module do\n\
                   @pub { x, pm }\n\
                   x = 1\n\
                   pm = Par-Map\n\
                 end\n\
                 wrap = y -> (do\n\
                   use m.{ x, pm as my-par }\n\
                   res = handle (my-par (n -> n, [1])) with k do\n\
                     | my-par (f, xs) -> k.resume (map f xs)\n\
                   end\n\
                   (to-string y, res, x)\n\
                 end)",
            )
            .expect("Prompt 1 with mixed primitive and Par-Map export must succeed");
            assert!(
                sess.env_module_schemes
                    .get("m")
                    .is_some_and(|ms| ms.schemes.contains_key("x")),
                "primitive export `x` must be preserved in SessionModuleSchemes alongside `pm`"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 after Par-Map module wrap must succeed cleanly"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("m.x")
                    .expect("Prompt 3 reading m.x must succeed cleanly"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("use m.{ x }\nx")
                    .expect("Prompt 4 use-importing m.x must succeed cleanly"),
                Data::Integer(1)
            );
        }

        // Trigger 2b: user module exporting both primitive `x = 1` and closed-safe
        // function `f`, referenced from persisted `wrap` and via cross-prompt `use m.{ x, f }`.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str(
                "m = module do\n\
                   @pub { x, f }\n\
                   x = 1\n\
                   f = n -> n + 1\n\
                 end\n\
                 wrap = y -> (to-string y, m.f m.x)",
            )
            .expect("Prompt 1 with mixed primitive and function export must succeed");
            assert!(
                sess.active_constrained_fns.contains_key("wrap"),
                "constrained fn referencing closed-safe mixed module must persist"
            );
            assert_eq!(
                sess.eval_str("1 + 1")
                    .expect("Prompt 2 arithmetic must succeed cleanly"),
                Data::Integer(2)
            );
            assert_eq!(
                sess.eval_str("m.x")
                    .expect("Prompt 3 reading m.x must succeed cleanly"),
                Data::Integer(1)
            );
            assert_eq!(
                sess.eval_str("wrap 9")
                    .expect("Prompt 4 calling persisted wrap must succeed cleanly"),
                Data::tuple(vec![Data::string("9"), Data::Integer(2)])
            );
            assert_eq!(
                sess.eval_str("use m.{ x, f }\nf x")
                    .expect("Prompt 5 cross-prompt use m.{ x, f } must succeed cleanly"),
                Data::Integer(2)
            );
        }
    }

    #[test]
    fn merge_std_snapshot_guards_user_shadowed_grammar_and_module_bindings() {
        let base_prelude = Session::with_prelude().expect("base prelude session");

        // Build a synthetic cached std snapshot defining top-level grammar `std-g`,
        // top-level module `std-mod`, and a grammar exported under `std`.
        let mut cached = base_prelude.clone();
        cached
            .eval_str(
                "grammar std-g do\n\
                   token num { \\d+ }\n\
                 end\n\
                 std-mod = module do\n\
                   @pub { Sub-G }\n\
                   grammar Sub-G do\n\
                     token word { \\w+ }\n\
                   end\n\
                 end\n",
            )
            .expect("synthetic cached std grammars must evaluate");
        let std_sub_grammars = cached
            .env_module_grammars
            .get("std-mod")
            .map(Arc::clone)
            .expect("std-mod grammar schema must exist in cached snapshot");
        cached.try_insert_env_module_grammar("std".to_string(), std_sub_grammars);

        // 1. User session shadowing `std-g`, `std-mod`, and `std` must never have
        //    its bindings overwritten with stale grammar schemas from the std cache.
        let mut shadowed = base_prelude.clone();
        shadowed
            .eval_str("std-g = 42\nstd-mod = 99\nstd = 7\n")
            .expect("user shadowing assignments must succeed");
        let mut merged_std_fields = BTreeMap::new();
        shadowed.merge_std_snapshot(&base_prelude, &cached, &mut merged_std_fields);
        assert!(
            !shadowed.env_grammar_schemas.contains_key("std-g"),
            "merge_std_snapshot must not inject grammar schema for user-shadowed std-g"
        );
        assert!(
            !shadowed.env_module_grammars.contains_key("std-mod"),
            "merge_std_snapshot must not inject module schema for user-shadowed std-mod"
        );
        assert!(
            !shadowed.env_module_grammars.contains_key("std"),
            "merge_std_snapshot must not inject module schema for user-shadowed std"
        );
        assert!(
            shadowed
                .eval_str("actions Bad for std-g do num = ctx -> ctx.text end")
                .is_err(),
            "actions for user-shadowed std-g must fail cleanly"
        );

        // 2. Unshadowed session receives all three std grammar schemas cleanly.
        let mut fresh = base_prelude.clone();
        let mut fresh_std_fields = BTreeMap::new();
        fresh.merge_std_snapshot(&base_prelude, &cached, &mut fresh_std_fields);
        assert!(
            fresh.env_grammar_schemas.contains_key("std-g"),
            "unshadowed std-g grammar schema must merge"
        );
        assert!(
            fresh.env_module_grammars.contains_key("std-mod"),
            "unshadowed std-mod module grammar schema must merge"
        );
        assert!(
            fresh.env_module_grammars.contains_key("std"),
            "unshadowed std module grammar schema must merge"
        );
    }

    #[test]
    fn wave13b15_end_to_end_semi_multi_match_one_tuple_and_cond() {
        let mut sess = Session::with_prelude().expect("prelude session");

        // 1. `;` statement separator, interpolation with `;`, unary `-`, ad-hoc regex, inline grammar.
        let semi_res = sess
            .eval_str(
                r#"
x = 1; y = 2; s = "${ a = 10; a + 5 }"
s2 = "${= b = 3; b * 4 =}"
neg = do z = 7; -z end
rx-ok = do k = 1; "foo" ~~ /foo/ end
rx-semi = do k = 1; /foo/ end
rx-ok2 = "foo" ~~ rx-semi
mut log = []
mut count = 0
if true do log := [..log, :a]; count := count + 1 end
grammar InlineG do token a { \d+ }; token b { \w+ } end
(x + y, s, s2, neg, rx-ok and rx-ok2, log, count)
"#,
            )
            .expect("semicolon statement separator suite must evaluate");
        assert_eq!(
            semi_res,
            Data::tuple(vec![
                Data::Integer(3),
                Data::string("15"),
                Data::string("12"),
                Data::Integer(-7),
                Data::Boolean(true),
                Data::list(vec![Data::keyword("a")]),
                Data::Integer(1),
            ])
        );
        assert!(sess.eval_str("1 + ; 2").is_err());
        assert!(sess.eval_str("{ a = 1; b = 2 }").is_err());
        assert!(sess.eval_str("(1; 2)").is_err());
        assert!(sess.eval_str("[1; 2]").is_err());
        assert!(sess.eval_str("#{1; 2}").is_err());
        assert!(sess.eval_str("#_; 1").is_err());
        assert!(sess.eval_str("x = 1 ; old single semi comment").is_err());

        // 2. Point-free `match do` retired; `match do 1 end do ... end` works.
        assert!(sess.eval_str("match do | 1 -> :one | _ -> :other end").is_err());
        assert_eq!(
            sess.eval_str("match do 1 end do | 1 -> :one | _ -> :other end")
                .expect("block scrutinee match must evaluate"),
            Data::keyword("one")
        );

        // 3. `name :: multi` (omitted-name, recited-name, one-line, multi-arg, or-patterns, mutation).
        let multi_res = sess
            .eval_str(
                r#"
tier-port :: multi
    | :dev  -> 8080
    | :prod -> 443

recited-port :: multi
recited-port | :http
             | :dev  -> 80
recited-port | :prod -> 443

inline-port :: multi | :a -> 1 | :b -> 2; ip = inline-port :b

route :: multi
    | :get  "/health" -> 200
    | :post "/items"  -> 201

mut counter = 0
bump :: multi
    | :inc -> counter := counter + 1
    | :dec -> counter := counter - 1

bump :inc; bump :inc; bump :dec

id-poly :: multi -> multi
id-poly = x -> x

(tier-port :dev, recited-port :http, ip, route :post "/items", counter, id-poly 99)
"#,
            )
            .expect("multi suite must typecheck and evaluate");
        assert_eq!(
            multi_res,
            Data::tuple(vec![
                Data::Integer(8080),
                Data::Integer(80),
                Data::Integer(2),
                Data::Integer(201),
                Data::Integer(1),
                Data::Integer(99),
            ])
        );
        // Out-of-domain call to `multi` must fail statically.
        assert!(sess.eval_str("tier-port :staging").is_err());
        // REPL `needs_signature_continuation` for `name :: multi`.
        assert!(sess.needs_signature_continuation("my-fn :: multi\n"));
        assert!(!sess.needs_signature_continuation("my-fn :: multi\n    | :dev -> 8080\n"));
        assert!(!sess.needs_signature_continuation("my-fn :: multi | :dev -> 8080\n"));
        assert!(!sess.needs_signature_continuation("my-fn :: multi;"));
        assert!(sess.needs_signature_continuation("my-fn :: multi\n    | :dev ->\n"));

        // 4. Parenthesized 1-element tuples `(e1,)` across values, patterns, types, `.0`, Eq/Ord/To-String.
        let tup_res = sess
            .eval_str(
                r#"
t1 :: (Int,) = (42,)
(unpacked,) = t1
m = match (10,) do | (n,) -> n + 5 end
proj = [(10,), (20,)] |> map .0
nested = ((1,), 2)
inner-pair = ((1, 2),)
unit-one = ((),)
(
    t1.0,
    unpacked,
    m,
    proj,
    nested.0.0,
    inner-pair.0.1,
    unit-one.0,
    to-string (42,),
    compare (1,) (2,),
    (1,) == (1,),
    (1,) != (2,),
)
"#,
            )
            .expect("1-tuple suite must typecheck and evaluate");
        assert_eq!(
            tup_res,
            Data::tuple(vec![
                Data::Integer(42),
                Data::Integer(42),
                Data::Integer(15),
                Data::list(vec![Data::Integer(10), Data::Integer(20)]),
                Data::Integer(1),
                Data::Integer(2),
                Data::Unit,
                Data::string("(42,)"),
                Data::label("LT", Data::Unit),
                Data::Boolean(true),
                Data::Boolean(true),
            ])
        );

        // 5. Context-sensitive `cond do` (branching, omitted else, narrowing, `#(...)`, and `cond` variable).
        let cond_res = sess
            .eval_str(
                r#"
grade = s -> cond do
    | s >= 90 -> "A"
    | s >= 80 -> "B"
    | s >= 70 -> "C"
    | else    -> "F"
end
grades = [95, 82, 50] |> map #(cond do | % >= 90 -> "A" | % >= 80 -> "B" | else -> "F" end)
no-else = cond do | false -> () end

narrow :: Int | String -> Int
narrow = x -> cond do
    | is-int x    -> x + 1
    | is-string x -> str-len x
    | else        -> 0
end

;; `cond` as an ordinary local variable and inside `if` / `match` / `else if`.
cond = true
v1 = if cond do 1 else 2 end
v2 = if not cond do 1 else 2 end
v3 = match cond do | true -> 10 | false -> 20 end
v4 = match cond do | true -> 1 | else -> 2 end do | 1 -> :one | _ -> :other end
v5 = if cond do | false -> false | else -> true end do 100 else 200 end
v6 = if true do cond do | false -> 1 | else -> 2 end else 3 end
v7 = if false do 1 else if cond do | true -> true | else -> false end do 77 else 88 end
assert true "prelude assert uses `if not cond do`"

(grade 85, grades, no-else, narrow 41, narrow "abc", v1, v2, v3, v4, v5, v6, v7)
"#,
            )
            .expect("cond suite must typecheck and evaluate");
        assert_eq!(
            cond_res,
            Data::tuple(vec![
                Data::string("B"),
                Data::list(vec![
                    Data::string("A"),
                    Data::string("B"),
                    Data::string("F"),
                ]),
                Data::Unit,
                Data::Integer(42),
                Data::Integer(3),
                Data::Integer(1),
                Data::Integer(2),
                Data::Integer(10),
                Data::keyword("one"),
                Data::Integer(100),
                Data::Integer(2),
                Data::Integer(77),
            ])
        );
    }

    #[test]
    fn wave13b15_audit_r1_session_balance_regressions() {
        // R1-A-LOW-1: `#_; do 1` submits immediately instead of hanging waiting for `end`.
        assert!(is_balanced_input("#_; do 1"));
        assert!(!is_balanced_input("#_ do a = 1; b = 2"));
        assert!(is_balanced_input("#_ do a = 1; b = 2 end"));

        // R1-B-HIGH-3: `else if match cond do ... end do ... end do ... end` and nested
        // `else if if match cond do ... end do ... end do ... end do ... end` balance cleanly.
        assert!(is_balanced_input(
            "if false do 1 else if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do 2 else 3 end"
        ));
        assert!(is_balanced_input(
            "if false do 1 else if if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do true else false end do 2 else 3 end"
        ));
        assert!(!is_balanced_input(
            "if false do 1 else if match cond do | b -> 1 | else -> 2 end do | 1 -> true | _ -> false end do 2 else 3"
        ));

        // R1-B-LOW-1: `#_` discard between `cond do` and `|` balances cleanly in `else if`.
        assert!(is_balanced_input(
            "if false do 1 else if cond do #_ note | true -> true | else -> false end do 2 else 3 end"
        ));
        assert!(!is_balanced_input(
            "if false do 1 else if cond do #_ note | true -> true | else -> false end do 2 else 3"
        ));
    }
}
