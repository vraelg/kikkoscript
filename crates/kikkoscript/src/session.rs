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
        ast_contains_effect_or_signal, compile_session_wrapper, typecheck_ast,
        unify::{
            has_std_map_path_exports, std_map_path_module_ty, ty_mentions_std_map_path_module,
            SessionModuleSchemes, REPL_STD_MAP_PATH_SOURCE,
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
        construct::token::DoEndElseTracker,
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
                | b'%'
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
            if s.starts_with(';') {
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
            if input[i..].starts_with("#:") {
                let mut j = i + 2;
                if let Some(first) = input[j..].chars().next() {
                    if first.is_alphabetic() || first == '_' {
                        j += first.len_utf8();
                        while let Some(c) = input[j..].chars().next() {
                            if c.is_alphanumeric() || matches!(c, '_' | '-' | '.') {
                                j += c.len_utf8();
                            } else {
                                break;
                            }
                        }
                        if input[j..].starts_with('{') {
                            if !at_discard_base {
                                mark_curly_entry_non_start(&mut delim_stack);
                            }
                            delim_stack.push(BalanceFrame::Other);
                            overall_depth += 1;
                            prev_op = None;
                            prev_was_label = false;
                            prev_word = None;
                            i = j + 1;
                            continue;
                        }
                    }
                }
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
                            tracker.on_atom();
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
                            tracker.on_atom();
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
                                tracker.on_atom();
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
                    tracker.on_atom();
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
                    tracker.on_atom();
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
            let next_is_sep = rest.starts_with('\n') || rest.starts_with(';');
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
                            Some(BalanceFrame::DoEnd(tracker)) => tracker.on_do(),
                            _ => false,
                        };
                        if !is_chain {
                            mark_curly_entry_non_start(&mut delim_stack);
                            delim_stack.push(BalanceFrame::DoEnd(DoEndElseTracker::default()));
                            overall_depth += 1;
                        }
                    } else {
                        let started_with_bar = match delim_stack.pop() {
                            Some(BalanceFrame::DoEnd(closed)) => closed.started_with_bar(),
                            _ => false,
                        };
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
                            tracker.on_nested_do_end_complete(started_with_bar);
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
                    tracker.on_op(op);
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

/// Persistent incremental evaluation environment holding evaluated top-level
/// bindings, explicit `mut` tracking, and compiled compile-time macros.
#[derive(Debug, Clone)]
pub struct Session {
    values: BTreeMap<String, Data>,
    mutable_names: HashSet<String>,
    macros: MacroModule,
    /// Committed declaration prompt sources containing `type`, `trait`, `impl`,
    /// or constrained polymorphic function definitions, re-parsed into each
    /// prompt's symbol table when static trait elaboration is needed.
    decl_sources: Vec<Arc<Source>>,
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
    /// for user-defined `mod do ... end` values in the session.
    env_module_schemes: HashMap<String, SessionModuleSchemes>,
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
            adt_ctors: HashMap::new(),
            trait_bound_names: HashSet::new(),
            constrained_fn_names: HashSet::new(),
            has_persisted_contracts: false,
            env_schemes: HashMap::new(),
            env_module_schemes: HashMap::new(),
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
                session.prelude_names = session.values.keys().cloned().collect();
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
            session.prelude_names = session.values.keys().cloned().collect();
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
        self.adt_ctors.clear();
        self.trait_bound_names.clear();
        self.constrained_fn_names.clear();
        self.has_persisted_contracts = false;
        self.env_schemes.clear();
        self.env_module_schemes.clear();
        self.type_history.clear();
        self.prelude_names.clear();
        self.std_map_path_names.clear();
        self.live_fn_defs.clear();
        self.rebind_in_progress = false;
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
        use crate::construct::token::{ResIden, TokenTree};
        let Ok(tokens) = Lexer::lex(Source::source(input)) else {
            return false;
        };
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
        if name == "_"
            || ResIden::try_new(name).is_some()
            || matches!(
                name.as_str(),
                "else" | "and" | "or" | "with" | "do" | "end" | "as"
            )
        {
            return false;
        }
        if !matches!(&toks[1].item, TokenTree::Op(op, _) if op == "::") {
            return false;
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
        let mut stmts: Vec<Spanned<AST>> = Vec::new();
        let mut shadow_id = 0usize;
        let mut injected_std = false;

        for (live_fn_name, hist_src) in &self.type_history {
            let is_std_hist = is_std_source_path(&hist_src.path_display());
            if added_std.any() && is_std_hist {
                if !injected_std {
                    injected_std = true;
                    let std_toks = Lexer::lex(build_combined_std_source(combined_std))?;
                    let std_tree = Reader::read(std_toks)?;
                    let (std_expanded, std_macs) = Expander::expand_with_env(std_tree, &macro_env)?;
                    merge_macro_module(&mut macro_env, std_macs);
                    let std_parsed = Parser::parse_with_symbols(std_expanded, &mut symbols)?;
                    stmts.extend(AST::into_block_stmts(std_parsed));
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
            let parsed = Parser::parse_with_symbols(expanded, &mut symbols)?;
            stmts.extend(AST::into_block_stmts(parsed));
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
            let std_parsed = Parser::parse_with_symbols(std_expanded, &mut symbols)?;
            stmts.extend(AST::into_block_stmts(std_parsed));
        }
        let expr_tree = Reader::read(expr_toks)?;
        let (expr_expanded, _) =
            Expander::expand_with_options(expr_tree, &macro_env, false, self.allow_user_macros)?;
        let expr_ast = Parser::parse_with_symbols(expr_expanded, &mut symbols)?;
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
                    if let Some(Data::Record(std_rec)) = cached.values.get("std") {
                        for (sub_k, sub_v) in std_rec.iter() {
                            merged_std_fields
                                .entry(sub_k.clone())
                                .or_insert_with(|| sub_v.clone());
                        }
                    }
                    for (k, v) in &cached.values {
                        if k != "std"
                            && !base_prelude.values.contains_key(k)
                            && !self.values.contains_key(k)
                        {
                            self.values.insert(k.clone(), v.clone());
                            self.prelude_names.insert(k.clone());
                        }
                    }
                    for decl in &cached.decl_sources {
                        let is_base = base_prelude
                            .decl_sources
                            .iter()
                            .any(|b| b.contents == decl.contents);
                        if !is_base
                            && !self.decl_sources.iter().any(|d| d.contents == decl.contents)
                        {
                            self.decl_sources.push(Arc::clone(decl));
                        }
                    }
                    for (ctor, adt_name) in &cached.adt_ctors {
                        if !base_prelude.adt_ctors.contains_key(ctor) {
                            self.adt_ctors.insert(ctor.clone(), adt_name.clone());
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
                    if let Some(Data::Record(std_rec)) = isolated.values.get("std") {
                        for (sub_k, sub_v) in std_rec.iter() {
                            merged_std_fields
                                .entry(sub_k.clone())
                                .or_insert_with(|| sub_v.clone());
                        }
                    }
                    for (k, v) in &isolated.values {
                        if k != "std"
                            && !base_prelude.values.contains_key(k)
                            && !self.values.contains_key(k)
                        {
                            self.values.insert(k.clone(), v.clone());
                            self.prelude_names.insert(k.clone());
                        }
                    }
                    for decl in &isolated.decl_sources {
                        let is_base = base_prelude
                            .decl_sources
                            .iter()
                            .any(|b| b.contents == decl.contents);
                        if !is_base
                            && !self.decl_sources.iter().any(|d| d.contents == decl.contents)
                        {
                            self.decl_sources.push(Arc::clone(decl));
                        }
                    }
                    for (ctor, adt_name) in &isolated.adt_ctors {
                        if !base_prelude.adt_ctors.contains_key(ctor) {
                            self.adt_ctors.insert(ctor.clone(), adt_name.clone());
                        }
                    }
                    if let Some(std_macs) = isolated.macros.submodules.get("std") {
                        let entry = self
                            .macros
                            .submodules
                            .entry("std".to_string())
                            .or_default();
                        merge_macro_module(entry, std_macs.clone());
                    }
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

        let mut symbols: HashMap<String, SharedSymbol> = HashMap::new();
        let user_ast = Parser::parse_with_symbols(expanded, &mut symbols)?;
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
        let mut local_mod_type_decls: HashMap<
            String,
            HashMap<String, crate::construct::tree::TypeDecl<Spanned<AST>, SharedSymbol>>,
        > = HashMap::new();
        let mut top_level_lambda_defs: HashSet<String> = HashSet::new();
        let mut new_adt_ctors: Vec<(String, String)> = Vec::new();
        let mut new_trait_names: Vec<String> = Vec::new();
        let mut introduced_decls = false;
        let mut prompt_has_traits = false;
        let mut prompt_has_contracts = false;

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
                    if let Pattern::Symbol(sym) = unwrapped {
                        if let Some(name) = sym_to_name.get(sym) {
                            if matches!(&rhs.item, AST::Lambda(_)) {
                                top_level_lambda_defs.insert(name.clone());
                            } else if let AST::Base(Base::Module(body, _)) = &rhs.item {
                                let tds = collect_inline_module_type_decls(&body.item, &sym_to_name);
                                if !tds.is_empty() {
                                    local_mod_type_decls.insert(name.clone(), tds);
                                } else {
                                    local_mod_type_decls.remove(name);
                                }
                            } else {
                                local_mod_type_decls.remove(name);
                            }
                        }
                    }
                    let mut stmt_bound: BTreeMap<String, bool> = BTreeMap::new();
                    collect_pattern_names(&pat.item, &sym_to_name, false, &mut stmt_bound);
                    for (name, is_mut) in stmt_bound {
                        new_std_map_path_imports.remove(&name);
                        newly_bound.insert(name, is_mut);
                    }
                }
                AST::Base(Base::DeclareMut(pat, _)) => {
                    let mut stmt_bound: BTreeMap<String, bool> = BTreeMap::new();
                    collect_pattern_names(&pat.item, &sym_to_name, true, &mut stmt_bound);
                    for (name, is_mut) in stmt_bound {
                        new_std_map_path_imports.remove(&name);
                        newly_bound.insert(name, is_mut);
                    }
                }
                AST::Base(Base::Effect(_, name)) => {
                    new_std_map_path_imports.remove(name);
                    newly_bound.insert(name.clone(), false);
                }
                AST::Base(Base::EffectAlias(_, _)) => {
                    introduced_decls = true;
                }
                AST::Base(Base::Trait(decl)) => {
                    introduced_decls = true;
                    prompt_has_traits = true;
                    new_std_map_path_imports.remove(&decl.name);
                    new_trait_names.push(decl.name.clone());
                    for m in &decl.methods {
                        new_std_map_path_imports.remove(&m.name);
                        new_trait_names.push(m.name.clone());
                    }
                }
                AST::Base(Base::TypeDecl(td)) => {
                    introduced_decls = true;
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
                    introduced_decls = true;
                    prompt_has_traits = true;
                }
                AST::Base(Base::Use(spec)) => {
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
                                new_std_map_path_imports.remove(name);
                                newly_bound.insert(name.clone(), false);
                            }
                        }
                        UseItems::Named(entries) => {
                            let local_type_map = if spec.path.is_empty() {
                                local_mod_type_decls.get(&spec.root_name)
                            } else {
                                None
                            };
                            for (orig_field, local_sym) in entries {
                                if let Some(name) = sym_to_name.get(&local_sym.item) {
                                    if let Some(td) =
                                        local_type_map.and_then(|m| m.get(orig_field))
                                    {
                                        if !td.is_opaque
                                            && !matches!(
                                                td.body,
                                                TypeDeclBody::Contract { .. }
                                                    | TypeDeclBody::Record {
                                                        contract: Some(_),
                                                        ..
                                                    }
                                            )
                                        {
                                            introduced_decls = true;
                                            if let TypeDeclBody::Adt(variants) = &td.body {
                                                for v in variants {
                                                    new_adt_ctors
                                                        .push((v.name.clone(), name.clone()));
                                                }
                                            }
                                        }
                                        continue;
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
                                        new_std_map_path_imports.insert(name.clone(), k);
                                    } else {
                                        new_std_map_path_imports.remove(name);
                                    }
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

        // Re-parse persisted `type`, `trait`, `impl`, and constrained function
        // declarations directly into this prompt's `symbols` table when static
        // traits are active so SharedSymbols never alias across prompts.
        let needs_trait_context = prompt_has_traits
            || !self.trait_bound_names.is_empty()
            || self.has_persisted_contracts;
        let mut hist_type_decls: Vec<Spanned<AST>> = Vec::new();
        let mut hist_trait_and_impl_decls: Vec<Spanned<AST>> = Vec::new();
        if needs_trait_context && !self.decl_sources.is_empty() {
            let mut hist_impl_counter = 0usize;
            let mut hist_contract_counter = 0usize;
            for decl_src in &self.decl_sources {
                let d_toks = Lexer::lex(Arc::clone(decl_src))?;
                let d_tree = Reader::read(d_toks)?;
                let (d_expanded, _) = Expander::expand_with_env(d_tree, &self.macros)?;
                let d_ast = Parser::parse_with_symbols(d_expanded, &mut symbols)?;
                let d_stmts = AST::into_block_stmts(d_ast);
                let d_sym_to_name: HashMap<SharedSymbol, String> =
                    symbols.iter().map(|(k, v)| (*v, k.clone())).collect();
                let mut d_mod_type_decls: HashMap<
                    String,
                    HashMap<String, crate::construct::tree::TypeDecl<Spanned<AST>, SharedSymbol>>,
                > = HashMap::new();
                for s in d_stmts {
                    if matches!(
                        s.item,
                        AST::Base(Base::TypeDecl(_) | Base::Impl(_))
                    ) {
                        let s_span = s.span;
                        match s.item.into_parts() {
                            crate::construct::tree::AstParts::Base(Base::TypeDecl(mut td)) => {
                                if let TypeDeclBody::Contract {
                                    ref mut check_sym,
                                    ref mut check_field_name,
                                    ..
                                } = td.body
                                {
                                    let uniq_name = format!(
                                        "__contract_{}_hist_{}",
                                        td.name, hist_contract_counter
                                    );
                                    hist_contract_counter += 1;
                                    *check_sym = intern_sym(&mut symbols, &uniq_name);
                                    *check_field_name = uniq_name;
                                    hist_trait_and_impl_decls
                                        .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s_span));
                                } else if let TypeDeclBody::Record {
                                    contract: Some(ref mut c),
                                    ..
                                } = td.body
                                {
                                    let uniq_name = format!(
                                        "__contract_{}_hist_{}",
                                        td.name, hist_contract_counter
                                    );
                                    hist_contract_counter += 1;
                                    c.check_sym = intern_sym(&mut symbols, &uniq_name);
                                    c.check_field_name = uniq_name;
                                    hist_trait_and_impl_decls
                                        .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s_span));
                                } else {
                                    hist_type_decls
                                        .push(Spanned::new(AST::Base(Base::TypeDecl(td)), s_span));
                                }
                            }
                            crate::construct::tree::AstParts::Base(Base::Impl(mut imp)) => {
                                let uniq_name = format!(
                                    "__impl_{}_hist_{}",
                                    imp.trait_name, hist_impl_counter
                                );
                                hist_impl_counter += 1;
                                imp.dict_sym = intern_sym(&mut symbols, &uniq_name);
                                imp.dict_field_name = uniq_name;
                                hist_trait_and_impl_decls
                                    .push(Spanned::new(AST::Base(Base::Impl(imp)), s_span));
                            }
                            _ => unreachable!(),
                        }
                        continue;
                    }
                    match &s.item {
                        AST::Base(Base::Trait(_)) => hist_trait_and_impl_decls.push(s),
                        AST::Base(Base::Assign(pat, rhs)) => {
                            let mut unwrapped = &pat.item;
                            while let Pattern::Typed(inner, _) = unwrapped {
                                unwrapped = &inner.item;
                            }
                            if let Pattern::Symbol(psym) = unwrapped {
                                if let Some(name) = d_sym_to_name.get(psym) {
                                    if let AST::Base(Base::Module(body, _)) = &rhs.item {
                                        let tds = collect_inline_module_type_decls(
                                            &body.item,
                                            &d_sym_to_name,
                                        );
                                        if !tds.is_empty() {
                                            d_mod_type_decls.insert(name.clone(), tds);
                                        } else {
                                            d_mod_type_decls.remove(name);
                                        }
                                    } else {
                                        d_mod_type_decls.remove(name);
                                    }
                                    if self.constrained_fn_names.contains(name)
                                        && !top_level_lambda_defs.contains(name)
                                    {
                                        hist_trait_and_impl_decls.push(s);
                                    }
                                }
                            }
                        }
                        AST::Base(Base::Use(spec)) if spec.path.is_empty() => {
                            if let (UseItems::Named(entries), Some(mod_tds)) =
                                (&spec.items, d_mod_type_decls.get(&spec.root_name))
                            {
                                for (orig_field, local_sym) in entries {
                                    if let (Some(td), Some(local_name)) = (
                                        mod_tds.get(orig_field),
                                        d_sym_to_name.get(&local_sym.item),
                                    ) {
                                        if !td.is_opaque
                                            && !matches!(
                                                td.body,
                                                TypeDeclBody::Contract { .. }
                                                    | TypeDeclBody::Record {
                                                        contract: Some(_),
                                                        ..
                                                    }
                                            )
                                        {
                                            let mut imported_td = td.clone();
                                            imported_td.name = local_name.clone();
                                            hist_type_decls.push(Spanned::new(
                                                AST::Base(Base::TypeDecl(Box::new(imported_td))),
                                                s.span.clone(),
                                            ));
                                        }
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
        //     <persisted type decls>
        //     <unpack persisted bindings>
        //     <persisted trait/impl/constrained fn decls>
        //     <user statements>
        //     (__repl_result, { <updated bindings> })
        // }`
        let env_sym = intern_sym(&mut symbols, "__repl_env");
        let res_sym = intern_sym(&mut symbols, "__repl_result");

        let mut wrapper_stmts: Vec<Spanned<AST>> = Vec::new();
        wrapper_stmts.extend(hist_type_decls);
        let prelude_pat_span =
            crate::common::Span::point(&crate::prelude::prelude_source(), 0);
        let repl_std_map_path_span = if self.std_map_path_names.is_empty() {
            None
        } else {
            Some(crate::common::Span::point(
                &Source::builtin_std("", REPL_STD_MAP_PATH_SOURCE),
                0,
            ))
        };
        for name in self.values.keys() {
            // Skip pre-loading names redefined as top-level functions or
            // re-injected as static traits/constrained functions.
            if top_level_lambda_defs.contains(name)
                || (needs_trait_context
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
                    .clone()
                    .expect("repl_std_map_path_span initialized when std_map_path_names non-empty")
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
        wrapper_stmts.extend(hist_trait_and_impl_decls);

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

        let loaded_std = self.loaded_std_needs();
        let needs_typecheck = needs_trait_context
            || prompt_has_effects_or_signals
            || !self.env_schemes.is_empty()
            || !self.env_module_schemes.is_empty()
            || !self.std_map_path_names.is_empty()
            || loaded_std.any();
        let mut global_tys = BTreeMap::new();
        let mut std_bundle_iface = None;
        let mut env_module_schemes_storage = None;
        let effective_env_module_schemes = if needs_typecheck && !self.std_map_path_names.is_empty()
        {
            let mut map = self.env_module_schemes.clone();
            map.insert(
                "__repl_env".to_string(),
                SessionModuleSchemes {
                    schemes: HashMap::new(),
                    nested: HashMap::new(),
                    std_map_path_exports: self.std_map_path_names.clone(),
                    truncated_opaque: false,
                },
            );
            env_module_schemes_storage.insert(map)
        } else {
            &self.env_module_schemes
        };
        if needs_typecheck {
            global_tys.insert(
                "__repl_env".to_string(),
                infer_session_env_ty(
                    &self.values,
                    &self.adt_ctors,
                    &self.env_module_schemes,
                    self.prelude_names.contains("std"),
                ),
            );
            if loaded_std.any() {
                let std_mods = crate::prelude::cached_std_modules(loaded_std);
                std_bundle_iface = Some(crate::prelude::build_std_bundle_interface(&std_mods));
            }
        }
        let (outer_lambda, newly_constrained, extracted_schemes) = compile_session_wrapper(
            wrapper_stmts,
            export_names,
            env_sym,
            res_sym,
            user_span.clone(),
            symbols,
            &global_tys,
            &self.env_schemes,
            effective_env_module_schemes,
            std_bundle_iface.as_ref(),
            float_spans,
            needs_typecheck,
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

        let mut newly_constrained_user: Vec<String> = Vec::new();
        for cname in newly_constrained {
            if newly_bound.contains_key(&cname) {
                newly_constrained_user.push(cname);
            }
        }
        for (ctor, adt) in new_adt_ctors {
            self.adt_ctors.insert(ctor, adt);
        }
        for tname in new_trait_names {
            self.trait_bound_names.insert(tname);
        }
        if prompt_has_contracts {
            self.has_persisted_contracts = true;
        }
        let had_decl_to_persist = introduced_decls || !newly_constrained_user.is_empty();
        for cname in newly_constrained_user {
            self.constrained_fn_names.insert(cname);
        }
        if had_decl_to_persist {
            self.decl_sources.push(Arc::clone(&source));
        }

        let introduced_bindings =
            !newly_bound.is_empty() || !new_macros.is_empty() || introduced_decls;
        let pure_live_fn_name = if single_stmt
            && top_level_lambda_defs.len() == 1
            && newly_bound.len() == 1
            && !had_decl_to_persist
            && new_macros.is_empty()
            && !newly_bound.values().next().copied().unwrap_or(true)
        {
            top_level_lambda_defs.iter().next().cloned()
        } else {
            None
        };
        for (k, v) in updated_map.iter() {
            if !self.constrained_fn_names.contains(k) {
                self.values.insert(k.clone(), v.clone());
            }
        }
        let rebound_names: Vec<String> = newly_bound.keys().cloned().collect();
        for (name, is_mut) in newly_bound {
            self.prelude_names.remove(&name);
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
            } else if let Some(&kind) = new_std_map_path_imports.get(&name) {
                self.std_map_path_names.insert(name.clone(), kind);
            } else {
                self.std_map_path_names.remove(&name);
            }
            self.env_schemes.remove(&name);
            self.env_module_schemes.remove(&name);
            if is_mut {
                self.mutable_names.insert(name);
            } else {
                self.mutable_names.remove(&name);
            }
        }
        for (name, scheme) in extracted_schemes.value_schemes {
            let keep_mut_opaque = self.mutable_names.contains(&name)
                && ty_mentions_std_map_path_module(&scheme.ty);
            if (!self.mutable_names.contains(&name) || keep_mut_opaque)
                && !self.constrained_fn_names.contains(&name)
            {
                self.env_schemes.insert(name, scheme);
            }
        }
        for (name, mod_schemes) in extracted_schemes.module_schemes {
            if !self.mutable_names.contains(&name) && !self.constrained_fn_names.contains(&name) {
                self.env_module_schemes.insert(name, mod_schemes);
            }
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

fn collect_inline_module_type_decls(
    body: &AST,
    sym_to_name: &HashMap<SharedSymbol, String>,
) -> HashMap<String, crate::construct::tree::TypeDecl<Spanned<AST>, SharedSymbol>> {
    let mut type_decls = HashMap::new();
    let mut runtime_names = HashSet::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        match cur {
            AST::Base(Base::Block(xs)) => {
                for stmt in xs {
                    stack.push(&stmt.item);
                }
            }
            AST::Base(Base::TypeDecl(td)) => {
                type_decls.insert(td.name.clone(), (**td).clone());
            }
            AST::Base(Base::Assign(pat, _)) | AST::Base(Base::DeclareMut(pat, _)) => {
                let mut names = BTreeMap::new();
                collect_pattern_names(&pat.item, sym_to_name, false, &mut names);
                runtime_names.extend(names.into_keys());
            }
            AST::Base(Base::Effect(_, name)) => {
                runtime_names.insert(name.clone());
            }
            AST::Base(Base::Trait(decl)) => {
                runtime_names.insert(decl.name.clone());
                for m in &decl.methods {
                    runtime_names.insert(m.name.clone());
                }
            }
            _ => {}
        }
    }
    for rn in runtime_names {
        type_decls.remove(&rn);
    }
    type_decls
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
) -> Ty {
    let mut fields = BTreeMap::new();
    for (name, val) in values {
        let ty = if let Some(smods) = env_module_schemes.get(name) {
            infer_module_data_template_ty(val, adt_ctors, smods)
        } else if has_builtin_std && name == "std" {
            infer_std_root_template_ty(val, adt_ctors)
        } else {
            infer_data_template_ty(val, adt_ctors)
        };
        fields.insert(name.clone(), ty);
    }
    Ty::Record(FieldRow::from_fields(fields, None))
}

fn infer_module_data_template_ty(
    data: &Data,
    adt_ctors: &HashMap<String, String>,
    smods: &SessionModuleSchemes,
) -> Ty {
    if smods.truncated_opaque || has_std_map_path_exports(&smods.std_map_path_exports) {
        return std_map_path_module_ty();
    }
    if let Data::Record(map) = data {
        let mut fields = BTreeMap::new();
        for (k, v) in map.iter() {
            let fty = if let Some(sub) = smods.nested.get(k) {
                infer_module_data_template_ty(v, adt_ctors, sub)
            } else {
                infer_data_template_ty(v, adt_ctors)
            };
            fields.insert(k.clone(), fty);
        }
        Ty::Record(FieldRow::from_fields(fields, None))
    } else {
        infer_data_template_ty(data, adt_ctors)
    }
}

fn infer_std_root_template_ty(
    data: &Data,
    adt_ctors: &HashMap<String, String>,
) -> Ty {
    if let Data::Record(map) = data {
        let mut fields = BTreeMap::new();
        for (k, v) in map.iter() {
            let fty = if k == "map" {
                std_map_path_module_ty()
            } else {
                infer_data_template_ty(v, adt_ctors)
            };
            fields.insert(k.clone(), fty);
        }
        Ty::Record(FieldRow::from_fields(fields, None))
    } else {
        infer_data_template_ty(data, adt_ctors)
    }
}

fn infer_data_template_ty(data: &Data, adt_ctors: &HashMap<String, String>) -> Ty {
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
                .map(|e| infer_data_template_ty(e, adt_ctors))
                .collect(),
        ),
        Data::List(elems) => {
            let elem_ty = elems
                .first()
                .map(|e| infer_data_template_ty(e, adt_ctors))
                .unwrap_or(Ty::Var(TyVarId(0)));
            Ty::List(Box::new(elem_ty))
        }
        Data::Map(entries) => {
            let (k_ty, v_ty) = entries
                .iter()
                .next()
                .map(|(k, v)| {
                    (
                        infer_data_template_ty(k, adt_ctors),
                        infer_data_template_ty(v, adt_ctors),
                    )
                })
                .unwrap_or((Ty::Var(TyVarId(0)), Ty::Var(TyVarId(0))));
            Ty::Map(Box::new(k_ty), Box::new(v_ty))
        }
        Data::Set(elems) => {
            let elem_ty = elems
                .iter()
                .next()
                .map(|e| infer_data_template_ty(e, adt_ctors))
                .unwrap_or(Ty::Var(TyVarId(0)));
            Ty::Set(Box::new(elem_ty))
        }
        Data::Record(map) => {
            let fields = map
                .iter()
                .map(|(k, v)| (k.clone(), infer_data_template_ty(v, adt_ctors)))
                .collect();
            Ty::Record(FieldRow::from_fields(fields, None))
        }
        Data::Label(lbl) => {
            if let Some(adt_name) = adt_ctors.get(lbl.0.as_str()) {
                Ty::Named(adt_name.clone(), Vec::new())
            } else {
                Ty::Var(TyVarId(0))
            }
        }
        Data::Effect(eff) => Ty::EffectHandle {
            tag: crate::common::EffectTag {
                id: eff.0.raw().max(100),
                name: eff.1.clone(),
            },
            arg: Box::new(Ty::Var(TyVarId(0))),
            ret: Box::new(Ty::Var(TyVarId(0))),
        },
        _ => Ty::Var(TyVarId(0)),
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
            "Record {\n    start,\n    end ; trailing note\n}",
            "Record {\n    do ; trailing note\n}",
            "record Span = { do :: Int, end :: Int }",
            "do = 1",
            "end = 2",
            "actions A for G do\n    end = _ -> 1\nend",
            "{ do = do 1 end, end = do 2 end }",
            "#{ do 1 end }",
            "#:ns{ :k do 1 end }",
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
            "#:ns{ :k do 1",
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

        // A label on a preceding line (with or without a trailing `;` comment)
        // does not make a `{` on the next line a nominal record constructor.
        assert!(!is_balanced_input("x = None\n{ do }"));
        assert!(!is_balanced_input("x = None ; comment\n{ do }"));

        // A trailing `.` operator on a preceding line (or before a `;` comment)
        // does not exempt `do` on the next line from opening a block.
        assert!(!is_balanced_input("r.\ndo 1\n"));
        assert!(!is_balanced_input("r. ; comment\ndo 1\n"));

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
        // real `;` line comments still skip to end of line.
        assert!(Lexer::lex(Source::source("do\n    #; end\n")).is_err());
        assert!(is_balanced_input("do\n    #; end\n"));
        assert!(is_balanced_input("do\n    #; end\n    1\n"));
        assert!(is_balanced_input("#; end"));
        assert!(!is_balanced_input("do\n    ; end\n    1\n"));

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
            "#_ ; comment\n(1 + 2",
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
        //    (`m = mod do @pub use std.map.{ get-in } end`) preserve path-fn
        //    metadata and exclude path fns from structural records across prompts.
        {
            let mut sess = Session::with_prelude().expect("prelude session");
            sess.eval_str("use std.map as sm")
                .expect("module alias `use std.map as sm` must succeed");
            sess.eval_str(
                "m = mod do\n\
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
                "m = mod do\n\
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
            let mut src = String::from("m0 = mod do\n    @pub use std.map.{ get-in }\nend\n");
            for i in 0..34 {
                src.push_str(&format!(
                    "m{} = mod do\n    @pub {{ sub }}\n    sub = m{}\nend\n",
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
}
