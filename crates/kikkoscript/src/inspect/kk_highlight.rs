//! Canonical KikkoScript-in-KikkoScript syntax highlighting engine.
//!
//! Embeds the self-hosted Raku S05 grammar from `src/kk-highlight.kk` and builds
//! a pre-indexed, Hybrid LTM-DFA [`CompiledGrammar`] directly from its rules so
//! `kk lsp`, `kk repl`, and `kk doc` start instantly without booting `prelude.kk`
//! or the bytecode VM. Unit tests verify exact rule-for-rule and span-for-span
//! parity against evaluating [`KK_HIGHLIGHT_GRAMMAR_SOURCE`] through `Host`.
//!
//! Works under `#![no_std] + alloc` with zero external dependencies and bounded
//! step and memory budgets.

use crate::{
    common::regex::{
        flatten_non_overlapping, CompiledGrammar, GrammarOptions, IncrementalHighlighter,
        RegexFlags, RegexProgram, RuleId, TransitionTarget,
    },
    compat::*,
};

use super::semantic::{
    SemanticTokenInfo, MOD_DOCUMENTATION, MOD_READONLY, TOK_COMMENT, TOK_ENUM_MEMBER, TOK_KEYWORD,
    TOK_NUMBER, TOK_OPERATOR, TOK_PARAMETER, TOK_REGEXP, TOK_STRING, TOK_TYPE, TOK_VARIABLE,
};

#[cfg(feature = "std")]
use std::sync::OnceLock;

/// Canonical KK-in-KK highlight grammar source (`grammar KK-Highlight do ... end`).
pub const KK_HIGHLIGHT_GRAMMAR_SOURCE: &str = include_str!("../kk-highlight.kk");

/// Default step budget per highlighting call (bounds worst-case CPU on broken or
/// adversarial inputs).
pub const DEFAULT_HIGHLIGHT_STEP_BUDGET: usize = 2_000_000;

/// Default allocation budget per highlighter VM run (bytes).
pub const DEFAULT_HIGHLIGHT_MAX_ALLOC_BYTES: usize = 4 * 1024 * 1024;

/// Maximum single-line byte length accepted by the highlighter VM.
pub const DEFAULT_HIGHLIGHT_MAX_LINE_BYTES: usize = 1024 * 1024;

/// Maximum document byte size accepted by incremental semantic-token
/// highlighting before bailing out gracefully (2 MiB).
pub const MAX_HIGHLIGHT_DOC_BYTES: usize = 2 * 1024 * 1024;

/// Maximum document line count accepted by incremental semantic-token
/// highlighting before bailing out gracefully.
pub const MAX_HIGHLIGHT_DOC_LINES: usize = 100_000;

/// Maximum document byte size highlighted in full by [`highlight_kk_ansi`] and
/// [`highlight_kk_html`] before falling back cleanly to unhighlighted output.
pub const MAX_HIGHLIGHT_RENDER_BYTES: usize = 512 * 1024;

/// Hard upper bound on semantic tokens returned by a single range highlight call.
pub const MAX_HIGHLIGHT_SEMANTIC_TOKENS: usize = 250_000;

const HIGHLIGHT_COMPILE_STEP_BUDGET: usize = 5_000_000;
const HIGHLIGHT_COMPILE_ALLOC_BUDGET: usize = 8 * 1024 * 1024;
const HIGHLIGHT_MAX_LOOKBEHIND_BYTES: usize = 64;

const KEYWORD_PATTERN: &str = concat!(
    "[ 'if-let' | 'if-not' | 'if' | 'else' | 'cond' <!after [ '.' | 'match' \\h+ ] 'cond'> <?before \\h+ 'do' <!before <alnum> | '_' | '-' <alnum>> \\s+ '|'> | 'cond' <!after [ '.' | [ 'match' | 'if' | 'if-not' | 'when' | 'unless' | 'while' | 'and' | 'or' ] [ \\h+ 'not' ]? \\h+ ] 'cond'> <?before \\h+ 'do' <!before <alnum> | '_' | '-' <alnum>> \\h* [ ';;' | $$ ]>",
    " | 'when-match' | 'when-pipe'",
    " | 'when' | 'some-pipe' | 'unless' | 'do' | 'end' | 'match'",
    " | 'with' | 'for' | 'in' | 'while' | 'where' | 'module' | 'use'",
    " | 'type' | 'record' | 'opaque' | 'trait' | 'impl' | 'effect'",
    " | 'can' | 'handle' | 'handler' | 'on-effect' | 'on-raise'",
    " | 'on-warn' | 'on-restart' | 'raise' | 'warn' | 'restart'",
    " | 'resume' | 'defer' | 'mut' | 'macro' | 'quote' | 'grammar'",
    " | 'actions' | 'proto' | 'multi' | 'token' | 'rule' | 'regex'",
    " | 'and' | 'or' | 'mod' | 'rem' | 'not' | 'as' | 'is' | '@pub' ] >> <!before '-' <alnum>>"
);

const OP_PATTERN: &str = concat!(
    "'|?>' | '..=' | '|>' | '->' | '=>' | '::' | ':=' | '~~' | '++'",
    " | '..' | '==' | '!=' | '<=' | '>=' | '**' | <[=<>~+*/|&.-]>"
);

const RX_ADHOC_PATTERN: &str = concat!(
    "'/' [ '\\\\' \\N | <-[\\x20\\t\\r\\n;/\\\\]> ]",
    " <!after [ <alnum> | ')' | ']' | '}' | '%' ] '/' [ '\\\\' \\N | \\N ]>",
    " [ '\\\\' \\N | '\\'' [ '\\\\' \\N | <-['\\\\\\n]> ]* '\\'' | <-[/\\\\\\n]> ]* '/'?"
);

fn build_kk_highlight_grammar() -> Arc<CompiledGrammar> {
    let flags = RegexFlags {
        ratchet: true,
        ascii: true,
        ..RegexFlags::default()
    };

    let mut rules: BTreeMap<String, Arc<RegexProgram>> = BTreeMap::new();

    let plain_rules: &[(&str, &str)] = &[
        ("esc", r"'\\' \N"),
        ("fallback", r"\N"),
        ("tok", "<*> || <fallback>"),
    ];
    for &(name, pat) in plain_rules {
        let prog = RegexProgram::compile(pat, flags)
            .expect("built-in KK-Highlight plain rule must compile");
        rules.insert(name.to_string(), Arc::new(prog));
    }

    let sym_rules: &[(&str, &str)] = &[
        ("shebang", r"'#!' \N*"),
        ("doc-comment", r"';;;' \N*"),
        ("comment", r"';;' [ <-[;\n]> \N* ]?"),
        ("discard", "'#_'"),
        ("dheredoc-open", r#"'"""' '"'*"#),
        ("sheredoc-open", r"'\'\'\'' '\''*"),
        ("str", r#"'"' [ <esc> | <-["\\\n]> ]* [ '"' | '\\' ]?"#),
        ("raw-str", r"'\'' [ '\\' <['\\]> | <-['\n]> ]* '\''?"),
        ("rx-adhoc", RX_ADHOC_PATTERN),
        ("bool", "[ 'true' | 'false' ] >> <!before '-' <alnum>>"),
        ("keyword", KEYWORD_PATTERN),
        ("placeholder", "'%' <digit>*"),
        (
            "kw-sym",
            "':' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* [ '.' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* ]* [ '/' <[a..z A..Z _]> [ '-' <alnum> | <alnum> | '_' ]* ]?",
        ),
        ("label", "<[A..Z]> [ '-' <alnum> | <alnum> | '_' ]*"),
        ("num-hex", "'0' <[xX]> <xdigit> [ '_' | <xdigit> ]*"),
        ("num-bin", "'0' <[bB]> <[01]> [ '_' | <[01]> ]*"),
        ("num-oct", "'0' <[oO]> <[0..7]> [ '_' | <[0..7]> ]*"),
        ("num-dec", "'0' <[dD]> <digit> [ '_' | <digit> ]*"),
        (
            "num",
            "<digit> [ '_' | <digit> ]* [ '.' <digit> [ '_' | <digit> ]* ]? [ <[eE]> <[+-]>? <digit> [ '_' | <digit> ]* ]?",
        ),
        ("op", OP_PATTERN),
        ("ident", "<[a..z _]> [ '-' <alnum> | <alnum> | '_' ]*"),
        ("punct", r"<[(){}\[\],;@#]>"),
        ("ws", "<space>+"),
    ];
    for &(sym, pat) in sym_rules {
        let rule_name = format!("tok:sym<{}>", sym);
        let prog = RegexProgram::compile_with_sym(pat, flags, Some(sym))
            .expect("built-in KK-Highlight multi rule must compile");
        rules.insert(rule_name, Arc::new(prog));
    }

    let param_rules: &[(&str, &str)] = &[
        ("dheredoc-close", r#"$delim '"'*"#),
        ("dheredoc-body", r"[ <!before $delim> [ <esc> | \N ] ]+"),
        ("in-dheredoc", "<dheredoc-close($delim)> || <dheredoc-body($delim)>"),
        ("sheredoc-close", r"$delim '\''*"),
        ("sheredoc-body", r"[ <!before $delim> \N ]+"),
        ("in-sheredoc", "<sheredoc-close($delim)> || <sheredoc-body($delim)>"),
    ];
    for &(name, pat) in param_rules {
        let prog = RegexProgram::compile_with_params(pat, flags, &["delim"])
            .expect("built-in KK-Highlight heredoc rule must compile");
        rules.insert(name.to_string(), Arc::new(prog));
    }

    let mut step_budget = HIGHLIGHT_COMPILE_STEP_BUDGET;
    let compiled = CompiledGrammar::compile_budgeted_bounded(
        rules,
        &mut step_budget,
        HIGHLIGHT_COMPILE_ALLOC_BUDGET,
    )
    .expect("built-in KK-Highlight grammar must compile cleanly");
    Arc::new(compiled)
}

/// Returns the canonical compiled `KK-Highlight` grammar, lazily initialized
/// once per process under `std` (and built directly under `no_std`).
pub fn kk_highlight_grammar() -> Arc<CompiledGrammar> {
    #[cfg(feature = "std")]
    {
        static KK_HIGHLIGHT_GRAMMAR: OnceLock<Arc<CompiledGrammar>> = OnceLock::new();
        Arc::clone(KK_HIGHLIGHT_GRAMMAR.get_or_init(build_kk_highlight_grammar))
    }
    #[cfg(not(feature = "std"))]
    {
        build_kk_highlight_grammar()
    }
}

/// Constructs an [`IncrementalHighlighter`] configured for KikkoScript with
/// parameterized multi-line heredoc mode transitions (`"""..."""`, `'''...'''`,
/// and arbitrary `N >= 3` quote runs) and transparent wrapper/whitespace rules.
pub fn new_kk_highlighter() -> IncrementalHighlighter {
    new_kk_highlighter_with_grammar(kk_highlight_grammar())
}

fn new_kk_highlighter_with_grammar(grammar: Arc<CompiledGrammar>) -> IncrementalHighlighter {
    let tok = grammar.rule_id("tok").expect("KK-Highlight missing `tok`");
    let dopen = grammar
        .rule_id("tok:sym<dheredoc-open>")
        .expect("KK-Highlight missing `tok:sym<dheredoc-open>`");
    let dclose = grammar
        .rule_id("dheredoc-close")
        .expect("KK-Highlight missing `dheredoc-close`");
    let in_d = grammar
        .rule_id("in-dheredoc")
        .expect("KK-Highlight missing `in-dheredoc`");
    let sopen = grammar
        .rule_id("tok:sym<sheredoc-open>")
        .expect("KK-Highlight missing `tok:sym<sheredoc-open>`");
    let sclose = grammar
        .rule_id("sheredoc-close")
        .expect("KK-Highlight missing `sheredoc-close`");
    let in_s = grammar
        .rule_id("in-sheredoc")
        .expect("KK-Highlight missing `in-sheredoc`");
    let ws = grammar
        .rule_id("tok:sym<ws>")
        .expect("KK-Highlight missing `tok:sym<ws>`");
    let fallback = grammar
        .rule_id("fallback")
        .expect("KK-Highlight missing `fallback`");

    let opts = GrammarOptions {
        max_depth: 64,
        max_steps: DEFAULT_HIGHLIGHT_STEP_BUDGET,
        max_bytes: DEFAULT_HIGHLIGHT_MAX_LINE_BYTES,
        max_alloc_bytes: DEFAULT_HIGHLIGHT_MAX_ALLOC_BYTES,
        max_lookbehind_bytes: Some(HIGHLIGHT_MAX_LOOKBEHIND_BYTES),
    };

    IncrementalHighlighter::new(grammar, tok, opts)
        .with_transition(
            dopen,
            TransitionTarget::PushCaptureParam {
                target_rule: in_d,
                strip_prefix_bytes: 0,
                strip_suffix_bytes: 0,
            },
        )
        .with_transition(dclose, TransitionTarget::Pop)
        .with_transition(
            sopen,
            TransitionTarget::PushCaptureParam {
                target_rule: in_s,
                strip_prefix_bytes: 0,
                strip_suffix_bytes: 0,
            },
        )
        .with_transition(sclose, TransitionTarget::Pop)
        .with_transparent_rules(&[tok, ws, fallback, in_d, in_s])
}

/// Maps a `KK-Highlight` rule name to the corresponding LSP semantic token type
/// index in [`super::SEMANTIC_TOKEN_TYPES`].
pub fn kk_rule_to_semantic_token(rule: &str) -> Option<u32> {
    match rule {
        "tok:sym<doc-comment>"
        | "tok:sym<comment>"
        | "tok:sym<shebang>"
        | "tok:sym<discard>" => Some(TOK_COMMENT),
        "tok:sym<str>"
        | "tok:sym<raw-str>"
        | "tok:sym<dheredoc-open>"
        | "tok:sym<sheredoc-open>"
        | "dheredoc-body"
        | "dheredoc-close"
        | "sheredoc-body"
        | "sheredoc-close"
        | "esc" => Some(TOK_STRING),
        "tok:sym<rx-adhoc>" => Some(TOK_REGEXP),
        "tok:sym<keyword>" | "tok:sym<bool>" => Some(TOK_KEYWORD),
        "tok:sym<kw-sym>" => Some(TOK_ENUM_MEMBER),
        "tok:sym<placeholder>" => Some(TOK_PARAMETER),
        "tok:sym<label>" => Some(TOK_TYPE),
        "tok:sym<num-hex>"
        | "tok:sym<num-bin>"
        | "tok:sym<num-oct>"
        | "tok:sym<num-dec>"
        | "tok:sym<num>" => Some(TOK_NUMBER),
        "tok:sym<op>" => Some(TOK_OPERATOR),
        "tok:sym<ident>" => Some(TOK_VARIABLE),
        _ => None,
    }
}

fn kk_rule_to_semantic_modifiers(rule: &str) -> u32 {
    match rule {
        "tok:sym<doc-comment>" => MOD_DOCUMENTATION,
        "tok:sym<bool>" | "tok:sym<kw-sym>" => MOD_READONLY,
        _ => 0,
    }
}

/// Splits `source` into `(clean_line, line_ending)` pairs without copying so
/// highlights preserve exact `\r\n` vs `\n` and trailing-newline structure.
fn split_lines_preserving_endings(source: &str) -> Vec<(&str, &str)> {
    if source.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let bytes = source.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\n' {
            if i > start && bytes[i - 1] == b'\r' {
                out.push((&source[start..i - 1], &source[i - 1..=i]));
            } else {
                out.push((&source[start..i], &source[i..=i]));
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < bytes.len() {
        out.push((&source[start..], ""));
    }
    out
}

/// Returns `Some(line_count)` (matching `source.split('\n').count()`) if
/// `source` is within [`MAX_HIGHLIGHT_DOC_BYTES`] and
/// [`MAX_HIGHLIGHT_DOC_LINES`], or `None` immediately once either cap is
/// exceeded without allocating a line vector.
pub fn highlight_doc_line_count_within_cap(source: &str) -> Option<usize> {
    if source.len() > MAX_HIGHLIGHT_DOC_BYTES {
        return None;
    }
    let mut lines = 1usize;
    for &b in source.as_bytes() {
        if b == b'\n' {
            lines += 1;
            if lines > MAX_HIGHLIGHT_DOC_LINES {
                return None;
            }
        }
    }
    Some(lines)
}

/// Highlights lines `start_line..end_line_excl` of `source` via the canonical
/// `KK-Highlight` grammar into sorted, non-overlapping UTF-16 LSP
/// [`SemanticTokenInfo`] items with bounded step and allocation budgets.
///
/// Reuses `highlighter` when provided (preserving per-line `LexerState`
/// checkpoints across edits for multi-line heredocs), or allocates a fresh
/// [`IncrementalHighlighter`] when `None`.
pub fn highlight_kk_range_semantic_tokens(
    source: &str,
    start_line: usize,
    end_line_excl: usize,
    highlighter: Option<&mut IncrementalHighlighter>,
) -> Vec<SemanticTokenInfo> {
    highlight_kk_range_semantic_tokens_budgeted(
        source,
        start_line,
        end_line_excl,
        highlighter,
        DEFAULT_HIGHLIGHT_STEP_BUDGET,
    )
}

fn highlight_kk_range_semantic_tokens_budgeted(
    source: &str,
    start_line: usize,
    end_line_excl: usize,
    highlighter: Option<&mut IncrementalHighlighter>,
    mut step_budget: usize,
) -> Vec<SemanticTokenInfo> {
    if source.is_empty() || start_line >= end_line_excl {
        return Vec::new();
    }

    let Some(total_lines) = highlight_doc_line_count_within_cap(source) else {
        return Vec::new();
    };
    let top = start_line.min(total_lines);
    let bot = end_line_excl.min(total_lines);
    if top >= bot {
        return Vec::new();
    }

    let mut lines = Vec::with_capacity(total_lines);
    lines.extend(
        source
            .split('\n')
            .map(|l| l.strip_suffix('\r').unwrap_or(l)),
    );

    let mut owned_hl;
    let hl: &mut IncrementalHighlighter = match highlighter {
        Some(h) => h,
        None => {
            owned_hl = new_kk_highlighter();
            &mut owned_hl
        }
    };

    let Ok(vp) = hl.highlight_viewport(total_lines, top, bot, |i| lines[i], &mut step_budget)
    else {
        return Vec::new();
    };

    let grammar = Arc::clone(hl.grammar());
    let mut out: Vec<SemanticTokenInfo> = Vec::new();

    for lh in &vp.lines {
        if out.len() >= MAX_HIGHLIGHT_SEMANTIC_TOKENS {
            break;
        }
        let Some(&line) = lines.get(lh.line_index) else {
            continue;
        };
        if line.is_empty() || lh.spans.is_empty() {
            continue;
        }
        let flat = flatten_non_overlapping(&lh.spans, |rid: RuleId| {
            let name = grammar.rule_name(rid)?;
            let ty = kk_rule_to_semantic_token(name)?;
            let mods = kk_rule_to_semantic_modifiers(name);
            Some((mods << 8) | (ty & 0xFF))
        });

        let line_u32 = u32::try_from(lh.line_index).unwrap_or(u32::MAX);
        let line_is_ascii = line.is_ascii();
        let mut prev_byte = 0usize;
        let mut prev_u16 = 0usize;

        for (scope, range) in flat {
            if out.len() >= MAX_HIGHLIGHT_SEMANTIC_TOKENS {
                break;
            }
            let s = range.start.min(line.len());
            let e = range.end.min(line.len());
            if s >= e || !line.is_char_boundary(s) || !line.is_char_boundary(e) {
                continue;
            }
            let (start_char, length) = if line_is_ascii {
                (s, e - s)
            } else {
                if s >= prev_byte {
                    prev_u16 += line[prev_byte..s]
                        .chars()
                        .map(char::len_utf16)
                        .sum::<usize>();
                } else {
                    prev_u16 = line[..s].chars().map(char::len_utf16).sum::<usize>();
                }
                let len_u16: usize = line[s..e].chars().map(char::len_utf16).sum();
                let sc = prev_u16;
                prev_byte = e;
                prev_u16 += len_u16;
                (sc, len_u16)
            };
            if length == 0 {
                continue;
            }
            let (Ok(sc_u32), Ok(len_u32)) = (u32::try_from(start_char), u32::try_from(length))
            else {
                continue;
            };
            out.push(SemanticTokenInfo {
                line: line_u32,
                start_char: sc_u32,
                length: len_u32,
                token_type: scope & 0xFF,
                modifiers: scope >> 8,
            });
        }
    }

    out
}

const ANSI_SCOPE_COMMENT: u32 = 1;
const ANSI_SCOPE_KEYWORD: u32 = 2;
const ANSI_SCOPE_STRING: u32 = 3;
const ANSI_SCOPE_ESCAPE: u32 = 4;
const ANSI_SCOPE_REGEXP: u32 = 5;
const ANSI_SCOPE_TYPE: u32 = 6;
const ANSI_SCOPE_NUMBER: u32 = 7;
const ANSI_SCOPE_SYMBOL: u32 = 8;
const ANSI_SCOPE_OPERATOR: u32 = 9;

fn kk_rule_to_ansi_scope(rule: &str) -> Option<u32> {
    match rule {
        "tok:sym<doc-comment>"
        | "tok:sym<comment>"
        | "tok:sym<shebang>"
        | "tok:sym<discard>" => Some(ANSI_SCOPE_COMMENT),
        "tok:sym<keyword>" | "tok:sym<bool>" => Some(ANSI_SCOPE_KEYWORD),
        "tok:sym<str>"
        | "tok:sym<raw-str>"
        | "tok:sym<dheredoc-open>"
        | "tok:sym<sheredoc-open>"
        | "dheredoc-body"
        | "dheredoc-close"
        | "sheredoc-body"
        | "sheredoc-close" => Some(ANSI_SCOPE_STRING),
        "esc" => Some(ANSI_SCOPE_ESCAPE),
        "tok:sym<rx-adhoc>" => Some(ANSI_SCOPE_REGEXP),
        "tok:sym<label>" => Some(ANSI_SCOPE_TYPE),
        "tok:sym<num-hex>"
        | "tok:sym<num-bin>"
        | "tok:sym<num-oct>"
        | "tok:sym<num-dec>"
        | "tok:sym<num>" => Some(ANSI_SCOPE_NUMBER),
        "tok:sym<kw-sym>" | "tok:sym<placeholder>" => Some(ANSI_SCOPE_SYMBOL),
        "tok:sym<op>" => Some(ANSI_SCOPE_OPERATOR),
        _ => None,
    }
}

fn ansi_sgr_prefix(scope: u32) -> &'static str {
    match scope {
        ANSI_SCOPE_COMMENT => "\x1b[2m",
        ANSI_SCOPE_KEYWORD => "\x1b[1;35m",
        ANSI_SCOPE_STRING => "\x1b[32m",
        ANSI_SCOPE_ESCAPE => "\x1b[1;36m",
        ANSI_SCOPE_REGEXP => "\x1b[31m",
        ANSI_SCOPE_TYPE => "\x1b[33m",
        ANSI_SCOPE_NUMBER => "\x1b[36m",
        ANSI_SCOPE_SYMBOL => "\x1b[34m",
        ANSI_SCOPE_OPERATOR => "\x1b[35m",
        _ => "",
    }
}

#[inline]
fn is_unsafe_terminal_control_or_bidi(ch: char) -> bool {
    matches!(
        ch,
        '\u{0000}'..='\u{0008}'
            | '\u{000B}'
            | '\u{000C}'
            | '\u{000E}'..='\u{001F}'
            | '\u{007F}'..='\u{009F}'
            | '\u{061C}'
            | '\u{200E}'
            | '\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
    )
}

#[inline]
fn push_escaped_terminal_char(out: &mut String, ch: char) {
    use core::fmt::Write as _;
    let code = ch as u32;
    if code <= 0xFF {
        let _ = write!(out, "\\x{:02X}", code);
    } else {
        let _ = write!(out, "\\u{{{:04X}}}", code);
    }
}

/// Appends `s` to `out`, escaping raw terminal control characters (ESC, C0
/// controls other than `\t`/`\n` and CRLF `\r\n`, DEL, C1 controls, standalone
/// `\r`) and Unicode BiDi override/isolate characters as `\xHH` / `\u{XXXX}`.
pub(crate) fn push_sanitized_terminal_text(out: &mut String, s: &str) {
    let bytes = s.as_bytes();
    let mut clean_start = 0usize;
    for (idx, ch) in s.char_indices() {
        let is_unsafe = if ch == '\r' {
            bytes.get(idx + 1) != Some(&b'\n')
        } else {
            is_unsafe_terminal_control_or_bidi(ch)
        };
        if is_unsafe {
            if clean_start < idx {
                out.push_str(&s[clean_start..idx]);
            }
            push_escaped_terminal_char(out, ch);
            clean_start = idx + ch.len_utf8();
        }
    }
    if clean_start < s.len() {
        out.push_str(&s[clean_start..]);
    }
}

/// Renders KikkoScript `source` with ANSI SGR syntax highlighting powered by
/// `KK-Highlight`.
///
/// Returns `source` verbatim when `use_color` is `false`. When `use_color` is
/// `true`, neutralizes raw terminal control and Unicode BiDi override
/// characters across both highlighted spans and fallback/truncated tails, and
/// falls back cleanly once [`MAX_HIGHLIGHT_RENDER_BYTES`] or
/// [`DEFAULT_HIGHLIGHT_STEP_BUDGET`] is exhausted.
pub fn highlight_kk_ansi(source: &str, use_color: bool) -> String {
    highlight_kk_ansi_budgeted(source, use_color, DEFAULT_HIGHLIGHT_STEP_BUDGET)
}

fn highlight_kk_ansi_budgeted(source: &str, use_color: bool, mut step_budget: usize) -> String {
    if !use_color || source.is_empty() {
        return source.to_string();
    }
    let mut remaining_render_bytes = MAX_HIGHLIGHT_RENDER_BYTES;
    let mut out = String::with_capacity(source.len().saturating_add(source.len() / 2));
    highlight_kk_ansi_with_shared_budget(
        source,
        use_color,
        &mut step_budget,
        &mut remaining_render_bytes,
        &mut out,
    );
    out
}

pub(crate) fn highlight_kk_ansi_with_shared_budget(
    source: &str,
    use_color: bool,
    step_budget: &mut usize,
    remaining_render_bytes: &mut usize,
    out: &mut String,
) {
    if !use_color {
        out.push_str(source);
        return;
    }
    if source.is_empty() {
        return;
    }
    if source.len() > *remaining_render_bytes {
        *remaining_render_bytes = 0;
        push_sanitized_terminal_text(out, source);
        return;
    }
    *remaining_render_bytes -= source.len();
    if *step_budget == 0 || highlight_doc_line_count_within_cap(source).is_none() {
        push_sanitized_terminal_text(out, source);
        return;
    }

    let lines = split_lines_preserving_endings(source);
    let total_lines = lines.len();
    let mut hl = new_kk_highlighter();
    let Ok(vp) = hl.highlight_viewport(total_lines, 0, total_lines, |i| lines[i].0, step_budget)
    else {
        push_sanitized_terminal_text(out, source);
        return;
    };

    let grammar = Arc::clone(hl.grammar());
    let mut rendered_lines = 0usize;

    for lh in &vp.lines {
        while rendered_lines < lh.line_index {
            let (raw, ending) = lines[rendered_lines];
            push_sanitized_terminal_text(out, raw);
            out.push_str(ending);
            rendered_lines += 1;
        }
        let (line, ending) = lines[lh.line_index];
        let flat = flatten_non_overlapping(&lh.spans, |rid: RuleId| {
            let name = grammar.rule_name(rid)?;
            kk_rule_to_ansi_scope(name)
        });
        let mut cursor = 0usize;
        for (scope, range) in flat {
            let s = range.start.min(line.len());
            let e = range.end.min(line.len());
            if s < cursor || s >= e || !line.is_char_boundary(s) || !line.is_char_boundary(e) {
                continue;
            }
            if s > cursor {
                push_sanitized_terminal_text(out, &line[cursor..s]);
            }
            let prefix = ansi_sgr_prefix(scope);
            if prefix.is_empty() {
                push_sanitized_terminal_text(out, &line[s..e]);
            } else {
                out.push_str(prefix);
                push_sanitized_terminal_text(out, &line[s..e]);
                out.push_str("\x1b[0m");
            }
            cursor = e;
        }
        if cursor < line.len() {
            push_sanitized_terminal_text(out, &line[cursor..]);
        }
        out.push_str(ending);
        rendered_lines = lh.line_index + 1;
    }

    while rendered_lines < total_lines {
        let (raw, ending) = lines[rendered_lines];
        push_sanitized_terminal_text(out, raw);
        out.push_str(ending);
        rendered_lines += 1;
    }
}

const HTML_SCOPE_DOC_COMMENT: u32 = 1;
const HTML_SCOPE_COMMENT: u32 = 2;
const HTML_SCOPE_KEYWORD: u32 = 3;
const HTML_SCOPE_BOOL: u32 = 4;
const HTML_SCOPE_STRING: u32 = 5;
const HTML_SCOPE_ESCAPE: u32 = 6;
const HTML_SCOPE_REGEXP: u32 = 7;
const HTML_SCOPE_SYMBOL: u32 = 8;
const HTML_SCOPE_PARAMETER: u32 = 9;
const HTML_SCOPE_TYPE: u32 = 10;
const HTML_SCOPE_NUMBER: u32 = 11;
const HTML_SCOPE_OPERATOR: u32 = 12;
const HTML_SCOPE_IDENT: u32 = 13;
const HTML_SCOPE_PUNCT: u32 = 14;

fn kk_rule_to_html_scope(rule: &str) -> Option<u32> {
    match rule {
        "tok:sym<doc-comment>" => Some(HTML_SCOPE_DOC_COMMENT),
        "tok:sym<comment>" | "tok:sym<shebang>" | "tok:sym<discard>" => Some(HTML_SCOPE_COMMENT),
        "tok:sym<keyword>" => Some(HTML_SCOPE_KEYWORD),
        "tok:sym<bool>" => Some(HTML_SCOPE_BOOL),
        "tok:sym<str>"
        | "tok:sym<raw-str>"
        | "tok:sym<dheredoc-open>"
        | "tok:sym<sheredoc-open>"
        | "dheredoc-body"
        | "dheredoc-close"
        | "sheredoc-body"
        | "sheredoc-close" => Some(HTML_SCOPE_STRING),
        "esc" => Some(HTML_SCOPE_ESCAPE),
        "tok:sym<rx-adhoc>" => Some(HTML_SCOPE_REGEXP),
        "tok:sym<kw-sym>" => Some(HTML_SCOPE_SYMBOL),
        "tok:sym<placeholder>" => Some(HTML_SCOPE_PARAMETER),
        "tok:sym<label>" => Some(HTML_SCOPE_TYPE),
        "tok:sym<num-hex>"
        | "tok:sym<num-bin>"
        | "tok:sym<num-oct>"
        | "tok:sym<num-dec>"
        | "tok:sym<num>" => Some(HTML_SCOPE_NUMBER),
        "tok:sym<op>" => Some(HTML_SCOPE_OPERATOR),
        "tok:sym<ident>" => Some(HTML_SCOPE_IDENT),
        "tok:sym<punct>" => Some(HTML_SCOPE_PUNCT),
        _ => None,
    }
}

fn html_class_name(scope: u32) -> &'static str {
    match scope {
        HTML_SCOPE_DOC_COMMENT => "kk-doc-comment",
        HTML_SCOPE_COMMENT => "kk-comment",
        HTML_SCOPE_KEYWORD => "kk-keyword",
        HTML_SCOPE_BOOL => "kk-bool",
        HTML_SCOPE_STRING => "kk-string",
        HTML_SCOPE_ESCAPE => "kk-escape",
        HTML_SCOPE_REGEXP => "kk-regexp",
        HTML_SCOPE_SYMBOL => "kk-symbol",
        HTML_SCOPE_PARAMETER => "kk-parameter",
        HTML_SCOPE_TYPE => "kk-type",
        HTML_SCOPE_NUMBER => "kk-number",
        HTML_SCOPE_OPERATOR => "kk-operator",
        HTML_SCOPE_IDENT => "kk-ident",
        HTML_SCOPE_PUNCT => "kk-punct",
        _ => "",
    }
}

fn push_html_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
}

/// Renders KikkoScript `source` into HTML-escaped `<span class="kk-...">`
/// markup powered by `KK-Highlight`.
///
/// Escapes `&`, `<`, `>`, `"`, and `'` unconditionally and enforces
/// [`MAX_HIGHLIGHT_RENDER_BYTES`] and [`DEFAULT_HIGHLIGHT_STEP_BUDGET`],
/// falling back cleanly to plain HTML-escaped text for any unhighlighted tail.
pub fn highlight_kk_html(source: &str) -> String {
    highlight_kk_html_budgeted(source, DEFAULT_HIGHLIGHT_STEP_BUDGET)
}

fn highlight_kk_html_budgeted(source: &str, mut step_budget: usize) -> String {
    if source.is_empty() {
        return String::new();
    }
    if source.len() > MAX_HIGHLIGHT_RENDER_BYTES
        || highlight_doc_line_count_within_cap(source).is_none()
    {
        let mut escaped = String::with_capacity(source.len());
        push_html_escaped(&mut escaped, source);
        return escaped;
    }

    let lines = split_lines_preserving_endings(source);
    let total_lines = lines.len();
    let mut hl = new_kk_highlighter();
    let Ok(vp) = hl.highlight_viewport(total_lines, 0, total_lines, |i| lines[i].0, &mut step_budget)
    else {
        let mut escaped = String::with_capacity(source.len());
        push_html_escaped(&mut escaped, source);
        return escaped;
    };

    let grammar = Arc::clone(hl.grammar());
    let mut out = String::with_capacity(source.len().saturating_mul(2));
    let mut rendered_lines = 0usize;

    for lh in &vp.lines {
        while rendered_lines < lh.line_index {
            let (raw, ending) = lines[rendered_lines];
            push_html_escaped(&mut out, raw);
            out.push_str(ending);
            rendered_lines += 1;
        }
        let (line, ending) = lines[lh.line_index];
        let flat = flatten_non_overlapping(&lh.spans, |rid: RuleId| {
            let name = grammar.rule_name(rid)?;
            kk_rule_to_html_scope(name)
        });
        let mut cursor = 0usize;
        for (scope, range) in flat {
            let s = range.start.min(line.len());
            let e = range.end.min(line.len());
            if s < cursor || s >= e || !line.is_char_boundary(s) || !line.is_char_boundary(e) {
                continue;
            }
            if s > cursor {
                push_html_escaped(&mut out, &line[cursor..s]);
            }
            let cls = html_class_name(scope);
            if cls.is_empty() {
                push_html_escaped(&mut out, &line[s..e]);
            } else {
                out.push_str("<span class=\"");
                out.push_str(cls);
                out.push_str("\">");
                push_html_escaped(&mut out, &line[s..e]);
                out.push_str("</span>");
            }
            cursor = e;
        }
        if cursor < line.len() {
            push_html_escaped(&mut out, &line[cursor..]);
        }
        out.push_str(ending);
        rendered_lines = lh.line_index + 1;
    }

    while rendered_lines < total_lines {
        let (raw, ending) = lines[rendered_lines];
        push_html_escaped(&mut out, raw);
        out.push_str(ending);
        rendered_lines += 1;
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{common::Source, Host};

    fn strip_ansi(s: &str) -> String {
        let mut out = String::with_capacity(s.len());
        let bytes = s.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == 0x1b && i + 1 < bytes.len() && bytes[i + 1] == b'[' {
                i += 2;
                while i < bytes.len() && bytes[i] != b'm' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
            } else {
                let ch = s[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
        }
        out
    }

    const REPRESENTATIVE_KK_SAMPLE: &str = r#"#!/usr/bin/env kk
;;;; Module header doc.

;;; Doubles an integer and checks regexes.
@pub { double, Point }

record Point = { x :: Int, y :: Float }

double = n -> do
    if-let v = Some n do
        a = 0xFF_00 + 0b1010_0101 + 0o755 + 3.14 + 1.5e-2
        b = 1..5
        c = 10/2 + n / 2
        re1 = /:a ^ <[0..9a..f]> ** 64 $ /
        re2 = /:i '/nix/store/' \w+/
        s1 = "hi\n\"world\""
        s2 = 'raw\'str'
        h1 = """
            multi-line "heredoc" \n
        """
        h2 = '''
            verbatim 'heredoc'
        '''
        kw = :std/empty-list
        inc = #(% + 1)
        rem-val = 10 mod 3 + 10 rem 3
        div-p = #(%/2)
        in-heredoc = true and not false
        in-heredoc |> id
    else
        #_(discarded) 0
    end
end ;; trailing note

tier-port :: multi
    | :dev -> 8080
    | :prod -> 443

x = 1; y = 2
cond = true
branch-if = if cond do 1 else 2 end
branch-if-ml = if cond do
    1
else
    2
end
branch-not = if not cond do
    1
else
    2
end
branch-match = match cond do | true -> 1 | false -> 2 end
branch-match-ml = match cond do
    | true -> 1
    | false -> 2
end
chosen = cond do
    | cond -> 1
    | else -> 2
end
inline-cond = cond do | cond -> 1 | else -> 2 end
do-cond = do cond do | cond -> 1 | else -> 2 end end
else-cond = if false do 0 else cond do | cond -> 1 | else -> 2 end end
not-cond = not cond do | cond -> true | else -> false end
if-cond-expr = if cond do | cond -> true | else -> false end do 1 else 2 end
"#;

    #[test]
    fn kk_highlight_source_matches_direct_compiled_grammar_and_spans_identically() {
        let direct = kk_highlight_grammar();
        let mut host = Host::sandbox(2_000_000);
        let evaluated = Arc::new(
            host.eval_grammar_str(KK_HIGHLIGHT_GRAMMAR_SOURCE)
                .expect("KK_HIGHLIGHT_GRAMMAR_SOURCE must evaluate cleanly via Host"),
        );

        let direct_keys: Vec<&String> = direct.rules_map().keys().collect();
        let eval_keys: Vec<&String> = evaluated.rules_map().keys().collect();
        assert_eq!(
            direct_keys, eval_keys,
            "kk-highlight.kk and kk_highlight.rs rule sets must match exactly"
        );

        for (name, direct_prog) in direct.rules_map() {
            let eval_prog = evaluated
                .rules_map()
                .get(name)
                .expect("evaluated grammar missing rule");
            assert_eq!(
                direct_prog.flags(), eval_prog.flags(),
                "flags mismatch for rule `{}`",
                name
            );
            assert_eq!(
                direct_prog.sym_literal(), eval_prog.sym_literal(),
                "sym_literal mismatch for rule `{}`",
                name
            );
            assert_eq!(
                direct_prog.params(), eval_prog.params(),
                "params mismatch for rule `{}`",
                name
            );
        }

        // Verify span-for-span parity across the entire representative KK sample.
        let line_count = REPRESENTATIVE_KK_SAMPLE.split('\n').count();
        let mut hl_direct = new_kk_highlighter_with_grammar(Arc::clone(&direct));
        let mut hl_eval = new_kk_highlighter_with_grammar(Arc::clone(&evaluated));
        let toks_direct = highlight_kk_range_semantic_tokens(
            REPRESENTATIVE_KK_SAMPLE,
            0,
            line_count,
            Some(&mut hl_direct),
        );
        let toks_eval = highlight_kk_range_semantic_tokens(
            REPRESENTATIVE_KK_SAMPLE,
            0,
            line_count,
            Some(&mut hl_eval),
        );
        assert_eq!(
            toks_direct, toks_eval,
            "direct and Host-evaluated KK-Highlight grammars must emit identical semantic tokens"
        );

        // Verify key semantic token classifications in the representative sample.
        let lines: Vec<&str> = REPRESENTATIVE_KK_SAMPLE.split('\n').collect();
        let token_text = |t: &SemanticTokenInfo| -> &str {
            let line = lines[t.line as usize];
            &line[t.start_char as usize..(t.start_char + t.length) as usize]
        };
        let pairs: Vec<(&str, u32, u32)> = toks_direct
            .iter()
            .map(|t| (token_text(t), t.token_type, t.modifiers))
            .collect();

        assert!(pairs.contains(&("#!/usr/bin/env kk", TOK_COMMENT, 0)));
        assert!(pairs.contains(&(";;;; Module header doc.", TOK_COMMENT, MOD_DOCUMENTATION)));
        assert!(pairs.contains(&("@pub", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("record", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("Point", TOK_TYPE, 0)));
        assert!(pairs.contains(&("if-let", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("0xFF_00", TOK_NUMBER, 0)));
        assert!(pairs.contains(&("0b1010_0101", TOK_NUMBER, 0)));
        assert!(pairs.contains(&("0o755", TOK_NUMBER, 0)));
        assert!(pairs.contains(&("3.14", TOK_NUMBER, 0)));
        assert!(pairs.contains(&("1.5e-2", TOK_NUMBER, 0)));
        assert!(pairs.contains(&("..", TOK_OPERATOR, 0)));
        assert!(pairs.contains(&("/", TOK_OPERATOR, 0)));
        assert!(pairs.contains(&("/:a ^ <[0..9a..f]> ** 64 $ /", TOK_REGEXP, 0)));
        assert!(pairs.contains(&("/:i '/nix/store/' \\w+/", TOK_REGEXP, 0)));
        assert!(pairs.contains(&(":std/empty-list", TOK_ENUM_MEMBER, MOD_READONLY)));
        assert!(pairs.contains(&("%", TOK_PARAMETER, 0)));
        assert!(pairs.contains(&("mod", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("rem", TOK_KEYWORD, 0)));
        assert!(
            pairs.contains(&("in-heredoc", TOK_VARIABLE, 0)),
            "kebab-case `in-heredoc` must classify as variable, not keyword `in`: {:?}",
            pairs
        );
        assert!(pairs.contains(&("true", TOK_KEYWORD, MOD_READONLY)));
        assert!(pairs.contains(&("false", TOK_KEYWORD, MOD_READONLY)));
        assert!(pairs.contains(&("|>", TOK_OPERATOR, 0)));
        assert!(pairs.contains(&("#_", TOK_COMMENT, 0)));
        assert!(pairs.contains(&(";; trailing note", TOK_COMMENT, 0)));
        assert!(pairs.contains(&("multi", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("cond", TOK_KEYWORD, 0)));
        assert!(pairs.contains(&("cond", TOK_VARIABLE, 0)));
        let cond_tokens_on_line = |prefix: &str| -> Vec<u32> {
            let line_idx = lines
                .iter()
                .position(|l| l.starts_with(prefix))
                .expect("expected sample line") as u32;
            toks_direct
                .iter()
                .filter(|t| t.line == line_idx && token_text(t) == "cond")
                .map(|t| t.token_type)
                .collect()
        };
        assert_eq!(cond_tokens_on_line("branch-if = "), vec![TOK_VARIABLE]);
        assert_eq!(cond_tokens_on_line("branch-if-ml = "), vec![TOK_VARIABLE]);
        assert_eq!(cond_tokens_on_line("branch-not = "), vec![TOK_VARIABLE]);
        assert_eq!(cond_tokens_on_line("branch-match = "), vec![TOK_VARIABLE]);
        assert_eq!(cond_tokens_on_line("branch-match-ml = "), vec![TOK_VARIABLE]);
        assert_eq!(cond_tokens_on_line("chosen = "), vec![TOK_KEYWORD]);
        assert_eq!(
            cond_tokens_on_line("inline-cond = "),
            vec![TOK_KEYWORD, TOK_VARIABLE]
        );
        assert_eq!(
            cond_tokens_on_line("do-cond = "),
            vec![TOK_KEYWORD, TOK_VARIABLE]
        );
        assert_eq!(
            cond_tokens_on_line("else-cond = "),
            vec![TOK_KEYWORD, TOK_VARIABLE]
        );
        assert_eq!(
            cond_tokens_on_line("not-cond = "),
            vec![TOK_KEYWORD, TOK_VARIABLE]
        );
        assert_eq!(
            cond_tokens_on_line("if-cond-expr = "),
            vec![TOK_KEYWORD, TOK_VARIABLE]
        );
        assert!(
            !pairs.iter().any(|(text, ty, _)| *text == ";" && *ty == TOK_COMMENT),
            "single `;` must tokenize as punctuation, never as TOK_COMMENT"
        );
        assert!(
            pairs.contains(&("y", TOK_VARIABLE, 0)),
            "statement after single `;` must tokenize normally: {:?}",
            pairs
        );
    }

    #[test]
    fn kk_highlight_source_formats_idempotently() {
        let formatted = crate::format::format_source(KK_HIGHLIGHT_GRAMMAR_SOURCE)
            .expect("kk-highlight.kk must format cleanly");
        assert_eq!(
            formatted, KK_HIGHLIGHT_GRAMMAR_SOURCE,
            "crates/kikkoscript/src/kk-highlight.kk must stay kk fmt --check clean"
        );
        let _ = crate::typecheck(Source::named(
            KK_HIGHLIGHT_GRAMMAR_SOURCE,
            "kk-highlight.kk",
        ))
        .expect("kk-highlight.kk must typecheck cleanly");
    }

    #[test]
    fn incremental_highlighter_multiline_heredoc_and_convergence() {
        let mut hl = new_kk_highlighter();
        let mut lines: Vec<String> = vec![
            "x = 1".to_string(),
            "doc = \"\"\"".to_string(),
            "  if true do 123 end".to_string(),
            "\"\"\"".to_string(),
            "raw = ''''".to_string(),
            "  ''' still inside quad quotes".to_string(),
            "''''".to_string(),
            "after = if true do 42 else 0 end".to_string(),
        ];

        let doc_str = lines.join("\n");
        let tokens = highlight_kk_range_semantic_tokens(&doc_str, 0, lines.len(), Some(&mut hl));

        // Line 2 is inside `"""..."""` -> highlighted entirely as TOK_STRING, NOT keyword `if`.
        let line2: Vec<&SemanticTokenInfo> = tokens.iter().filter(|t| t.line == 2).collect();
        assert!(!line2.is_empty());
        assert!(
            line2.iter().all(|t| t.token_type == TOK_STRING),
            "heredoc body must be TOK_STRING, got {:?}",
            line2
        );

        // Line 5 is inside 4-quote `''''...''''` even though it contains `'''`.
        let line5: Vec<&SemanticTokenInfo> = tokens.iter().filter(|t| t.line == 5).collect();
        assert!(!line5.is_empty());
        assert!(
            line5.iter().all(|t| t.token_type == TOK_STRING),
            "4-quote heredoc body containing 3 quotes must remain TOK_STRING, got {:?}",
            line5
        );

        // Line 7 is back in ground mode: `if` is TOK_KEYWORD and `42` is TOK_NUMBER.
        let line7: Vec<&SemanticTokenInfo> = tokens.iter().filter(|t| t.line == 7).collect();
        assert!(line7.iter().any(|t| t.token_type == TOK_KEYWORD));
        assert!(line7.iter().any(|t| t.token_type == TOK_NUMBER));

        // Edit line 2 inside the heredoc: exit state stays `in-dheredoc`, converging in 1 line.
        lines[2] = "  updated body text".to_string();
        hl.apply_line_edit(2, 1, 1);
        let mut budget = DEFAULT_HIGHLIGHT_STEP_BUDGET;
        let patch = hl
            .update_from_edit(lines.len(), 2, lines.len(), |i| lines[i].as_str(), &mut budget)
            .expect("incremental update must succeed");
        assert_eq!(patch.lines_lexed, 1);
        assert!(patch.converged_early);
    }

    #[test]
    fn broken_buffers_emit_valid_semantic_tokens_with_utf16_coords() {
        for broken in [
            "msg = \"🦀 unclosed string\nnext = 42",
            "raw = 'unclosed raw\nnext = 10",
            "heredoc = \"\"\"\n  still typing\n  no closer yet",
            "verb = '''\n  still verbatim",
            "pat = /unclosed regex\nx = 1",
            "pat2 = /:a unclosed\ny = 2",
        ] {
            let line_count = broken.split('\n').count();
            let toks = highlight_kk_range_semantic_tokens(broken, 0, line_count, None);
            assert!(
                !toks.is_empty(),
                "expected non-empty fallback semantic tokens for broken buffer:\n{}",
                broken
            );
            for w in toks.windows(2) {
                let ordered = w[0].line < w[1].line
                    || (w[0].line == w[1].line && w[0].start_char + w[0].length <= w[1].start_char);
                assert!(
                    ordered,
                    "semantic tokens must be strictly sorted and non-overlapping: {:?}",
                    toks
                );
            }
        }

        // Verify UTF-16 column offsets after a 4-byte UTF-8 / 2-UTF-16-unit emoji.
        let utf16_src = "s = \"🦀\" + 42";
        let toks = highlight_kk_range_semantic_tokens(utf16_src, 0, 1, None);
        let num = toks
            .iter()
            .find(|t| t.token_type == TOK_NUMBER)
            .expect("expected TOK_NUMBER for 42");
        // `s = "` (5) + `🦀` (2 UTF-16) + `" + ` (4) = 11 UTF-16 code units.
        assert_eq!(num.start_char, 11);
        assert_eq!(num.length, 2);
    }

    #[test]
    fn ansi_and_html_highlighting_preserve_text_escape_entities_and_respect_budgets() {
        let sample = "if x < 10 and y > 0 do\n    \"hi\\n&<>\"\nend\r\n";

        // `use_color = false` returns verbatim source.
        assert_eq!(highlight_kk_ansi(sample, false), sample);

        // `use_color = true` emits ANSI escapes and strips cleanly back to exact input.
        let colored = highlight_kk_ansi(sample, true);
        assert!(colored.contains("\x1b["), "expected ANSI escape codes");
        assert_eq!(strip_ansi(&colored), sample);

        // Tiny step budget must still preserve full text byte-for-byte after stripping ANSI.
        let tight_ansi = highlight_kk_ansi_budgeted(sample, true, 5);
        assert_eq!(strip_ansi(&tight_ansi), sample);

        // HTML output wraps tokens in `kk-*` classes and escapes `<`, `>`, `&`, `"`.
        let html = highlight_kk_html(sample);
        assert!(html.contains("<span class=\"kk-keyword\">if</span>"), "got: {}", html);
        assert!(html.contains("<span class=\"kk-operator\">&lt;</span>"), "got: {}", html);
        assert!(html.contains("<span class=\"kk-operator\">&gt;</span>"), "got: {}", html);
        assert!(html.contains("<span class=\"kk-escape\">\\n</span>"), "got: {}", html);
        assert!(html.contains("&amp;&lt;&gt;"), "got: {}", html);
        assert!(!html.contains("&<>"), "raw unescaped entities leaked: {}", html);

        // Tiny step budget in HTML still escapes every remaining character.
        let tight_html = highlight_kk_html_budgeted("a < b & c > d", 2);
        assert!(tight_html.contains("&lt;") && tight_html.contains("&amp;") && tight_html.contains("&gt;"));

        // Oversized input falls back immediately without running the regex VM.
        let huge = "a".repeat(MAX_HIGHLIGHT_RENDER_BYTES + 16);
        assert_eq!(highlight_kk_ansi(&huge, true), huge);
        assert_eq!(highlight_kk_html(&huge).len(), huge.len());
    }

    #[test]
    fn ansi_highlighting_neutralizes_terminal_escapes_and_bidi_controls() {
        let osc52_comment = ";; \x1b]52;c;YWJj\x07\n";
        let csi_str = "s = \"\x1b[2J\x7f\u{009B}31m\"\n";
        let bidi_rx = "re = /\u{202E}abc\u{2066}\u{2069}\u{200E}\u{200F}\u{061C}/\n";
        let standalone_cr = "a = 1\rb = 2\r\n\tc = 3\n";
        let combined = format!("{}{}{}{}", osc52_comment, csi_str, bidi_rx, standalone_cr);

        // Plain mode (`use_color == false`) preserves source verbatim.
        assert_eq!(highlight_kk_ansi(&combined, false), combined);

        // Colored mode neutralizes all raw terminal control and BiDi characters
        // across comments, strings, regexes, gaps, and truncated tails.
        for rendered in [
            highlight_kk_ansi(&combined, true),
            highlight_kk_ansi_budgeted(&combined, true, 2),
        ] {
            assert!(!rendered.contains("\x1b]52;"), "raw OSC 52 leaked: {:?}", rendered);
            assert!(!rendered.contains("\x1b[2J"), "raw CSI 2J leaked: {:?}", rendered);
            assert!(!rendered.contains('\x07'), "raw BEL leaked: {:?}", rendered);
            assert!(!rendered.contains('\x7f'), "raw DEL leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{009B}'), "raw C1 CSI leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{202E}'), "raw BiDi RLO leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{2066}'), "raw BiDi LRI leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{2069}'), "raw BiDi PDI leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{200E}'), "raw LRM leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{200F}'), "raw RLM leaked: {:?}", rendered);
            assert!(!rendered.contains('\u{061C}'), "raw ALM leaked: {:?}", rendered);

            let stripped = strip_ansi(&rendered);
            assert!(!stripped.contains('\x1b'), "raw ESC survived strip_ansi: {:?}", stripped);
            assert!(stripped.contains("\\x1B]52;c;YWJj\\x07"), "got: {:?}", stripped);
            assert!(stripped.contains("\\x1B[2J\\x7F\\x9B31m"), "got: {:?}", stripped);
            assert!(
                stripped.contains("\\u{202E}abc\\u{2066}\\u{2069}\\u{200E}\\u{200F}\\u{061C}"),
                "got: {:?}",
                stripped
            );
            // Standalone `\r` becomes `\x0D`, while `\r\n` and `\t` stay intact.
            assert!(stripped.contains("a = 1\\x0Db = 2\r\n\tc = 3\n"), "got: {:?}", stripped);
        }

        // Oversized fallback (`> MAX_HIGHLIGHT_RENDER_BYTES`) also sanitizes when `use_color == true`.
        let mut huge_evil = ";; \x1b]52;c;ZGF0YQ==\x07\n".to_string();
        huge_evil.push_str(&"a".repeat(MAX_HIGHLIGHT_RENDER_BYTES + 16));
        let huge_colored = highlight_kk_ansi(&huge_evil, true);
        assert!(!huge_colored.contains('\x1b'));
        assert!(!huge_colored.contains('\x07'));
        assert!(huge_colored.starts_with(";; \\x1B]52;c;ZGF0YQ==\\x07\n"));
        assert_eq!(highlight_kk_ansi(&huge_evil, false), huge_evil);
    }

    #[test]
    fn semantic_tokens_cap_bails_out_gracefully_over_byte_and_line_limits() {
        // Byte cap exceeded: returns empty immediately.
        let over_bytes = "x".repeat(MAX_HIGHLIGHT_DOC_BYTES + 1);
        assert_eq!(highlight_doc_line_count_within_cap(&over_bytes), None);
        assert!(highlight_kk_range_semantic_tokens(&over_bytes, 0, 1, None).is_empty());

        // Line cap exceeded with small byte footprint (~100 KiB << 2 MiB): returns empty
        // without allocating a line vector.
        let over_lines = "\n".repeat(MAX_HIGHLIGHT_DOC_LINES);
        assert!(over_lines.len() < MAX_HIGHLIGHT_DOC_BYTES);
        assert_eq!(highlight_doc_line_count_within_cap(&over_lines), None);
        assert!(
            highlight_kk_range_semantic_tokens(&over_lines, 0, MAX_HIGHLIGHT_DOC_LINES + 1, None)
                .is_empty()
        );

        // Exact line cap (`MAX_HIGHLIGHT_DOC_LINES` lines) is accepted by the counter.
        let at_line_cap = "\n".repeat(MAX_HIGHLIGHT_DOC_LINES - 1);
        assert_eq!(
            highlight_doc_line_count_within_cap(&at_line_cap),
            Some(MAX_HIGHLIGHT_DOC_LINES)
        );
    }

    #[test]
    fn raw_string_escape_parity_matches_compiler_lexer() {
        let direct = kk_highlight_grammar();
        assert!(
            !direct.has_dfa_budget_rejection(),
            "KK-Highlight grammar must compile cleanly without DFA budget rejections"
        );
        let mut host = Host::sandbox(2_000_000);
        let evaluated = Arc::new(
            host.eval_grammar_str(KK_HIGHLIGHT_GRAMMAR_SOURCE)
                .expect("KK_HIGHLIGHT_GRAMMAR_SOURCE must evaluate cleanly via Host"),
        );

        let sample = "a = 'foo\\n' + 1\nb = 'don\\'t'\nc = 'trail\\\\' + 2\nd = 'esc\\\\\\'ok'\ne = \"foo\\n\"\nf = 'unclosed\\\n";
        let line_count = sample.split('\n').count();
        let mut hl_direct = new_kk_highlighter_with_grammar(Arc::clone(&direct));
        let mut hl_eval = new_kk_highlighter_with_grammar(Arc::clone(&evaluated));
        let toks_direct = highlight_kk_range_semantic_tokens(sample, 0, line_count, Some(&mut hl_direct));
        let toks_eval = highlight_kk_range_semantic_tokens(sample, 0, line_count, Some(&mut hl_eval));
        assert_eq!(toks_direct, toks_eval);

        let lines: Vec<&str> = sample.split('\n').collect();
        let token_texts = |line_idx: u32| -> Vec<(&str, u32)> {
            toks_direct
                .iter()
                .filter(|t| t.line == line_idx)
                .map(|t| {
                    let s = lines[line_idx as usize];
                    (&s[t.start_char as usize..(t.start_char + t.length) as usize], t.token_type)
                })
                .collect()
        };

        assert_eq!(
            token_texts(0),
            vec![
                ("a", TOK_VARIABLE),
                ("=", TOK_OPERATOR),
                ("'foo\\n'", TOK_STRING),
                ("+", TOK_OPERATOR),
                ("1", TOK_NUMBER),
            ]
        );
        assert_eq!(
            token_texts(1),
            vec![
                ("b", TOK_VARIABLE),
                ("=", TOK_OPERATOR),
                ("'don\\'t'", TOK_STRING),
            ]
        );
        assert_eq!(
            token_texts(2),
            vec![
                ("c", TOK_VARIABLE),
                ("=", TOK_OPERATOR),
                ("'trail\\\\'", TOK_STRING),
                ("+", TOK_OPERATOR),
                ("2", TOK_NUMBER),
            ]
        );
        assert_eq!(
            token_texts(3),
            vec![
                ("d", TOK_VARIABLE),
                ("=", TOK_OPERATOR),
                ("'esc\\\\\\'ok'", TOK_STRING),
            ]
        );
        assert_eq!(
            token_texts(5),
            vec![
                ("f", TOK_VARIABLE),
                ("=", TOK_OPERATOR),
                ("'unclosed\\", TOK_STRING),
            ]
        );

        // Raw string `'foo\n'` must NOT emit an escape span for `\n`, whereas
        // interpolated `"foo\n"` still highlights `\n` as `kk-escape`.
        let raw_html = highlight_kk_html("'foo\\n'");
        assert_eq!(raw_html, "<span class=\"kk-string\">&#39;foo\\n&#39;</span>");
        let interp_html = highlight_kk_html("\"foo\\n\"");
        assert!(
            interp_html.contains("<span class=\"kk-escape\">\\n</span>"),
            "interpolated string must keep kk-escape for \\n, got: {}",
            interp_html
        );
    }
}
