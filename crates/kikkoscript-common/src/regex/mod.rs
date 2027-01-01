//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` Raku-inspired regex
//! and composable grammar engine for KikkoScript.
//!
//! Design choices informed by MoarVM / QRegex, Raku S05, and LPeg:
//! - **Insignificant whitespace & `;;` comments by default**, `:i` (ignorecase),
//!   `:r` / `:token` (ratchet / non-backtracking PEG tokens), `:s` (sigspace),
//!   `:rule` (ratchet + sigspace), and `:a` / `:ascii` (strict ASCII classes).
//! - **Custom `<ws>` override**: defining a `ws` rule in a record grammar
//!   overrides both implicit `:s`/`:rule` sigspace and explicit `<ws>` calls.
//! - **Zero-copy span-based matching with O(1) trail rewind**: matching stores
//!   only `(start, end)` byte offsets on flat append-only trails; no substrings
//!   or AST maps are cloned during backtracking.
//! - **Raku S05 constructs**: Longest-Token Matching `|` vs ordered `||`,
//!   declarative conjunction `&` vs sequential conjunction `&&`,
//!   goal matching `~` (`'(' ~ ')' <expr>` with automatic expected-closer
//!   diagnostics), cut/commit operators `::` (alternation cut) and `:::` (rule cut),
//!   lookaheads `<?before ...>` / `<!before ...>`, silent/negated subrules
//!   `<?rule>` / `<!rule>`, composite character classes `<alpha + [_ -]>` and
//!   `<[\x20..\x7E] - ["\\]>`, hex/Unicode escapes `\xHH` / `\x[HHHH]`,
//!   separator quantifiers `%` / `%%`, and pure parameterized rules
//!   (`<val('lambda')>`, `$0`, `<?eq($0, 'lambda')>`).
//! - **Always-on farthest-failure diagnostics** with `~` goal-matching and
//!   `::` cut priority, 1-based `line`/`col`, failing rule name, expected
//!   tokens, and `found` preview (highlighting invisible `\r`, NUL, NBSP,
//!   and UTF-8 BiDi overrides).
//! - **Configurable resource bounds** (`max_depth`, `max_steps`, `max_bytes`)
//!   and static iterative left-recursion detection.


mod ast;
mod compiled;
mod grammar;
mod highlight;
mod parser;
mod program;
mod types;
mod unicode;
mod vm;

pub use ast::{
    Anchor, BuiltinClass, CharAtom, CharSet, CompositeCharClass, GrammarRuleKind, QuantMode,
    RegexFlags, RegexProgram, RuleArg, RuleCard, RuleSchema, RxNode,
};
pub use compiled::{CompiledGrammar, FirstSet};
pub use highlight::{
    IncrementalHighlighter, LexerState, LineHighlight, TransitionTarget, ViewportHighlights,
    MAX_LEXER_STATE_STACK, SUBLINE_CHECKPOINT_STRIDE,
};
pub use grammar::{
    check_grammar_left_recursion, check_grammar_left_recursion_budgeted, match_grammar_rule_at,
    parse_grammar, parse_grammar_spans, parse_grammar_spans_prechecked,
    scan_grammar_highlights_prechecked, scan_grammar_spans, scan_grammar_spans_prechecked,
};
pub use types::{DEFAULT_MAX_GRAMMAR_BYTES, DEFAULT_MAX_RULE_DEPTH};
pub use program::{split_inline_regex_adverbs, MAX_REGEX_PATTERN_BYTES};
pub use types::{
    flatten_non_overlapping, format_found_at, line_col_at, DfaBranchInspection, DfaFallbackReason,
    DfaFallbackSample, DfaRejectReason, DfaSiteInspectKind, DfaSiteInspection, DfaTableInspection,
    DfaTelemetry, FlatCap, FlatCst, FlatCstNode, FlatScanResult, GrammarInspection, GrammarOptions,
    HighlightSpan, ParseError, ParseErrorKind, ParseNode, PartialScanResult, RegexMatch,
    RegexRuntimeError, RuleId, RuleInspection, SliceContext, SpanNode, TraceEvent, TraceEventKind,
    FLAT_ALIAS_NONE, MAX_DFA_TELEMETRY_SAMPLES,
};
pub use unicode::FoldedChars;

#[cfg(test)]
mod tests;
