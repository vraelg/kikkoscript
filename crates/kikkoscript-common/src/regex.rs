//! Zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]` Raku-inspired regex
//! and composable grammar engine for KikkoScript.
//!
//! Design choices informed by MoarVM / QRegex, Raku S05, and LPeg:
//! - **Insignificant whitespace & `#` comments by default**, `:i` (ignorecase),
//!   `:r` / `:token` (ratchet / non-backtracking PEG tokens), `:s` (sigspace),
//!   `:rule` (ratchet + sigspace), and `:a` / `:ascii` (strict ASCII classes).
//! - **Custom `<ws>` override**: defining a `ws` rule in a record grammar
//!   overrides both implicit `:s`/`:rule` sigspace and explicit `<ws>` calls.
//! - **Zero-copy span-based matching with O(1) trail rewind**: matching stores
//!   only `(start, end)` byte offsets on flat append-only trails; no substrings
//!   or AST maps are cloned during backtracking.
//! - **Raku S05 constructs**: Longest-Token Matching `|` vs ordered `||`,
//!   cut/commit operators `::` (alternation cut) and `:::` (rule cut),
//!   lookaheads `<?before ...>` / `<!before ...>`, silent/negated subrules
//!   `<?rule>` / `<!rule>`, composite character classes `<alpha + [_ -]>` and
//!   `<[\x20..\x7E] - ["\\]>`, hex/Unicode escapes `\xHH` / `\x[HHHH]`,
//!   separator quantifiers `%` / `%%`, and pure parameterized rules
//!   (`<val('lambda')>`, `$0`, `<?eq($0, 'lambda')>`).
//! - **Always-on farthest-failure diagnostics** with `::` cut priority,
//!   1-based `line`/`col`, failing rule name, expected tokens, and `found`
//!   preview (highlighting invisible `\r`, NUL, NBSP, and UTF-8 BiDi overrides).
//! - **Configurable resource bounds** (`max_depth`, `max_steps`, `max_bytes`)
//!   and static iterative left-recursion detection.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::fmt;

/// Adverbs controlling matching behavior (`Qr:i:r:s:a{...}`, `Qr:token:a{...}`, `Qr:rule:a{...}`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct RegexFlags {
    /// `:i` — case-insensitive matching (ASCII-only when `ascii` is also set).
    pub ignore_case: bool,
    /// `:r` / `:token` — ratchet mode (disable quantifier/alternation backtracking).
    pub ratchet: bool,
    /// `:s` — sigspace mode (significant whitespace inserts `<ws>`).
    pub sigspace: bool,
    /// `:a` / `:ascii` — restrict `\d`, `\s`, `\w`, `\h`, `\v`, `<alpha>`,
    /// `<alnum>`, `<space>`, `<word>`, `<ident>`, `<upper>`, `<lower>`,
    /// `<print>`, `<graph>`, `\b`, and `:i` folding strictly to ASCII.
    pub ascii: bool,
}

impl RegexFlags {
    pub fn parse_adverbs(adverbs: &str) -> Result<Self, String> {
        let mut flags = RegexFlags::default();
        for part in adverbs.split(':').filter(|s| !s.is_empty()) {
            match part {
                "i" | "ignorecase" => flags.ignore_case = true,
                "r" | "ratchet" | "token" => flags.ratchet = true,
                "s" | "sigspace" => flags.sigspace = true,
                "rule" => {
                    flags.ratchet = true;
                    flags.sigspace = true;
                }
                "a" | "ascii" => flags.ascii = true,
                other => {
                    return Err(format!(
                        "Unknown regex adverb `:{}` (expected `:i`, `:r`, `:s`, `:a`, `:ascii`, `:token`, or `:rule`)",
                        other
                    ))
                }
            }
        }
        Ok(flags)
    }

    pub fn format_adverbs(self) -> String {
        let mut out = String::new();
        if self.ignore_case {
            out.push_str(":i");
        }
        if self.ratchet {
            out.push_str(":r");
        }
        if self.sigspace {
            out.push_str(":s");
        }
        if self.ascii {
            out.push_str(":a");
        }
        out
    }
}

/// Built-in Raku character/assertion classes (`<digit>`, `<ws>`, `<ident>`, ...).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinClass {
    Alpha,
    Digit,
    Alnum,
    XDigit,
    Space,
    HSpace,
    VSpace,
    Blank,
    Upper,
    Lower,
    Word,
    Print,
    Graph,
    Punct,
    Cntrl,
    /// Raku smart word-boundary whitespace (`\s+` between word chars, `\s*` otherwise),
    /// or the grammar's custom `ws` rule when defined.
    Ws,
    /// Raku identifier (`<[a..z A..Z _]><[a..z A..Z 0..9 _]>*` under `:a`).
    Ident,
}

impl BuiltinClass {
    fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "alpha" => BuiltinClass::Alpha,
            "digit" => BuiltinClass::Digit,
            "alnum" => BuiltinClass::Alnum,
            "xdigit" => BuiltinClass::XDigit,
            "space" => BuiltinClass::Space,
            "hspace" => BuiltinClass::HSpace,
            "vspace" => BuiltinClass::VSpace,
            "blank" => BuiltinClass::Blank,
            "upper" => BuiltinClass::Upper,
            "lower" => BuiltinClass::Lower,
            "word" => BuiltinClass::Word,
            "print" => BuiltinClass::Print,
            "graph" => BuiltinClass::Graph,
            "punct" => BuiltinClass::Punct,
            "cntrl" => BuiltinClass::Cntrl,
            "ws" => BuiltinClass::Ws,
            "ident" => BuiltinClass::Ident,
            _ => return None,
        })
    }

    fn is_single_char(self) -> bool {
        !matches!(self, BuiltinClass::Ws | BuiltinClass::Ident)
    }

    fn matches_char(self, ch: char, ascii: bool) -> bool {
        if ascii {
            return match self {
                BuiltinClass::Alpha => ch.is_ascii_alphabetic(),
                BuiltinClass::Digit => ch.is_ascii_digit(),
                BuiltinClass::Alnum => ch.is_ascii_alphanumeric(),
                BuiltinClass::XDigit => ch.is_ascii_hexdigit(),
                BuiltinClass::Space => {
                    matches!(ch, ' ' | '\t' | '\n' | '\r' | '\x0B' | '\x0C')
                }
                BuiltinClass::HSpace | BuiltinClass::Blank => ch == ' ' || ch == '\t',
                BuiltinClass::VSpace => matches!(ch, '\n' | '\r' | '\x0B' | '\x0C'),
                BuiltinClass::Upper => ch.is_ascii_uppercase(),
                BuiltinClass::Lower => ch.is_ascii_lowercase(),
                BuiltinClass::Word => ch.is_ascii_alphanumeric() || ch == '_',
                BuiltinClass::Print => ('\x20'..='\x7E').contains(&ch),
                BuiltinClass::Graph => ('\x21'..='\x7E').contains(&ch),
                BuiltinClass::Punct => ch.is_ascii_punctuation(),
                BuiltinClass::Cntrl => ch.is_ascii_control(),
                BuiltinClass::Ws | BuiltinClass::Ident => false,
            };
        }
        match self {
            BuiltinClass::Alpha => ch.is_alphabetic(),
            BuiltinClass::Digit => ch.is_ascii_digit(),
            BuiltinClass::Alnum => ch.is_alphanumeric(),
            BuiltinClass::XDigit => ch.is_ascii_hexdigit(),
            BuiltinClass::Space => ch.is_whitespace(),
            BuiltinClass::HSpace => {
                ch.is_whitespace()
                    && !matches!(
                        ch,
                        '\n' | '\r' | '\u{000B}' | '\u{000C}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
                    )
            }
            BuiltinClass::VSpace => matches!(
                ch,
                '\n' | '\r' | '\u{000B}' | '\u{000C}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
            ),
            BuiltinClass::Blank => ch == ' ' || ch == '\t',
            BuiltinClass::Upper => ch.is_uppercase(),
            BuiltinClass::Lower => ch.is_lowercase(),
            BuiltinClass::Word => ch.is_alphanumeric() || ch == '_',
            BuiltinClass::Print => !ch.is_control(),
            BuiltinClass::Graph => !ch.is_control() && !ch.is_whitespace(),
            BuiltinClass::Punct => ch.is_ascii_punctuation(),
            BuiltinClass::Cntrl => ch.is_control(),
            BuiltinClass::Ws | BuiltinClass::Ident => false,
        }
    }
}

/// Custom Raku character class `<[a..z _]>` or negated `<-[\n]>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CharSet {
    pub negated: bool,
    pub chars: Vec<char>,
    pub ranges: Vec<(char, char)>,
}

impl CharSet {
    fn matches(&self, ch: char, ignore_case: bool, ascii: bool) -> bool {
        let mut hit = self
            .chars
            .iter()
            .any(|&c| eq_char(ch, c, ignore_case, ascii));
        if !hit {
            hit = self.ranges.iter().any(|&(lo, hi)| {
                if ignore_case {
                    if ascii {
                        (ch >= lo && ch <= hi)
                            || (ch.is_ascii() && {
                                let l = ch.to_ascii_lowercase();
                                let u = ch.to_ascii_uppercase();
                                (l >= lo && l <= hi) || (u >= lo && u <= hi)
                            })
                    } else {
                        (ch >= lo && ch <= hi)
                            || ch.to_lowercase().any(|c| c >= lo && c <= hi)
                            || ch.to_uppercase().any(|c| c >= lo && c <= hi)
                    }
                } else {
                    ch >= lo && ch <= hi
                }
            });
        }
        if self.negated {
            !hit
        } else {
            hit
        }
    }
}

/// Single operand inside a Raku composite character class (`<alpha + [_ -]>`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CharAtom {
    Builtin(BuiltinClass),
    Set(CharSet),
}

/// Composite Raku character class supporting union (`+`) and set difference (`-`),
/// e.g. `<[\x20..\x7E] - ["\\]>` or `<alpha + [_ -]>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CompositeCharClass {
    pub negated: bool,
    /// `(is_add, atom)`: first entry is always added (`true`); subsequent entries
    /// are union (`true`, `+`) or difference (`false`, `-`).
    pub terms: Vec<(bool, CharAtom)>,
}

impl CompositeCharClass {
    fn matches(&self, ch: char, ignore_case: bool, ascii: bool) -> bool {
        let mut acc = false;
        for (is_add, atom) in &self.terms {
            let hit = match atom {
                CharAtom::Builtin(cls) => cls.matches_char(ch, ascii),
                CharAtom::Set(set) => set.matches(ch, ignore_case, ascii),
            };
            if *is_add {
                acc |= hit;
            } else {
                acc &= !hit;
            }
        }
        if self.negated {
            !acc
        } else {
            acc
        }
    }
}

/// Anchor assertions (`^`, `$`, `^^`, `$$`, `\b`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Anchor {
    StartOfString,
    EndOfString,
    StartOfLine,
    EndOfLine,
    WordBoundary,
}

/// Quantifier greediness / backtracking mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuantMode {
    Greedy,
    Lazy,
    Ratchet,
}

/// Argument passed to a parameterized grammar subrule (`<val('lambda')>` or `<list($0)>`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RuleArg {
    Lit(String),
    Param(usize),
}

/// Compiled Raku regex node.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RxNode {
    Empty,
    Literal(String),
    AnyChar,
    Anchor(Anchor),
    Builtin(BuiltinClass),
    NegBuiltin(BuiltinClass),
    Class(CharSet),
    CompositeClass(CompositeCharClass),
    /// Implicit sigspace boundary inserted by `:s` / `:rule`; dispatches
    /// silently to `grammar["ws"]` if defined, else smart Raku `<ws>`.
    SigSpace,
    /// Raku alternation cut / commit (`::`).
    Commit,
    /// Raku rule-level cut / commit (`:::`).
    CommitRule,
    /// Zero-width positive (`<?before ...>`) or negative (`<!before ...>`) lookahead.
    Lookahead {
        positive: bool,
        body: Box<RxNode>,
    },
    /// Matches the literal string passed as rule parameter `$0`, `$1`, ...
    ParamRef(usize),
    /// Pure zero-width equality guard `<?eq($0, 'val')>` / `<!eq($0, 'val')>`.
    ParamEq {
        index: usize,
        value: String,
        positive: bool,
    },
    Seq(Vec<RxNode>),
    /// Strictly ordered alternation (`||`): first succeeding branch wins.
    AltOrdered(Vec<RxNode>),
    /// Raku S05 Longest-Token Matching alternation (`|`): ranks branches by
    /// declarative prefix length, then exact literal prefix specificity, then
    /// declaration order, with full CPS backtracking (or ratchet cut under `:r`).
    AltLongest(Vec<RxNode>),
    Quant {
        body: Box<RxNode>,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        /// Optional Raku separator (`%` / `%%`).
        sep: Option<Box<RxNode>>,
        trailing_sep: bool,
    },
    PosCapture(Box<RxNode>),
    NamedCapture(String, Box<RxNode>),
    /// Named subrule call (`<rule>`, `<.rule>`, `<?rule>`, `<!rule>`, `<rule('a', $0)>`).
    Subrule {
        name: String,
        silent: bool,
        zero_width: bool,
        negated: bool,
        args: Vec<RuleArg>,
    },
}

/// Immutable compiled Raku-style regular expression (`Data::Regex`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegexProgram {
    pub source: String,
    pub flags: RegexFlags,
    pub root: RxNode,
}

impl fmt::Display for RegexProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Qr{}{{{}}}", self.flags.format_adverbs(), self.source)
    }
}

#[cfg(feature = "proptest")]
impl proptest::arbitrary::Arbitrary for RegexProgram {
    type Parameters = ();
    type Strategy = proptest::strategy::BoxedStrategy<Self>;

    fn arbitrary_with(_args: Self::Parameters) -> Self::Strategy {
        use proptest::prelude::*;
        prop_oneof![
            Just(RegexProgram::compile("<digit>+", RegexFlags::default()).unwrap()),
            Just(RegexProgram::compile("<ident>", RegexFlags::default()).unwrap()),
            Just(RegexProgram::compile("'abc'", RegexFlags::default()).unwrap()),
        ]
        .boxed()
    }
}

/// Match result for a single regex match (`regex-match` / `regex-find-all`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegexMatch {
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub pos: Vec<String>,
}

/// Zero-copy span-only parse tree node produced internally and returned by
/// `grammar-parse-spans`. Stores byte offsets `(start, end)` with zero
/// substring allocation during parsing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanNode {
    pub rule: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, (usize, usize)>,
    pub children: Vec<SpanNode>,
}

impl SpanNode {
    /// Materializes string slices from `input` once after a parse commits.
    pub fn materialize(self, input: &str) -> ParseNode {
        let text = input
            .get(self.start..self.end)
            .unwrap_or("")
            .to_string();
        let captures = self
            .captures
            .into_iter()
            .map(|(k, (s, e))| (k, input.get(s..e).unwrap_or("").to_string()))
            .collect();
        let children = self
            .children
            .into_iter()
            .map(|c| c.materialize(input))
            .collect();
        ParseNode {
            rule: self.rule,
            text,
            start: self.start,
            end: self.end,
            captures,
            children,
        }
    }
}

/// Structured parse tree node produced by `grammar-parse` / `grammar-parse-tree`
/// / `grammar-parse-result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseNode {
    pub rule: String,
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub children: Vec<ParseNode>,
}

/// Resource limits for [`parse_grammar_spans`] / [`parse_grammar_result`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrammarOptions {
    /// Maximum rule call nesting depth (default `96`).
    pub max_depth: usize,
    /// Maximum matcher step budget (default `5_000_000`).
    pub max_steps: usize,
    /// Maximum input length in bytes (default `usize::MAX`).
    pub max_bytes: usize,
}

impl Default for GrammarOptions {
    fn default() -> Self {
        GrammarOptions {
            max_depth: DEFAULT_MAX_RULE_DEPTH,
            max_steps: 5_000_000,
            max_bytes: usize::MAX,
        }
    }
}

/// Structured diagnostic returned on grammar parse failure or resource limit hit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    /// Machine-readable error category (`"Parse-Error"`, `"Max-Depth"`,
    /// `"Step-Budget"`, `"Input-Too-Large"`, `"Missing-Rule"`, `"Left-Recursion"`).
    pub kind: &'static str,
    /// 0-based byte offset of the deepest (or committed) failure.
    pub offset: usize,
    /// 1-based line number at `offset`.
    pub line: usize,
    /// 1-based column (UTF-8 scalar count) at `offset`.
    pub col: usize,
    /// Innermost grammar rule active at `offset`.
    pub rule: String,
    /// Expected tokens/classes collected at `offset`.
    pub expected: Vec<String>,
    /// Concise description of what was found at `offset` (highlighting control/BiDi chars).
    pub found: String,
    /// `true` when failure occurred after a `::` or `:::` cut/commit point.
    pub committed: bool,
    /// Human-readable single-line error message.
    pub message: String,
}

/// Single trace event recorded by `grammar-trace` (backing `@jnthn`-style TUI
/// step-through debugging in `kk debug-grammar`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceEvent {
    pub kind: &'static str,
    pub rule: String,
    pub depth: usize,
    pub offset: usize,
    pub end: usize,
    pub detail: String,
    pub captures: BTreeMap<String, String>,
}

/// Runtime failure while executing a regex or grammar.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegexRuntimeError {
    StepBudgetExceeded,
    OutputLimitExceeded(usize),
    MaxDepthExceeded,
    InputTooLarge(usize),
    MissingRule(String),
    LeftRecursion(Vec<String>),
}

impl fmt::Display for RegexRuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RegexRuntimeError::StepBudgetExceeded => {
                write!(f, "Regex matching exceeded execution step budget")
            }
            RegexRuntimeError::OutputLimitExceeded(limit) => {
                write!(
                    f,
                    "Regex output exceeded maximum memory limit ({} bytes)",
                    limit
                )
            }
            RegexRuntimeError::MaxDepthExceeded => {
                write!(f, "Grammar recursion exceeded maximum rule call depth")
            }
            RegexRuntimeError::InputTooLarge(limit) => {
                write!(
                    f,
                    "Grammar input exceeded maximum byte limit ({} bytes)",
                    limit
                )
            }
            RegexRuntimeError::MissingRule(r) => {
                write!(f, "Grammar has no rule named `{}`", r)
            }
            RegexRuntimeError::LeftRecursion(cycle) => write!(
                f,
                "Left-recursive grammar cycle detected: {}",
                cycle.join(" -> ")
            ),
        }
    }
}

#[inline]
fn eq_char(a: char, b: char, ignore_case: bool, ascii: bool) -> bool {
    if a == b {
        true
    } else if ignore_case {
        if ascii {
            a.is_ascii() && b.is_ascii() && a.eq_ignore_ascii_case(&b)
        } else {
            a.to_lowercase().eq(b.to_lowercase())
        }
    } else {
        false
    }
}

#[inline]
fn is_word_char(ch: char, ascii: bool) -> bool {
    if ascii {
        ch.is_ascii_alphanumeric() || ch == '_'
    } else {
        ch.is_alphanumeric() || ch == '_'
    }
}

#[inline]
fn is_ws_char(ch: char, ascii: bool) -> bool {
    if ascii {
        matches!(ch, ' ' | '\t' | '\n' | '\r' | '\x0B' | '\x0C')
    } else {
        ch.is_whitespace()
    }
}

fn line_col_at(input: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(input.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for ch in input[..clamped].chars() {
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn format_found_at(input: &str, offset: usize) -> String {
    if offset >= input.len() {
        return "end of input".to_string();
    }
    let rest = &input[offset..];
    let Some(first) = rest.chars().next() else {
        return "end of input".to_string();
    };
    match first {
        '\r' => "'\\r' (U+000D)".to_string(),
        '\n' => "'\\n'".to_string(),
        '\0' => "'\\0' (U+0000)".to_string(),
        '\u{00A0}' => "NBSP (U+00A0)".to_string(),
        '\u{200B}' => "ZWSP (U+200B)".to_string(),
        '\u{2028}' => "LS (U+2028)".to_string(),
        '\u{2029}' => "PS (U+2029)".to_string(),
        '\u{FEFF}' => "BOM (U+FEFF)".to_string(),
        c if ('\u{202A}'..='\u{202E}').contains(&c)
            || ('\u{2066}'..='\u{2069}').contains(&c) =>
        {
            format!("BiDi override (U+{:04X})", c as u32)
        }
        c if c.is_control() => format!("control char (U+{:04X})", c as u32),
        _ => {
            let mut snippet = String::new();
            for ch in rest.chars().take(16) {
                if ch == '\n' || ch == '\r' || ch.is_control() {
                    break;
                }
                snippet.push(ch);
            }
            format!("'{}'", snippet)
        }
    }
}

// -----------------------------------------------------------------------------
// Compiler: Raku Regex Surface Syntax -> `RxNode`
// -----------------------------------------------------------------------------

impl RegexProgram {
    /// Parses and compiles a Raku-style regex pattern with optional adverbs.
    pub fn compile(pattern: &str, flags: RegexFlags) -> Result<Self, String> {
        let mut parser = RxParser {
            src: pattern,
            pos: 0,
            flags,
            depth: 0,
        };
        let root = parser.parse_alt(None)?;
        parser.skip_ws_and_comments();
        if parser.pos < parser.src.len() {
            return Err(format!(
                "Unexpected token `{}` at byte {} in regex",
                &parser.src[parser.pos..],
                parser.pos
            ));
        }
        Ok(RegexProgram {
            source: pattern.to_string(),
            flags,
            root,
        })
    }

    /// Searches `input` from the beginning for the first match.
    pub fn find_first(
        &self,
        input: &str,
        step_budget: &mut usize,
    ) -> Result<Option<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut pos = 0usize;
        loop {
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let captures = engine
                    .cap_trail
                    .into_iter()
                    .map(|(k, s, e)| (k, input[s..e].to_string()))
                    .collect();
                let pos_caps = engine
                    .pos_trail
                    .into_iter()
                    .map(|(s, e)| input[s..e].to_string())
                    .collect();
                return Ok(Some(RegexMatch {
                    text: input[pos..end].to_string(),
                    start: pos,
                    end,
                    captures,
                    pos: pos_caps,
                }));
            }
            if pos >= input.len() {
                return Ok(None);
            }
            pos += input[pos..].chars().next().unwrap().len_utf8();
        }
    }

    /// Finds all non-overlapping matches in `input`.
    pub fn find_all(
        &self,
        input: &str,
        step_budget: &mut usize,
    ) -> Result<Vec<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = Vec::new();
        let mut pos = 0usize;
        while pos <= input.len() {
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let captures = engine
                    .cap_trail
                    .into_iter()
                    .map(|(k, s, e)| (k, input[s..e].to_string()))
                    .collect();
                let pos_caps = engine
                    .pos_trail
                    .into_iter()
                    .map(|(s, e)| input[s..e].to_string())
                    .collect();
                out.push(RegexMatch {
                    text: input[pos..end].to_string(),
                    start: pos,
                    end,
                    captures,
                    pos: pos_caps,
                });
                if end > pos {
                    pos = end;
                } else if pos < input.len() {
                    pos += input[pos..].chars().next().unwrap().len_utf8();
                } else {
                    break;
                }
            } else if pos < input.len() {
                pos += input[pos..].chars().next().unwrap().len_utf8();
            } else {
                break;
            }
        }
        Ok(out)
    }

    /// Replaces all non-overlapping matches in `input` with `replacement`.
    pub fn replace_all(
        &self,
        input: &str,
        replacement: &str,
        step_budget: &mut usize,
    ) -> Result<String, RegexRuntimeError> {
        self.replace_all_bounded(input, replacement, step_budget, usize::MAX)
    }

    /// Replaces all non-overlapping matches in `input` with `replacement`,
    /// failing before allocating past `max_output_bytes`.
    pub fn replace_all_bounded(
        &self,
        input: &str,
        replacement: &str,
        step_budget: &mut usize,
        max_output_bytes: usize,
    ) -> Result<String, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = String::with_capacity(input.len().min(max_output_bytes).min(4096));
        let mut cursor = 0usize;
        let mut pos = 0usize;
        while pos <= input.len() {
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let prefix_len = pos.saturating_sub(cursor);
                let next_len = out
                    .len()
                    .saturating_add(prefix_len)
                    .saturating_add(replacement.len());
                if next_len > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                out.push_str(&input[cursor..pos]);
                out.push_str(replacement);
                cursor = end;
                if end > pos {
                    pos = end;
                } else if pos < input.len() {
                    pos += input[pos..].chars().next().unwrap().len_utf8();
                } else {
                    break;
                }
            } else if pos < input.len() {
                pos += input[pos..].chars().next().unwrap().len_utf8();
            } else {
                break;
            }
        }
        let tail_len = input.len().saturating_sub(cursor);
        if out.len().saturating_add(tail_len) > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        out.push_str(&input[cursor..]);
        Ok(out)
    }
}

/// Checks the grammar's static left-call graph for zero-consumption left-recursion
/// cycles iteratively (safe against deep rule chains with zero stack recursion).
pub fn check_grammar_left_recursion(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
) -> Result<(), RegexRuntimeError> {
    let defined: BTreeSet<&str> = grammar.keys().map(String::as_str).collect();
    let mut nullable: BTreeSet<String> = BTreeSet::new();
    // Bounded fixed-point nullability over grammar rules.
    for _ in 0..=grammar.len() {
        let mut changed = false;
        for (name, prog) in grammar {
            if !nullable.contains(name) && node_nullable(&prog.root, &nullable, &defined) {
                nullable.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut edges: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (name, prog) in grammar {
        let mut targets = BTreeSet::new();
        collect_left_calls(&prog.root, &nullable, &defined, &mut targets);
        edges.insert(name.clone(), targets.into_iter().collect());
    }

    // Iterative DFS cycle check over the left-call graph.
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut on_stack: BTreeSet<&str> = BTreeSet::new();
    let mut path: Vec<&str> = Vec::new();
    let mut frames: Vec<(&str, usize)> = Vec::new();

    for rule in grammar.keys() {
        let start = rule.as_str();
        if visited.contains(start) {
            continue;
        }
        visited.insert(start);
        on_stack.insert(start);
        path.push(start);
        frames.push((start, 0));

        while let Some((node, next_idx)) = frames.last_mut() {
            let cur_node = *node;
            let idx = *next_idx;
            let nexts = edges.get(cur_node);
            if let Some(target) = nexts.and_then(|v| v.get(idx)) {
                *next_idx += 1;
                let t = target.as_str();
                if on_stack.contains(t) {
                    let pos = path.iter().position(|x| *x == t).unwrap_or(0);
                    let mut cycle: Vec<String> =
                        path[pos..].iter().map(|s| (*s).to_string()).collect();
                    cycle.push(t.to_string());
                    return Err(RegexRuntimeError::LeftRecursion(cycle));
                }
                if !visited.contains(t) && edges.contains_key(t) {
                    visited.insert(t);
                    on_stack.insert(t);
                    path.push(t);
                    frames.push((t, 0));
                }
            } else {
                frames.pop();
                path.pop();
                on_stack.remove(cur_node);
            }
        }
    }
    Ok(())
}

fn node_nullable(
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
) -> bool {
    match node {
        RxNode::Empty
        | RxNode::Anchor(_)
        | RxNode::Commit
        | RxNode::CommitRule
        | RxNode::Lookahead { .. }
        | RxNode::ParamRef(_)
        | RxNode::ParamEq { .. } => true,
        RxNode::Literal(s) => s.is_empty(),
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if defined_rules.contains("ws") {
                nullable_rules.contains("ws")
            } else {
                true
            }
        }
        RxNode::Builtin(cls) => {
            let name = builtin_class_name(*cls);
            if defined_rules.contains(name) {
                nullable_rules.contains(name)
            } else {
                false
            }
        }
        RxNode::AnyChar
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_) => false,
        RxNode::Seq(xs) => xs
            .iter()
            .all(|x| node_nullable(x, nullable_rules, defined_rules)),
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => xs
            .iter()
            .any(|x| node_nullable(x, nullable_rules, defined_rules)),
        RxNode::Quant { body, min, .. } => {
            *min == 0 || node_nullable(body, nullable_rules, defined_rules)
        }
        RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
            node_nullable(inner, nullable_rules, defined_rules)
        }
        RxNode::Subrule {
            name,
            zero_width,
            negated,
            ..
        } => *zero_width || *negated || nullable_rules.contains(name),
    }
}

fn collect_left_calls(
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
    out: &mut BTreeSet<String>,
) {
    match node {
        RxNode::Subrule { name, .. } => {
            if defined_rules.contains(name.as_str()) {
                out.insert(name.clone());
            }
        }
        RxNode::SigSpace | RxNode::Builtin(BuiltinClass::Ws) => {
            if defined_rules.contains("ws") {
                out.insert("ws".to_string());
            }
        }
        RxNode::Builtin(cls) => {
            let name = builtin_class_name(*cls);
            if defined_rules.contains(name) {
                out.insert(name.to_string());
            }
        }
        RxNode::Lookahead { body, .. } => {
            collect_left_calls(body, nullable_rules, defined_rules, out);
        }
        RxNode::Seq(xs) => {
            for x in xs {
                collect_left_calls(x, nullable_rules, defined_rules, out);
                if !node_nullable(x, nullable_rules, defined_rules) {
                    break;
                }
            }
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                collect_left_calls(x, nullable_rules, defined_rules, out);
            }
        }
        RxNode::Quant { body, sep, .. } => {
            collect_left_calls(body, nullable_rules, defined_rules, out);
            if node_nullable(body, nullable_rules, defined_rules) {
                if let Some(s) = sep {
                    collect_left_calls(s, nullable_rules, defined_rules, out);
                }
            }
        }
        RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
            collect_left_calls(inner, nullable_rules, defined_rules, out);
        }
        _ => {}
    }
}

/// Parses `input` against a composable record grammar starting at `start_rule`
/// (anchored at offset 0), returning zero-copy [`SpanNode`]s or a detailed
/// [`ParseError`] (plus optional [`TraceEvent`] log), while enforcing
/// [`GrammarOptions`].
pub fn parse_grammar_spans(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
) -> (Result<SpanNode, ParseError>, Vec<TraceEvent>) {
    if input.len() > options.max_bytes {
        return (
            Err(ParseError {
                kind: "Input-Too-Large",
                offset: 0,
                line: 1,
                col: 1,
                rule: start_rule.to_string(),
                expected: Vec::new(),
                found: format!("{} bytes", input.len()),
                committed: false,
                message: format!(
                    "Input length ({} bytes) exceeds grammar max_bytes limit ({} bytes)",
                    input.len(),
                    options.max_bytes
                ),
            }),
            Vec::new(),
        );
    }

    if let Err(err) = check_grammar_left_recursion(grammar) {
        return (
            Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
            Vec::new(),
        );
    }
    let Some(root_prog) = grammar.get(start_rule) else {
        let err = RegexRuntimeError::MissingRule(start_rule.to_string());
        return (
            Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
            Vec::new(),
        );
    };

    // Enforce the stricter of caller's `options.max_steps` and fiber's remaining `step_budget`.
    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    let mut matcher = Matcher::new(
        input,
        grammar,
        root_prog.flags,
        &mut effective_budget,
        options.max_depth.max(1),
        record_trace,
        start_rule,
    );
    if record_trace {
        matcher.trace.push(TraceEvent {
            kind: "enter",
            rule: start_rule.to_string(),
            depth: 0,
            offset: 0,
            end: 0,
            detail: root_prog.source.clone(),
            captures: BTreeMap::new(),
        });
    }

    let res = matcher.match_top(&root_prog.root, 0);
    let remaining_budget = *matcher.step_budget;
    let consumed = initial_outer
        .min(options.max_steps)
        .saturating_sub(remaining_budget);
    *step_budget = initial_outer.saturating_sub(consumed);

    match res {
        Ok(MatchSignal::Matched(end)) => {
            let mut captures = BTreeMap::new();
            for (k, s, e) in matcher.cap_trail {
                captures.insert(k, (s, e));
            }
            if record_trace {
                let mat_caps: BTreeMap<String, String> = captures
                    .iter()
                    .map(|(k, &(s, e))| (k.clone(), input[s..e].to_string()))
                    .collect();
                matcher.trace.push(TraceEvent {
                    kind: "match",
                    rule: start_rule.to_string(),
                    depth: 0,
                    offset: 0,
                    end,
                    detail: input[0..end].to_string(),
                    captures: mat_caps,
                });
            }
            let node = SpanNode {
                rule: start_rule.to_string(),
                start: 0,
                end,
                captures,
                children: matcher.child_trail,
            };
            (Ok(node), matcher.trace)
        }
        Ok(MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::CutRule) => {
            let err = matcher.build_parse_error(start_rule);
            if record_trace {
                matcher.trace.push(TraceEvent {
                    kind: "fail",
                    rule: start_rule.to_string(),
                    depth: 0,
                    offset: 0,
                    end: err.offset,
                    detail: err.message.clone(),
                    captures: BTreeMap::new(),
                });
            }
            (Err(err), matcher.trace)
        }
        Err(rt_err) => {
            let pos = matcher.furthest_pos;
            let err = runtime_err_to_parse_error(&rt_err, start_rule, input, pos);
            (Err(err), matcher.trace)
        }
    }
}

fn runtime_err_to_parse_error(
    err: &RegexRuntimeError,
    start_rule: &str,
    input: &str,
    offset: usize,
) -> ParseError {
    let (line, col) = line_col_at(input, offset);
    let kind = match err {
        RegexRuntimeError::StepBudgetExceeded => "Step-Budget",
        RegexRuntimeError::OutputLimitExceeded(_) => "Output-Limit",
        RegexRuntimeError::MaxDepthExceeded => "Max-Depth",
        RegexRuntimeError::InputTooLarge(_) => "Input-Too-Large",
        RegexRuntimeError::MissingRule(_) => "Missing-Rule",
        RegexRuntimeError::LeftRecursion(_) => "Left-Recursion",
    };
    ParseError {
        kind,
        offset,
        line,
        col,
        rule: start_rule.to_string(),
        expected: Vec::new(),
        found: format_found_at(input, offset),
        committed: false,
        message: err.to_string(),
    }
}

/// Parses `input` against a composable record grammar starting at `start_rule`
/// (anchored at offset 0), returning the materialized [`ParseNode`] tree and
/// optional [`TraceEvent`] log (backward-compatible `Option` API).
pub fn parse_grammar(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    step_budget: &mut usize,
    record_trace: bool,
) -> Result<(Option<ParseNode>, Vec<TraceEvent>), RegexRuntimeError> {
    check_grammar_left_recursion(grammar)?;
    if !grammar.contains_key(start_rule) {
        return Err(RegexRuntimeError::MissingRule(start_rule.to_string()));
    }
    let opts = GrammarOptions {
        max_depth: DEFAULT_MAX_RULE_DEPTH,
        max_steps: *step_budget,
        max_bytes: usize::MAX,
    };
    let (res, trace) = parse_grammar_spans(grammar, start_rule, input, opts, step_budget, record_trace);
    match res {
        Ok(span_node) => Ok((Some(span_node.materialize(input)), trace)),
        Err(err) => match err.kind {
            "Step-Budget" => Err(RegexRuntimeError::StepBudgetExceeded),
            "Max-Depth" => Err(RegexRuntimeError::MaxDepthExceeded),
            "Missing-Rule" => Err(RegexRuntimeError::MissingRule(start_rule.to_string())),
            _ => Ok((None, trace)),
        },
    }
}

// -----------------------------------------------------------------------------
// Parser
// -----------------------------------------------------------------------------

const MAX_RX_PARSE_DEPTH: usize = 64;

struct RxParser<'a> {
    src: &'a str,
    pos: usize,
    flags: RegexFlags,
    depth: usize,
}

impl<'a> RxParser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) -> bool {
        let start = self.pos;
        loop {
            while let Some(c) = self.peek() {
                if c.is_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek() == Some('#') {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
                continue;
            }
            break;
        }
        self.pos > start
    }

    fn parse_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            // Parse `||` (lowest precedence, ordered) over `|` (longest-match).
            let mut ordered = vec![self.parse_ltm_alt(stop)?];
            while self.rest().starts_with("||") {
                self.pos += 2;
                ordered.push(self.parse_ltm_alt(stop)?);
            }
            if ordered.len() == 1 {
                Ok(ordered.pop().unwrap())
            } else {
                Ok(RxNode::AltOrdered(ordered))
            }
        })();
        self.depth -= 1;
        res
    }

    fn parse_ltm_alt(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let mut branches = vec![self.parse_seq(stop)?];
        loop {
            self.skip_ws_and_comments();
            if self.rest().starts_with('|') && !self.rest().starts_with("||") {
                self.pos += 1;
                branches.push(self.parse_seq(stop)?);
            } else {
                break;
            }
        }
        if branches.len() == 1 {
            Ok(branches.pop().unwrap())
        } else {
            Ok(RxNode::AltLongest(branches))
        }
    }

    fn parse_seq(&mut self, stop: Option<char>) -> Result<RxNode, String> {
        let mut items: Vec<RxNode> = Vec::new();
        let mut had_leading_ws = self.skip_ws_and_comments();

        loop {
            let Some(ch) = self.peek() else {
                break;
            };
            if Some(ch) == stop || ch == '|' {
                break;
            }
            // In `:s` / `:rule` mode, whitespace between items inserts `SigSpace`.
            if self.flags.sigspace && had_leading_ws && !items.is_empty() {
                items.push(RxNode::SigSpace);
            }
            let atom = self.parse_quantified()?;
            items.push(atom);
            had_leading_ws = self.skip_ws_and_comments();
        }

        // In `:s` / `:rule` mode, trailing whitespace after an atom inside a
        // rule or group also inserts `SigSpace` (matching Raku `rule` semantics
        // so `<pair>+` automatically skips inter-item whitespace and comments).
        if self.flags.sigspace && had_leading_ws && !items.is_empty() {
            items.push(RxNode::SigSpace);
        }

        match items.len() {
            0 => Ok(RxNode::Empty),
            1 => Ok(items.pop().unwrap()),
            _ => Ok(RxNode::Seq(items)),
        }
    }

    fn parse_quantified(&mut self) -> Result<RxNode, String> {
        let atom = self.parse_atom()?;
        if matches!(atom, RxNode::Commit | RxNode::CommitRule) {
            return Ok(atom);
        }
        // Quantifiers attach directly (or after whitespace only for `**`, `%`, `%%`).
        let saved = self.pos;
        self.skip_ws_and_comments();
        let (min, max) = if self.rest().starts_with("**") {
            self.pos += 2;
            self.skip_ws_and_comments();
            self.parse_range_quant()?
        } else {
            self.pos = saved;
            match self.peek() {
                Some('+') => {
                    self.bump();
                    (1, None)
                }
                Some('*') => {
                    self.bump();
                    (0, None)
                }
                Some('?') => {
                    self.bump();
                    (0, Some(1))
                }
                _ => return Ok(atom),
            }
        };

        let mode = match self.peek() {
            Some('?') => {
                self.bump();
                QuantMode::Lazy
            }
            // Distinguish postfix ratchet modifier `:` from cut operator `::`.
            Some(':') if !self.rest().starts_with("::") => {
                self.bump();
                QuantMode::Ratchet
            }
            _ if self.flags.ratchet => QuantMode::Ratchet,
            _ => QuantMode::Greedy,
        };

        // Optional Raku separator `%` or `%%`
        let sep_saved = self.pos;
        self.skip_ws_and_comments();
        let (sep, trailing_sep) = if self.rest().starts_with("%%") {
            self.pos += 2;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![RxNode::SigSpace, raw_sep, RxNode::SigSpace])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), true)
        } else if self.rest().starts_with('%') {
            self.pos += 1;
            self.skip_ws_and_comments();
            let raw_sep = self.parse_atom()?;
            let s = if self.flags.sigspace {
                RxNode::Seq(vec![RxNode::SigSpace, raw_sep, RxNode::SigSpace])
            } else {
                raw_sep
            };
            (Some(Box::new(s)), false)
        } else {
            self.pos = sep_saved;
            (None, false)
        };

        Ok(RxNode::Quant {
            body: Box::new(atom),
            min,
            max,
            mode,
            sep,
            trailing_sep,
        })
    }

    fn parse_range_quant(&mut self) -> Result<(usize, Option<usize>), String> {
        let min = self.parse_usize()?;
        self.skip_ws_and_comments();
        if self.rest().starts_with("..") {
            self.pos += 2;
            self.skip_ws_and_comments();
            if self.peek() == Some('*') {
                self.bump();
                Ok((min, None))
            } else {
                let max = self.parse_usize()?;
                if max < min {
                    return Err(format!("Quantifier range `{}..{}` has max < min", min, max));
                }
                Ok((min, Some(max)))
            }
        } else {
            Ok((min, Some(min)))
        }
    }

    fn parse_usize(&mut self) -> Result<usize, String> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                self.bump();
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!(
                "Expected integer count at byte {}",
                self.pos
            ));
        }
        self.src[start..self.pos]
            .parse::<usize>()
            .map_err(|_| "Quantifier count overflow".to_string())
    }

    fn parse_atom(&mut self) -> Result<RxNode, String> {
        let Some(ch) = self.peek() else {
            return Err("Unexpected end of regex".to_string());
        };
        match ch {
            '\'' | '"' => self.parse_quoted_literal(ch),
            '.' => {
                self.bump();
                Ok(RxNode::AnyChar)
            }
            ':' => {
                if self.rest().starts_with(":::") {
                    self.pos += 3;
                    Ok(RxNode::CommitRule)
                } else if self.rest().starts_with("::") {
                    self.pos += 2;
                    Ok(RxNode::Commit)
                } else {
                    Err("Unexpected `:` in regex (use `::` for alternation cut, `:::` for rule cut, or `':'` for literal)".to_string())
                }
            }
            '^' => {
                self.bump();
                if self.peek() == Some('^') {
                    self.bump();
                    Ok(RxNode::Anchor(Anchor::StartOfLine))
                } else {
                    Ok(RxNode::Anchor(Anchor::StartOfString))
                }
            }
            '$' => {
                if self.rest().starts_with("$<") {
                    self.parse_named_capture()
                } else if self
                    .rest()
                    .as_bytes()
                    .get(1)
                    .is_some_and(|b| b.is_ascii_digit())
                {
                    self.bump(); // '$'
                    let idx = self.parse_usize()?;
                    Ok(RxNode::ParamRef(idx))
                } else {
                    self.bump();
                    if self.peek() == Some('$') {
                        self.bump();
                        Ok(RxNode::Anchor(Anchor::EndOfLine))
                    } else {
                        Ok(RxNode::Anchor(Anchor::EndOfString))
                    }
                }
            }
            '\\' => self.parse_escape_atom(),
            '[' => {
                self.bump();
                let inner = self.parse_alt(Some(']'))?;
                if self.bump() != Some(']') {
                    return Err("Unclosed `[` group in regex".to_string());
                }
                Ok(inner)
            }
            '(' => {
                self.bump();
                let inner = self.parse_alt(Some(')'))?;
                if self.bump() != Some(')') {
                    return Err("Unclosed `(` capture group in regex".to_string());
                }
                Ok(RxNode::PosCapture(Box::new(inner)))
            }
            '<' => self.parse_angle_assertion(),
            c if c.is_alphanumeric() || c == '_' => {
                let mut lit = String::new();
                while let Some(nc) = self.peek() {
                    if nc.is_alphanumeric() || nc == '_' {
                        // Stop before a quantified last character so `ab+` quantifies only `b`.
                        let next_pos = self.pos + nc.len_utf8();
                        let next_ch = self.src[next_pos..].chars().next();
                        if !lit.is_empty() && matches!(next_ch, Some('+' | '*' | '?')) {
                            break;
                        }
                        self.bump();
                        lit.push(nc);
                    } else {
                        break;
                    }
                }
                Ok(RxNode::Literal(lit))
            }
            other => Err(format!(
                "Unexpected character `{}` in regex (quote literal punctuation with `'{}'`)",
                other, other
            )),
        }
    }

    fn parse_hex_escape(&mut self) -> Result<char, String> {
        if self.peek() == Some('[') {
            self.bump(); // '['
            let start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_ascii_hexdigit() {
                    self.bump();
                } else {
                    break;
                }
            }
            let hex = &self.src[start..self.pos];
            if hex.is_empty() || hex.len() > 6 {
                return Err(format!("Invalid Unicode hex escape `\\x[{}]`", hex));
            }
            if self.bump() != Some(']') {
                return Err("Expected closing `]` in `\\x[...]` hex escape".to_string());
            }
            let code = u32::from_str_radix(hex, 16)
                .map_err(|_| format!("Invalid hex code point `{}`", hex))?;
            char::from_u32(code)
                .ok_or_else(|| format!("Invalid Unicode scalar value `U+{:04X}`", code))
        } else {
            let start = self.pos;
            for _ in 0..2 {
                match self.bump() {
                    Some(c) if c.is_ascii_hexdigit() => {}
                    _ => {
                        return Err(
                            "Expected two hex digits after `\\x` (or `\\x[HHHH]` for Unicode)"
                                .to_string(),
                        )
                    }
                }
            }
            let hex = &self.src[start..self.pos];
            let code = u32::from_str_radix(hex, 16)
                .map_err(|_| format!("Invalid hex escape `\\x{}`", hex))?;
            char::from_u32(code).ok_or_else(|| format!("Invalid char `\\x{}`", hex))
        }
    }

    fn parse_quoted_string_raw(&mut self, quote: char) -> Result<String, String> {
        self.bump(); // opening quote
        let mut out = String::new();
        while let Some(c) = self.bump() {
            if c == quote {
                return Ok(out);
            }
            if c == '\\' {
                let Some(esc) = self.bump() else {
                    return Err("Unterminated escape inside quoted regex literal".to_string());
                };
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '0' => out.push('\0'),
                    'e' => out.push('\x1B'),
                    'f' => out.push('\x0C'),
                    'x' => out.push(self.parse_hex_escape()?),
                    '\\' => out.push('\\'),
                    '\'' => out.push('\''),
                    '"' => out.push('"'),
                    other => out.push(other),
                }
            } else {
                out.push(c);
            }
        }
        Err(format!("Unterminated `{}` literal in regex", quote))
    }

    fn parse_quoted_literal(&mut self, quote: char) -> Result<RxNode, String> {
        Ok(RxNode::Literal(self.parse_quoted_string_raw(quote)?))
    }

    fn parse_escape_atom(&mut self) -> Result<RxNode, String> {
        self.bump(); // '\'
        let Some(c) = self.bump() else {
            return Err("Trailing backslash in regex".to_string());
        };
        Ok(match c {
            'd' => RxNode::Builtin(BuiltinClass::Digit),
            'D' => RxNode::NegBuiltin(BuiltinClass::Digit),
            'w' => RxNode::Builtin(BuiltinClass::Word),
            'W' => RxNode::NegBuiltin(BuiltinClass::Word),
            's' => RxNode::Builtin(BuiltinClass::Space),
            'S' => RxNode::NegBuiltin(BuiltinClass::Space),
            'h' => RxNode::Builtin(BuiltinClass::HSpace),
            'H' => RxNode::NegBuiltin(BuiltinClass::HSpace),
            'v' => RxNode::Builtin(BuiltinClass::VSpace),
            'V' => RxNode::NegBuiltin(BuiltinClass::VSpace),
            'b' => RxNode::Anchor(Anchor::WordBoundary),
            'n' => RxNode::Literal("\n".to_string()),
            'r' => RxNode::Literal("\r".to_string()),
            't' => RxNode::Literal("\t".to_string()),
            '0' => RxNode::Literal("\0".to_string()),
            'e' => RxNode::Literal("\x1B".to_string()),
            'f' => RxNode::Literal("\x0C".to_string()),
            'x' => RxNode::Literal(self.parse_hex_escape()?.to_string()),
            other => RxNode::Literal(other.to_string()),
        })
    }

    fn parse_named_capture(&mut self) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = (|| {
            self.pos += 2; // "$<"
            let start = self.pos;
            while let Some(c) = self.peek() {
                if c == '>' {
                    break;
                }
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    return Err(format!("Invalid character `{}` in `$<name>` capture", c));
                }
            }
            let name = self.src[start..self.pos].to_string();
            if name.is_empty() {
                return Err("Empty capture name in `$<>`".to_string());
            }
            if self.bump() != Some('>') {
                return Err("Expected `>` closing `$<name>` capture".to_string());
            }
            self.skip_ws_and_comments();
            if self.bump() != Some('=') {
                return Err(format!("Expected `=` after `$<{}>` capture", name));
            }
            self.skip_ws_and_comments();
            let body = self.parse_quantified()?;
            Ok(RxNode::NamedCapture(name, Box::new(body)))
        })();
        self.depth -= 1;
        res
    }

    fn parse_angle_assertion(&mut self) -> Result<RxNode, String> {
        if self.depth >= MAX_RX_PARSE_DEPTH {
            return Err("Regex nesting exceeded maximum parser depth".to_string());
        }
        self.depth += 1;
        let res = self.parse_angle_assertion_inner();
        self.depth -= 1;
        res
    }

    fn parse_angle_assertion_inner(&mut self) -> Result<RxNode, String> {
        self.bump(); // '<'
        self.skip_ws_and_comments();

        // Zero-width assertions & silent/negated subrules: `<?...>`, `<!...>`
        if matches!(self.peek(), Some('?' | '!')) {
            let positive = self.bump() == Some('?');
            self.skip_ws_and_comments();
            let name_start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    break;
                }
            }
            let kw = self.src[name_start..self.pos].to_string();
            if kw.is_empty() {
                return Err("Expected assertion or rule name after `<?` or `<!`".to_string());
            }
            if kw == "before" {
                self.skip_ws_and_comments();
                let prev_sigspace = self.flags.sigspace;
                // Lookahead inherits current flags cleanly.
                let body = self.parse_alt(Some('>'))?;
                self.flags.sigspace = prev_sigspace;
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?before ...>` / `<!before ...>`".to_string());
                }
                return Ok(RxNode::Lookahead {
                    positive,
                    body: Box::new(body),
                });
            }
            if kw == "eq" {
                self.skip_ws_and_comments();
                if self.bump() != Some('(') {
                    return Err("Expected `($0, 'value')` after `<?eq` / `<!eq`".to_string());
                }
                self.skip_ws_and_comments();
                if self.bump() != Some('$') {
                    return Err("Expected `$0` parameter reference as first argument of `<?eq(...)>`".to_string());
                }
                let index = self.parse_usize()?;
                self.skip_ws_and_comments();
                if self.bump() != Some(',') {
                    return Err("Expected `,` in `<?eq($n, 'value')>`".to_string());
                }
                self.skip_ws_and_comments();
                let quote = match self.peek() {
                    Some(q @ ('\'' | '"')) => q,
                    _ => {
                        return Err("Expected quoted string literal as second argument of `<?eq($n, 'value')>`".to_string())
                    }
                };
                let value = self.parse_quoted_string_raw(quote)?;
                self.skip_ws_and_comments();
                if self.bump() != Some(')') {
                    return Err("Expected closing `)` in `<?eq(...)>`".to_string());
                }
                self.skip_ws_and_comments();
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?eq(...)>`".to_string());
                }
                return Ok(RxNode::ParamEq {
                    index,
                    value,
                    positive,
                });
            }
            let args = self.parse_optional_rule_args()?;
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err(format!("Expected closing `>` after `<{}{}`", if positive { "?" } else { "!" }, kw));
            }
            if args.is_empty() {
                if let Some(cls) = BuiltinClass::from_name(&kw) {
                    let node = RxNode::Builtin(cls);
                    return Ok(RxNode::Lookahead {
                        positive,
                        body: Box::new(node),
                    });
                }
            }
            return Ok(RxNode::Subrule {
                name: kw,
                silent: true,
                zero_width: true,
                negated: !positive,
                args,
            });
        }

        // Silent (non-capturing) consuming subrule `<.rule>` / `<.ws>` (Raku S05).
        if self.peek() == Some('.') {
            self.bump();
            self.skip_ws_and_comments();
            let name_start = self.pos;
            while let Some(c) = self.peek() {
                if c.is_alphanumeric() || c == '_' || c == '-' {
                    self.bump();
                } else {
                    break;
                }
            }
            let name = self.src[name_start..self.pos].to_string();
            if name.is_empty() {
                return Err("Expected rule name after `<.`".to_string());
            }
            let args = self.parse_optional_rule_args()?;
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err(format!("Expected closing `>` after `<.{}`", name));
            }
            if name == "ws" && args.is_empty() {
                return Ok(RxNode::SigSpace);
            }
            return Ok(RxNode::Subrule {
                name,
                silent: true,
                zero_width: false,
                negated: false,
                args,
            });
        }

        let negated = if self.peek() == Some('-') {
            self.bump();
            self.skip_ws_and_comments();
            true
        } else if self.peek() == Some('+') {
            self.bump();
            self.skip_ws_and_comments();
            false
        } else {
            false
        };

        // Custom or composite character class `<[a..z _]>`, `<-[\n]>`, `<[\x20..\x7E] - ["\\]>`
        if self.peek() == Some('[') {
            let first = self.parse_bracket_char_set()?;
            return self.finish_char_class(negated, CharAtom::Set(first));
        }

        // Named built-in class or grammar subrule `<ident>`, `<digit>`, `<alpha + [_]>`, `<val('lambda')>`
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c.is_alphanumeric() || c == '_' || c == '-' {
                self.bump();
            } else {
                break;
            }
        }
        let name = self.src[start..self.pos].to_string();
        if name.is_empty() {
            return Err("Empty `<...>` assertion in regex".to_string());
        }

        // Check for composite character class arithmetic (`<alpha + [_ -]>`, `<space - [\r]>`).
        let saved = self.pos;
        self.skip_ws_and_comments();
        if matches!(self.peek(), Some('+' | '-')) {
            let Some(cls) = BuiltinClass::from_name(&name) else {
                return Err(format!(
                    "Cannot use character-class arithmetic on non-builtin `{}`",
                    name
                ));
            };
            if !cls.is_single_char() {
                return Err(format!(
                    "Cannot use multi-character class `<{}>` inside composite character class",
                    name
                ));
            }
            return self.finish_char_class(negated, CharAtom::Builtin(cls));
        }
        self.pos = saved;

        let args = self.parse_optional_rule_args()?;
        self.skip_ws_and_comments();
        if self.bump() != Some('>') {
            return Err(format!("Expected closing `>` after `<{}`", name));
        }

        if args.is_empty() {
            if let Some(cls) = BuiltinClass::from_name(&name) {
                if negated {
                    if !cls.is_single_char() {
                        return Err(format!("Cannot negate multi-character class `<-{}>`", name));
                    }
                    return Ok(RxNode::NegBuiltin(cls));
                } else {
                    return Ok(RxNode::Builtin(cls));
                }
            }
        }
        if negated {
            return Err(format!("Negated subrule `<-{}>` is not supported (use `<!{}>` for negative assertion)", name, name));
        }
        Ok(RxNode::Subrule {
            name,
            silent: false,
            zero_width: false,
            negated: false,
            args,
        })
    }

    fn parse_optional_rule_args(&mut self) -> Result<Vec<RuleArg>, String> {
        if self.peek() != Some('(') {
            return Ok(Vec::new());
        }
        self.bump(); // '('
        let mut args = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.peek() == Some(')') {
                self.bump();
                break;
            }
            let arg = match self.peek() {
                Some(q @ ('\'' | '"')) => RuleArg::Lit(self.parse_quoted_string_raw(q)?),
                Some('$') => {
                    self.bump();
                    RuleArg::Param(self.parse_usize()?)
                }
                Some(other) => {
                    return Err(format!(
                        "Expected quoted literal or `$n` parameter in subrule arguments, found `{}`",
                        other
                    ))
                }
                None => return Err("Unterminated subrule argument list `(`".to_string()),
            };
            args.push(arg);
            self.skip_ws_and_comments();
            match self.peek() {
                Some(',') => {
                    self.bump();
                }
                Some(')') => {
                    self.bump();
                    break;
                }
                other => {
                    return Err(format!(
                        "Expected `,` or `)` in subrule argument list, found `{:?}`",
                        other
                    ))
                }
            }
        }
        Ok(args)
    }

    fn finish_char_class(&mut self, negated: bool, first: CharAtom) -> Result<RxNode, String> {
        let mut terms = vec![(true, first)];
        loop {
            self.skip_ws_and_comments();
            let is_add = match self.peek() {
                Some('+') => {
                    self.bump();
                    true
                }
                Some('-') => {
                    self.bump();
                    false
                }
                Some('>') => {
                    self.bump();
                    break;
                }
                other => {
                    return Err(format!(
                        "Expected `+`, `-`, or `>` in character class, found `{:?}`",
                        other
                    ))
                }
            };
            self.skip_ws_and_comments();
            let atom = if self.peek() == Some('[') {
                CharAtom::Set(self.parse_bracket_char_set()?)
            } else {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if c.is_alphanumeric() || c == '_' || c == '-' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let bname = &self.src[start..self.pos];
                let Some(cls) = BuiltinClass::from_name(bname) else {
                    return Err(format!(
                        "Unknown built-in class `{}` inside composite character class",
                        bname
                    ));
                };
                if !cls.is_single_char() {
                    return Err(format!(
                        "Multi-character class `<{}>` cannot be combined inside composite character class",
                        bname
                    ));
                }
                CharAtom::Builtin(cls)
            };
            terms.push((is_add, atom));
        }

        if terms.len() == 1 {
            if let (_, CharAtom::Set(mut set)) = terms.pop().unwrap() {
                set.negated = negated;
                return Ok(RxNode::Class(set));
            }
        }
        Ok(RxNode::CompositeClass(CompositeCharClass {
            negated,
            terms,
        }))
    }

    fn parse_bracket_char_set(&mut self) -> Result<CharSet, String> {
        self.bump(); // '['
        let mut chars = Vec::new();
        let mut ranges = Vec::new();

        loop {
            // In Raku `<[ ... ]>`, unescaped spaces/tabs/newlines are ignored.
            while let Some(c) = self.peek() {
                if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                    self.bump();
                } else {
                    break;
                }
            }
            let Some(ch) = self.peek() else {
                return Err("Unterminated `<[...]` character class in regex".to_string());
            };
            if ch == ']' {
                self.bump();
                break;
            }
            let first = self.parse_class_char()?;
            // Skip insignificant whitespace before `..` so `<[a .. z]>` and
            // `<[\x20 .. \x7E]>` work just like `<[a..z]>`.
            let saved_ws_pos = self.pos;
            while let Some(c) = self.peek() {
                if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.rest().starts_with("..") {
                self.pos += 2;
                while let Some(c) = self.peek() {
                    if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let end = self.parse_class_char()?;
                if end < first {
                    return Err(format!(
                        "Character range `{}..{}` is reversed in character class",
                        first, end
                    ));
                }
                ranges.push((first, end));
            } else {
                self.pos = saved_ws_pos;
                chars.push(first);
            }
        }

        Ok(CharSet {
            negated: false,
            chars,
            ranges,
        })
    }

    fn parse_class_char(&mut self) -> Result<char, String> {
        let Some(c) = self.bump() else {
            return Err("Unexpected end inside character class".to_string());
        };
        if c == '\\' {
            let Some(esc) = self.bump() else {
                return Err("Trailing backslash inside character class".to_string());
            };
            Ok(match esc {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                's' => ' ',
                '0' => '\0',
                'e' => '\x1B',
                'f' => '\x0C',
                'x' => self.parse_hex_escape()?,
                other => other,
            })
        } else {
            Ok(c)
        }
    }
}

// -----------------------------------------------------------------------------
// Trail-Based Zero-Copy Step-Budgeted Backtracking / Ratchet / LTM Matcher
// -----------------------------------------------------------------------------

pub const DEFAULT_MAX_RULE_DEPTH: usize = 96;

/// O(1) Copy backtrack checkpoint into `Matcher`'s flat trails (24 bytes, zero heap allocs).
#[derive(Debug, Clone, Copy)]
struct Mark {
    cap_len: usize,
    pos_len: usize,
    child_len: usize,
}

/// Control-flow signal returned by matcher operations so `::` and `:::` cut
/// cleanly across sequences, alternations, quantifiers, and subrules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MatchSignal {
    Matched(usize),
    Fail,
    CutAlt,
    CutRule,
}

/// Declarative prefix score for Raku S05 Longest-Token Matching (`|`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LtmScore {
    decl_len: usize,
    lit_prefix: usize,
    still_lit: bool,
}

impl LtmScore {
    const fn zero() -> Self {
        LtmScore {
            decl_len: 0,
            lit_prefix: 0,
            still_lit: true,
        }
    }

    fn key(self) -> (usize, usize) {
        (self.decl_len, self.lit_prefix)
    }
}

fn describe_expected_atom(node: &RxNode) -> Option<String> {
    match node {
        RxNode::Literal(s) => Some(format!("'{}'", s)),
        RxNode::AnyChar => Some(".".to_string()),
        RxNode::Anchor(a) => Some(
            match a {
                Anchor::StartOfString => "^",
                Anchor::EndOfString => "$",
                Anchor::StartOfLine => "^^",
                Anchor::EndOfLine => "$$",
                Anchor::WordBoundary => "\\b",
            }
            .to_string(),
        ),
        RxNode::Builtin(c) => Some(format!("<{}>", builtin_class_name(*c))),
        RxNode::NegBuiltin(c) => Some(format!("<-{}>", builtin_class_name(*c))),
        RxNode::Class(cs) => {
            if cs.negated {
                Some("<-[...]>".to_string())
            } else {
                Some("<[...]>".to_string())
            }
        }
        RxNode::CompositeClass(cc) => {
            if cc.negated {
                Some("<-[...]>".to_string())
            } else {
                Some("<[...]>".to_string())
            }
        }
        RxNode::Subrule {
            name,
            negated: false,
            ..
        } => Some(format!("<{}>", name)),
        _ => None,
    }
}

fn builtin_class_name(cls: BuiltinClass) -> &'static str {
    match cls {
        BuiltinClass::Alpha => "alpha",
        BuiltinClass::Digit => "digit",
        BuiltinClass::Alnum => "alnum",
        BuiltinClass::XDigit => "xdigit",
        BuiltinClass::Space => "space",
        BuiltinClass::HSpace => "hspace",
        BuiltinClass::VSpace => "vspace",
        BuiltinClass::Blank => "blank",
        BuiltinClass::Upper => "upper",
        BuiltinClass::Lower => "lower",
        BuiltinClass::Word => "word",
        BuiltinClass::Print => "print",
        BuiltinClass::Graph => "graph",
        BuiltinClass::Punct => "punct",
        BuiltinClass::Cntrl => "cntrl",
        BuiltinClass::Ws => "ws",
        BuiltinClass::Ident => "ident",
    }
}

struct Matcher<'a> {
    input: &'a str,
    grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
    flags: RegexFlags,
    step_budget: &'a mut usize,
    max_depth: usize,
    record_trace: bool,
    trace: Vec<TraceEvent>,
    /// Flat zero-copy span trails (rolled back in O(1) via `Mark`).
    cap_trail: Vec<(String, usize, usize)>,
    pos_trail: Vec<(usize, usize)>,
    child_trail: Vec<SpanNode>,
    /// Active rule parameter stack (for parameterized rules `<val('lambda')>`).
    param_stack: Vec<Vec<String>>,
    /// Always-on farthest-failure diagnostic tracking.
    current_rule: String,
    furthest_pos: usize,
    furthest_rule: String,
    furthest_expected: Vec<String>,
    /// Highest committed (`::` / `:::`) failure, taking precedence over non-committed misses.
    committed_fail: Option<(usize, String, Vec<String>)>,
    /// Non-zero inside negative lookahead (`<!before>` / `<!rule>`) so rejected
    /// negative patterns never pollute expected tokens.
    suppress_failures: usize,
}

impl<'a> Matcher<'a> {
    fn new(
        input: &'a str,
        grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
        flags: RegexFlags,
        step_budget: &'a mut usize,
        max_depth: usize,
        record_trace: bool,
        start_rule: &str,
    ) -> Self {
        Matcher {
            input,
            grammar,
            flags,
            step_budget,
            max_depth,
            record_trace,
            trace: Vec::new(),
            cap_trail: Vec::new(),
            pos_trail: Vec::new(),
            child_trail: Vec::new(),
            param_stack: Vec::new(),
            current_rule: start_rule.to_string(),
            furthest_pos: 0,
            furthest_rule: start_rule.to_string(),
            furthest_expected: Vec::new(),
            committed_fail: None,
            suppress_failures: 0,
        }
    }

    #[inline]
    fn mark(&self) -> Mark {
        Mark {
            cap_len: self.cap_trail.len(),
            pos_len: self.pos_trail.len(),
            child_len: self.child_trail.len(),
        }
    }

    #[inline]
    fn rewind(&mut self, m: Mark) {
        self.cap_trail.truncate(m.cap_len);
        self.pos_trail.truncate(m.pos_len);
        self.child_trail.truncate(m.child_len);
    }

    #[inline]
    fn current_param(&self, index: usize) -> Option<&str> {
        self.param_stack
            .last()
            .and_then(|frame| frame.get(index))
            .map(String::as_str)
    }

    #[inline]
    fn tick(&mut self) -> Result<(), RegexRuntimeError> {
        if *self.step_budget == 0 {
            return Err(RegexRuntimeError::StepBudgetExceeded);
        }
        *self.step_budget -= 1;
        Ok(())
    }

    #[inline]
    fn note_failure(&mut self, pos: usize, node: &RxNode) {
        if self.suppress_failures > 0 || pos < self.furthest_pos {
            return;
        }
        let Some(desc) = describe_expected_atom(node) else {
            return;
        };
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_rule.clone_from(&self.current_rule);
            self.furthest_expected.clear();
            self.furthest_expected.push(desc);
        } else if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(&desc) {
            self.furthest_expected.push(desc);
        }
    }

    fn note_failure_desc(&mut self, pos: usize, desc: String) {
        if self.suppress_failures > 0 || pos < self.furthest_pos {
            return;
        }
        if pos > self.furthest_pos {
            self.furthest_pos = pos;
            self.furthest_rule.clone_from(&self.current_rule);
            self.furthest_expected.clear();
            self.furthest_expected.push(desc);
        } else if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(&desc) {
            self.furthest_expected.push(desc);
        }
    }

    fn record_committed_failure(&mut self) {
        let cand = (
            self.furthest_pos,
            self.furthest_rule.clone(),
            self.furthest_expected.clone(),
        );
        match &self.committed_fail {
            None => self.committed_fail = Some(cand),
            Some((prev_pos, _, _)) if cand.0 >= *prev_pos => self.committed_fail = Some(cand),
            _ => {}
        }
    }

    fn build_parse_error(&self, start_rule: &str) -> ParseError {
        let (offset, rule, expected, committed) = if let Some((p, r, exp)) = &self.committed_fail {
            (*p, r.clone(), exp.clone(), true)
        } else {
            let r = if self.furthest_rule.is_empty() {
                start_rule.to_string()
            } else {
                self.furthest_rule.clone()
            };
            (self.furthest_pos, r, self.furthest_expected.clone(), false)
        };
        let (line, col) = line_col_at(self.input, offset);
        let found = format_found_at(self.input, offset);
        let message = if expected.is_empty() {
            format!(
                "Parse failed in <{}> at line {}:{} (found {})",
                rule, line, col, found
            )
        } else {
            format!(
                "Expected {} in <{}> at line {}:{} (found {})",
                expected.join(" or "),
                rule,
                line,
                col,
                found
            )
        };
        ParseError {
            kind: "Parse-Error",
            offset,
            line,
            col,
            rule,
            expected,
            found,
            committed,
            message,
        }
    }

    fn current_trace_captures(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for (k, s, e) in &self.cap_trail {
            out.insert(k.clone(), self.input[*s..*e].to_string());
        }
        out
    }

    fn match_top(
        &mut self,
        node: &RxNode,
        pos: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.match_node(node, pos, 0)
    }

    fn match_node(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty | RxNode::Commit | RxNode::CommitRule => Ok(MatchSignal::Matched(pos)),
            RxNode::Literal(lit) => match self.match_literal(lit, pos) {
                Some(end) => Ok(MatchSignal::Matched(end)),
                None => {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            },
            RxNode::ParamRef(idx) => {
                let Some(lit) = self.current_param(*idx).map(str::to_string) else {
                    self.note_failure_desc(pos, format!("${}", idx));
                    return Ok(MatchSignal::Fail);
                };
                match self.match_literal(&lit, pos) {
                    Some(end) => Ok(MatchSignal::Matched(end)),
                    None => {
                        self.note_failure_desc(pos, format!("'{}'", lit));
                        Ok(MatchSignal::Fail)
                    }
                }
            }
            RxNode::ParamEq {
                index,
                value,
                positive,
            } => {
                let eq = self.current_param(*index) == Some(value.as_str());
                if eq == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::AnyChar => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if ch == '\n' {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                }
                Ok(MatchSignal::Matched(pos + ch.len_utf8()))
            }
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, pos) {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::SigSpace => self.match_ws(pos, depth),
            RxNode::Builtin(BuiltinClass::Ws) => self.match_ws(pos, depth),
            RxNode::Builtin(cls) => {
                let bname = builtin_class_name(*cls);
                if self.grammar.contains_key(bname) {
                    return self.match_subrule(bname, false, false, false, &[], pos, depth);
                }
                match self.match_builtin(*cls, pos)? {
                    Some(end) => Ok(MatchSignal::Matched(end)),
                    None => {
                        self.note_failure(pos, node);
                        Ok(MatchSignal::Fail)
                    }
                }
            }
            RxNode::NegBuiltin(cls) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if !cls.matches_char(ch, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Class(set) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if set.matches(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::CompositeClass(cc) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if cc.matches(ch, self.flags.ignore_case, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Lookahead { positive, body } => {
                let m = self.mark();
                if !*positive {
                    self.suppress_failures += 1;
                }
                let res = self.match_node(body, pos, depth);
                if !*positive {
                    self.suppress_failures -= 1;
                }
                self.rewind(m);
                let sig = res?;
                let matched = matches!(sig, MatchSignal::Matched(_));
                if matched == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::Seq(items) => {
                self.match_seq_with_k(items, 0, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
            }
            RxNode::AltOrdered(_) | RxNode::AltLongest(_) => {
                self.match_with_k(node, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                pos,
                depth,
                &mut |_, end| Ok(MatchSignal::Matched(end)),
            ),
            RxNode::PosCapture(inner) => {
                let m = self.mark();
                match self.match_node(inner, pos, depth)? {
                    MatchSignal::Matched(end) => {
                        self.pos_trail.push((pos, end));
                        Ok(MatchSignal::Matched(end))
                    }
                    other => {
                        self.rewind(m);
                        Ok(other)
                    }
                }
            }
            RxNode::NamedCapture(name, inner) => {
                let m = self.mark();
                match self.match_node(inner, pos, depth)? {
                    MatchSignal::Matched(end) => {
                        self.cap_trail.push((name.clone(), pos, end));
                        Ok(MatchSignal::Matched(end))
                    }
                    other => {
                        self.rewind(m);
                        Ok(other)
                    }
                }
            }
            RxNode::Subrule {
                name,
                silent,
                zero_width,
                negated,
                args,
            } => self.match_subrule(name, *silent, *zero_width, *negated, args, pos, depth),
        }
    }

    fn match_ws(&mut self, pos: usize, depth: usize) -> Result<MatchSignal, RegexRuntimeError> {
        if self.grammar.contains_key("ws") {
            self.suppress_failures += 1;
            let res = self.match_subrule("ws", true, false, false, &[], pos, depth);
            self.suppress_failures -= 1;
            let sig = res?;
            if !matches!(sig, MatchSignal::Matched(_)) {
                self.note_failure_desc(pos, "<ws>".to_string());
            }
            return Ok(sig);
        }
        match self.match_default_ws(pos)? {
            Some(end) => Ok(MatchSignal::Matched(end)),
            None => {
                self.note_failure_desc(pos, "<ws>".to_string());
                Ok(MatchSignal::Fail)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_subrule(
        &mut self,
        rule_name: &str,
        silent: bool,
        zero_width: bool,
        negated: bool,
        args: &[RuleArg],
        pos: usize,
        depth: usize,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if depth >= self.max_depth {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        let Some(prog) = self.grammar.get(rule_name).cloned() else {
            // Allow `<.ident>` / `<.digit>` silent calls to fall back to builtins when not overridden.
            if args.is_empty() {
                if let Some(cls) = BuiltinClass::from_name(rule_name) {
                    let matched = self.match_builtin(cls, pos)?;
                    return Ok(if zero_width {
                        if matched.is_some() != negated {
                            MatchSignal::Matched(pos)
                        } else {
                            MatchSignal::Fail
                        }
                    } else if let Some(end) = matched {
                        MatchSignal::Matched(end)
                    } else {
                        self.note_failure_desc(pos, format!("<{}>", rule_name));
                        MatchSignal::Fail
                    });
                }
            }
            return Err(RegexRuntimeError::MissingRule(rule_name.to_string()));
        };

        let mut eval_args = Vec::with_capacity(args.len());
        for a in args {
            match a {
                RuleArg::Lit(s) => eval_args.push(s.clone()),
                RuleArg::Param(i) => {
                    eval_args.push(self.current_param(*i).unwrap_or("").to_string());
                }
            }
        }

        if self.record_trace && !silent {
            self.trace.push(TraceEvent {
                kind: "enter",
                rule: rule_name.to_string(),
                depth: depth + 1,
                offset: pos,
                end: pos,
                detail: prog.source.clone(),
                captures: BTreeMap::new(),
            });
        }

        let sub_mark = self.mark();
        let prev_flags = self.flags;
        let prev_rule = core::mem::replace(&mut self.current_rule, rule_name.to_string());
        let outer_furthest_pos = self.furthest_pos;
        let outer_furthest_rule = core::mem::take(&mut self.furthest_rule);
        let outer_furthest_expected = core::mem::take(&mut self.furthest_expected);
        self.furthest_pos = pos;
        self.furthest_rule = rule_name.to_string();
        self.flags = prog.flags;
        if !eval_args.is_empty() {
            self.param_stack.push(eval_args);
        }
        if negated {
            self.suppress_failures += 1;
        }

        let sub_res = self.match_node(&prog.root, pos, depth + 1);

        if negated {
            self.suppress_failures -= 1;
        }
        if !args.is_empty() {
            self.param_stack.pop();
        }
        self.flags = prev_flags;
        self.current_rule = prev_rule;

        let sub_furthest_pos = self.furthest_pos;
        let sub_furthest_rule = core::mem::replace(&mut self.furthest_rule, outer_furthest_rule);
        let sub_furthest_expected =
            core::mem::replace(&mut self.furthest_expected, outer_furthest_expected);
        self.furthest_pos = outer_furthest_pos;

        let sig = sub_res?;

        if zero_width {
            self.rewind(sub_mark);
            let matched = matches!(sig, MatchSignal::Matched(_));
            return if matched != negated {
                Ok(MatchSignal::Matched(pos))
            } else {
                if !negated && self.suppress_failures == 0 {
                    self.note_failure_desc(pos, format!("<{}>", rule_name));
                }
                Ok(MatchSignal::Fail)
            };
        }

        // Merge subrule high-water mark into the enclosing matcher:
        // - On failure: always merge non-empty expectations (or fall back to `<rule>`).
        // - On success: only merge if an inner branch reached strictly past `end`
        //   (never pollute `end` with `*`/`+` termination probes from `<ident>`).
        if self.suppress_failures == 0 {
            let should_merge = match sig {
                MatchSignal::Matched(end) => {
                    sub_furthest_pos > end && !sub_furthest_expected.is_empty()
                }
                MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::CutRule => {
                    !sub_furthest_expected.is_empty()
                }
            };
            if should_merge {
                if sub_furthest_pos > self.furthest_pos {
                    self.furthest_pos = sub_furthest_pos;
                    self.furthest_rule = sub_furthest_rule.clone();
                    self.furthest_expected = sub_furthest_expected.clone();
                } else if sub_furthest_pos == self.furthest_pos {
                    for item in &sub_furthest_expected {
                        if self.furthest_expected.len() < 12
                            && !self.furthest_expected.contains(item)
                        {
                            self.furthest_expected.push(item.clone());
                        }
                    }
                }
            } else if !matches!(sig, MatchSignal::Matched(_)) {
                self.note_failure_desc(pos, format!("<{}>", rule_name));
            }
        }

        match sig {
            MatchSignal::Matched(end) => {
                if silent {
                    self.rewind(sub_mark);
                    return Ok(MatchSignal::Matched(end));
                }
                let mut sub_caps = BTreeMap::new();
                for (k, s, e) in self.cap_trail.drain(sub_mark.cap_len..) {
                    sub_caps.insert(k, (s, e));
                }
                self.pos_trail.truncate(sub_mark.pos_len);
                let sub_children: Vec<SpanNode> =
                    self.child_trail.drain(sub_mark.child_len..).collect();

                if self.record_trace {
                    let mat_caps: BTreeMap<String, String> = sub_caps
                        .iter()
                        .map(|(k, &(s, e))| (k.clone(), self.input[s..e].to_string()))
                        .collect();
                    self.trace.push(TraceEvent {
                        kind: "match",
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end,
                        detail: self.input[pos..end].to_string(),
                        captures: mat_caps,
                    });
                }
                self.cap_trail.push((rule_name.to_string(), pos, end));
                self.child_trail.push(SpanNode {
                    rule: rule_name.to_string(),
                    start: pos,
                    end,
                    captures: sub_caps,
                    children: sub_children,
                });
                Ok(MatchSignal::Matched(end))
            }
            MatchSignal::Fail | MatchSignal::CutAlt | MatchSignal::CutRule => {
                self.rewind(sub_mark);
                if self.record_trace && !silent {
                    let detail = if sub_furthest_expected.is_empty() {
                        String::new()
                    } else {
                        format!("expected {}", sub_furthest_expected.join(" or "))
                    };
                    self.trace.push(TraceEvent {
                        kind: "fail",
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end: sub_furthest_pos.max(pos),
                        detail,
                        captures: BTreeMap::new(),
                    });
                }
                // `:::` cuts the enclosing rule and converts to soft `Fail` for the caller;
                // `::` inside a subrule also stops at the subrule boundary.
                Ok(MatchSignal::Fail)
            }
        }
    }

    /// Continuation-passing matcher that threads `k` through sequences,
    /// positional/named captures, alternations, cuts, and quantified groups.
    fn match_with_k(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Seq(items) => self.match_seq_with_k(items, 0, pos, depth, k),
            RxNode::PosCapture(inner) => {
                let start = pos;
                let m = self.mark();
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    eng.pos_trail.push((start, mid));
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                    }
                    Ok(r)
                })?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::NamedCapture(name, inner) => {
                let start = pos;
                let name = name.clone();
                let m = self.mark();
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    eng.cap_trail.push((name.clone(), start, mid));
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                    }
                    Ok(r)
                })?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::AltOrdered(branches) => {
                let m = self.mark();
                for b in branches {
                    match self.match_with_k(b, pos, depth, k)? {
                        MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                        MatchSignal::Fail => self.rewind(m),
                        MatchSignal::CutAlt => {
                            self.rewind(m);
                            return Ok(MatchSignal::Fail);
                        }
                        MatchSignal::CutRule => {
                            self.rewind(m);
                            return Ok(MatchSignal::CutRule);
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::AltLongest(branches) => {
                // True Raku S05 Longest-Token Matching (`|`):
                // 1. Probe each branch's declarative prefix without emitting
                //    speculative trace events, computing `(decl_len, lit_prefix)`.
                // 2. Rank surviving branches by:
                //      (decl_len DESC, lit_prefix DESC, declaration_order ASC).
                // 3. If ALL branches fail probing, preserve probe failures for
                //    exact farthest-failure diagnostics.
                // 4. Execute ranked branches via CPS `k` (honoring `::`, `:::`,
                //    and `:r` ratchet cuts).
                let prev_trace = self.record_trace;
                let saved_furthest_pos = self.furthest_pos;
                let saved_furthest_rule = self.furthest_rule.clone();
                let saved_furthest_expected = self.furthest_expected.clone();
                let saved_committed = self.committed_fail.clone();
                self.record_trace = false;

                let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(branches.len());
                let probe_res: Result<(), RegexRuntimeError> = (|| {
                    for (bi, b) in branches.iter().enumerate() {
                        let pm = self.mark();
                        let probed =
                            self.probe_declarative_prefix(b, pos, depth, LtmScore::zero())?;
                        self.rewind(pm);
                        if let Some((_, score)) = probed {
                            ranked.push((score.decl_len, score.lit_prefix, bi));
                        }
                    }
                    Ok(())
                })();

                self.record_trace = prev_trace;
                probe_res?;

                if ranked.is_empty() {
                    // Keep the probe failure expectations so the error reports
                    // every branch token that could have started at `pos`.
                    self.committed_fail = saved_committed;
                    return Ok(MatchSignal::Fail);
                }

                // At least one branch matched its declarative prefix; restore
                // pre-probe failure state so real execution records clean errors.
                self.furthest_pos = saved_furthest_pos;
                self.furthest_rule = saved_furthest_rule;
                self.furthest_expected = saved_furthest_expected;
                self.committed_fail = saved_committed;

                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                if self.record_trace && ranked.len() > 1 {
                    let (w_decl, w_lit, w_idx) = ranked[0];
                    let caps = self.current_trace_captures();
                    self.trace.push(TraceEvent {
                        kind: "ltm",
                        rule: "<ltm>".to_string(),
                        depth,
                        offset: pos,
                        end: pos + w_decl,
                        detail: format!(
                            "branch #{} won (decl={}, lit={}) over {} alt(s)",
                            w_idx,
                            w_decl,
                            w_lit,
                            ranked.len() - 1
                        ),
                        captures: caps,
                    });
                }

                let m = self.mark();
                for (rank_pos, &(_, _, bi)) in ranked.iter().enumerate() {
                    if rank_pos > 0 && self.record_trace {
                        let caps = self.current_trace_captures();
                        self.trace.push(TraceEvent {
                            kind: "backtrack",
                            rule: "<ltm>".to_string(),
                            depth,
                            offset: pos,
                            end: pos,
                            detail: format!("try branch #{}", bi),
                            captures: caps,
                        });
                    }
                    let mut body_matched = false;
                    let sig = self.match_with_k(&branches[bi], pos, depth, &mut |eng, mid| {
                        body_matched = true;
                        k(eng, mid)
                    })?;
                    match sig {
                        MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                        MatchSignal::CutAlt => {
                            self.rewind(m);
                            return Ok(MatchSignal::Fail);
                        }
                        MatchSignal::CutRule => {
                            self.rewind(m);
                            return Ok(MatchSignal::CutRule);
                        }
                        MatchSignal::Fail => {
                            self.rewind(m);
                            if self.flags.ratchet && body_matched {
                                return Ok(MatchSignal::Fail);
                            }
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                pos,
                depth,
                k,
            ),
            other => {
                let m = self.mark();
                match self.match_node(other, pos, depth)? {
                    MatchSignal::Matched(mid) => {
                        let r = k(self, mid)?;
                        if !matches!(r, MatchSignal::Matched(_)) {
                            self.rewind(m);
                        }
                        Ok(r)
                    }
                    fail => {
                        self.rewind(m);
                        Ok(fail)
                    }
                }
            }
        }
    }

    /// Probes the Raku S05 declarative prefix of `node` starting at `pos`
    /// without emitting trace events, returning the best reachable
    /// `(end_pos, LtmScore)` before any frugal/lazy quantifier or cut barrier.
    fn probe_declarative_prefix(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        self.tick()?;
        match node {
            RxNode::Empty | RxNode::Commit | RxNode::CommitRule => Ok(Some((pos, score))),
            RxNode::Anchor(anchor) => {
                if self.check_anchor(*anchor, pos) {
                    Ok(Some((pos, score)))
                } else {
                    self.note_failure(pos, node);
                    Ok(None)
                }
            }
            RxNode::ParamEq {
                index,
                value,
                positive,
            } => {
                let eq = self.current_param(*index) == Some(value.as_str());
                if eq == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Lookahead { positive, body } => {
                let m = self.mark();
                self.suppress_failures += 1;
                let res = self.match_node(body, pos, depth);
                self.suppress_failures -= 1;
                self.rewind(m);
                let matched = matches!(res?, MatchSignal::Matched(_));
                if matched == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Literal(lit) => match self.match_literal(lit, pos) {
                Some(end) => {
                    let consumed = end - pos;
                    let mut next_score = score;
                    next_score.decl_len += consumed;
                    if next_score.still_lit {
                        next_score.lit_prefix += consumed;
                    }
                    Ok(Some((end, next_score)))
                }
                None => {
                    self.note_failure(pos, node);
                    Ok(None)
                }
            },
            RxNode::ParamRef(idx) => {
                let Some(lit) = self.current_param(*idx).map(str::to_string) else {
                    return Ok(None);
                };
                match self.match_literal(&lit, pos) {
                    Some(end) => {
                        let consumed = end - pos;
                        let mut next_score = score;
                        next_score.decl_len += consumed;
                        if next_score.still_lit {
                            next_score.lit_prefix += consumed;
                        }
                        Ok(Some((end, next_score)))
                    }
                    None => {
                        self.note_failure_desc(pos, format!("'{}'", lit));
                        Ok(None)
                    }
                }
            }
            RxNode::Builtin(cls)
                if *cls != BuiltinClass::Ws && self.grammar.contains_key(builtin_class_name(*cls)) =>
            {
                let name = builtin_class_name(*cls);
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                let prog = self.grammar.get(name).unwrap().clone();
                let prev_flags = self.flags;
                self.flags = prog.flags;
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                self.flags = prev_flags;
                res
            }
            RxNode::AnyChar
            | RxNode::Builtin(_)
            | RxNode::NegBuiltin(_)
            | RxNode::Class(_)
            | RxNode::CompositeClass(_)
            | RxNode::SigSpace => {
                let m = self.mark();
                let sig = self.match_node(node, pos, depth)?;
                self.rewind(m);
                match sig {
                    MatchSignal::Matched(end) => {
                        let consumed = end - pos;
                        Ok(Some((
                            end,
                            LtmScore {
                                decl_len: score.decl_len + consumed,
                                lit_prefix: score.lit_prefix,
                                still_lit: false,
                            },
                        )))
                    }
                    _ => Ok(None),
                }
            }
            RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
                self.probe_declarative_prefix(inner, pos, depth, score)
            }
            RxNode::Seq(items) => self.probe_seq_declarative(items, 0, pos, depth, score),
            RxNode::AltLongest(branches) | RxNode::AltOrdered(branches) => {
                let mut best: Option<(usize, LtmScore)> = None;
                for b in branches {
                    if let Some(cand) = self.probe_declarative_prefix(b, pos, depth, score)? {
                        let better = match best {
                            None => true,
                            Some((_, cur)) => cand.1.key() > cur.key(),
                        };
                        if better {
                            best = Some(cand);
                        }
                    }
                }
                Ok(best)
            }
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => Ok(Some((pos, score))),
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut best: Option<(usize, LtmScore)> = None;
                let m = self.mark();
                let _ = self.match_quant_with_k(
                    body,
                    *min,
                    *max,
                    *mode,
                    sep.as_deref(),
                    *trailing_sep,
                    pos,
                    depth,
                    &mut |_, mid| {
                        let consumed = mid - pos;
                        let cand_score = LtmScore {
                            decl_len: score.decl_len + consumed,
                            lit_prefix: if score.still_lit && is_fixed_lit {
                                score.lit_prefix + consumed
                            } else {
                                score.lit_prefix
                            },
                            still_lit: score.still_lit && is_fixed_lit,
                        };
                        if best.is_none_or(|(_, cur)| cand_score.key() > cur.key()) {
                            best = Some((mid, cand_score));
                        }
                        Ok(MatchSignal::Fail)
                    },
                )?;
                self.rewind(m);
                Ok(best)
            }
            RxNode::Subrule {
                name,
                zero_width,
                negated,
                args,
                ..
            } => {
                if *zero_width {
                    let m = self.mark();
                    let sig = self.match_subrule(name, true, true, *negated, args, pos, depth)?;
                    self.rewind(m);
                    return if matches!(sig, MatchSignal::Matched(_)) {
                        Ok(Some((pos, score)))
                    } else {
                        Ok(None)
                    };
                }
                if depth >= self.max_depth {
                    return Err(RegexRuntimeError::MaxDepthExceeded);
                }
                let Some(prog) = self.grammar.get(name).cloned() else {
                    if args.is_empty() {
                        if let Some(cls) = BuiltinClass::from_name(name) {
                            let m = self.mark();
                            let matched = self.match_builtin(cls, pos)?;
                            self.rewind(m);
                            return Ok(matched.map(|end| {
                                let consumed = end - pos;
                                (
                                    end,
                                    LtmScore {
                                        decl_len: score.decl_len + consumed,
                                        lit_prefix: score.lit_prefix,
                                        still_lit: false,
                                    },
                                )
                            }));
                        }
                    }
                    return Err(RegexRuntimeError::MissingRule(name.clone()));
                };
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    match a {
                        RuleArg::Lit(s) => eval_args.push(s.clone()),
                        RuleArg::Param(i) => {
                            eval_args.push(self.current_param(*i).unwrap_or("").to_string());
                        }
                    }
                }
                let prev_flags = self.flags;
                self.flags = prog.flags;
                if !eval_args.is_empty() {
                    self.param_stack.push(eval_args);
                }
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                if !args.is_empty() {
                    self.param_stack.pop();
                }
                self.flags = prev_flags;
                res
            }
        }
    }

    fn probe_seq_declarative(
        &mut self,
        items: &[RxNode],
        idx: usize,
        pos: usize,
        depth: usize,
        score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        if idx >= items.len() {
            return Ok(Some((pos, score)));
        }
        match &items[idx] {
            // Raku S05: cut/commit (`::` / `:::`) and frugal/lazy quantifiers end the declarative prefix.
            RxNode::Commit | RxNode::CommitRule => Ok(Some((pos, score))),
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => Ok(Some((pos, score))),
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut best: Option<(usize, LtmScore)> = None;
                let m = self.mark();
                let _ = self.match_quant_with_k(
                    body,
                    *min,
                    *max,
                    *mode,
                    sep.as_deref(),
                    *trailing_sep,
                    pos,
                    depth,
                    &mut |eng, mid| {
                        let consumed = mid - pos;
                        let mid_score = LtmScore {
                            decl_len: score.decl_len + consumed,
                            lit_prefix: if score.still_lit && is_fixed_lit {
                                score.lit_prefix + consumed
                            } else {
                                score.lit_prefix
                            },
                            still_lit: score.still_lit && is_fixed_lit,
                        };
                        if let Some(done) =
                            eng.probe_seq_declarative(items, idx + 1, mid, depth, mid_score)?
                        {
                            if best.is_none_or(|(_, cur)| done.1.key() > cur.key()) {
                                best = Some(done);
                            }
                        }
                        Ok(MatchSignal::Fail)
                    },
                )?;
                self.rewind(m);
                Ok(best)
            }
            other => {
                let Some((mid_pos, mid_score)) =
                    self.probe_declarative_prefix(other, pos, depth, score)?
                else {
                    return Ok(None);
                };
                self.probe_seq_declarative(items, idx + 1, mid_pos, depth, mid_score)
            }
        }
    }

    fn match_seq_with_k(
        &mut self,
        items: &[RxNode],
        idx: usize,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if idx >= items.len() {
            return k(self, pos);
        }
        match &items[idx] {
            RxNode::Commit => {
                let sig = self.match_seq_with_k(items, idx + 1, pos, depth, k)?;
                match sig {
                    MatchSignal::Fail => {
                        self.record_committed_failure();
                        Ok(MatchSignal::CutAlt)
                    }
                    other => Ok(other),
                }
            }
            RxNode::CommitRule => {
                let sig = self.match_seq_with_k(items, idx + 1, pos, depth, k)?;
                match sig {
                    MatchSignal::Fail | MatchSignal::CutAlt => {
                        self.record_committed_failure();
                        Ok(MatchSignal::CutRule)
                    }
                    other => Ok(other),
                }
            }
            _ => self.match_with_k(&items[idx], pos, depth, &mut |eng, mid| {
                eng.match_seq_with_k(items, idx + 1, mid, depth, k)
            }),
        }
    }

    fn is_simple_atomic(node: &RxNode) -> bool {
        matches!(
            node,
            RxNode::Empty
                | RxNode::Literal(_)
                | RxNode::AnyChar
                | RxNode::Anchor(_)
                | RxNode::Builtin(_)
                | RxNode::NegBuiltin(_)
                | RxNode::Class(_)
                | RxNode::CompositeClass(_)
                | RxNode::ParamRef(_)
                | RxNode::ParamEq { .. }
        )
    }

    /// Returns `true` if `node` can yield multiple CPS backtrack positions across
    /// a single match attempt (inline un-ratcheted alternations or quantifiers).
    /// Subrule calls always commit a single result across the subrule boundary,
    /// so `<attr>+`, `<entry>*`, `<pair>* %% ','` return `false` and run in a
    /// 100% iterative O(N) loop with zero stack growth and no 384-item cap.
    fn has_internal_backtracking(node: &RxNode) -> bool {
        match node {
            RxNode::AltOrdered(_) | RxNode::AltLongest(_) => true,
            RxNode::Quant { mode, body, sep, .. } => {
                *mode != QuantMode::Ratchet
                    || Self::has_internal_backtracking(body)
                    || sep.as_deref().is_some_and(Self::has_internal_backtracking)
            }
            RxNode::Seq(xs) => xs.iter().any(Self::has_internal_backtracking),
            RxNode::PosCapture(inner) | RxNode::NamedCapture(_, inner) => {
                Self::has_internal_backtracking(inner)
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_with_k(
        &mut self,
        body: &RxNode,
        min: usize,
        max: Option<usize>,
        mode: QuantMode,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Ultra-fast iterative Ratchet path: zero `Vec`, zero cloning, O(N) time, O(1) stack.
        if mode == QuantMode::Ratchet {
            let mut cur_pos = pos;
            let mut count = 0usize;
            let simple_no_trail =
                Self::is_simple_atomic(body) && sep.is_none_or(Self::is_simple_atomic);
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let iter_mark = if simple_no_trail {
                    Mark {
                        cap_len: 0,
                        pos_len: 0,
                        child_len: 0,
                    }
                } else {
                    self.mark()
                };
                let step_pos = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur_pos, depth)? {
                            MatchSignal::Matched(after_sep) => after_sep,
                            MatchSignal::Fail => {
                                if !simple_no_trail {
                                    self.rewind(iter_mark);
                                }
                                break;
                            }
                            cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                                if !simple_no_trail {
                                    self.rewind(iter_mark);
                                }
                                return Ok(cut);
                            }
                        }
                    } else {
                        cur_pos
                    }
                } else {
                    cur_pos
                };
                match self.match_node(body, step_pos, depth)? {
                    MatchSignal::Matched(next_pos) => {
                        count += 1;
                        let progressed = next_pos > cur_pos;
                        cur_pos = next_pos;
                        if !progressed && count >= min {
                            break;
                        }
                    }
                    MatchSignal::Fail => {
                        if !simple_no_trail {
                            self.rewind(iter_mark);
                        }
                        break;
                    }
                    cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                        if !simple_no_trail {
                            self.rewind(iter_mark);
                        }
                        return Ok(cut);
                    }
                }
            }
            if count < min {
                return Ok(MatchSignal::Fail);
            }
            return self.match_quant_finish_k(cur_pos, count, sep, trailing_sep, depth, k);
        }

        // Fast iterative path for Greedy & Lazy whenever `body` and `sep` do not
        // backtrack internally (covers ALL simple atoms AND ALL `<subrule>+` /
        // `<attr>*` / `<pair>+ %% ','` loops with ZERO Rust stack growth and NO
        // 384-item cap).
        if !Self::has_internal_backtracking(body)
            && sep.is_none_or(|s| !Self::has_internal_backtracking(s))
        {
            if mode == QuantMode::Lazy {
                let mut cur_pos = pos;
                let mut count = 0usize;
                loop {
                    if count >= min {
                        let m = self.mark();
                        match self.match_quant_finish_k(
                            cur_pos,
                            count,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        )? {
                            MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                            MatchSignal::Fail => self.rewind(m),
                            cut => {
                                self.rewind(m);
                                return Ok(cut);
                            }
                        }
                    }
                    if max.is_some_and(|m| count >= m) {
                        return Ok(MatchSignal::Fail);
                    }
                    let iter_mark = self.mark();
                    let step_pos = if count > 0 {
                        if let Some(sep_node) = sep {
                            match self.match_node(sep_node, cur_pos, depth)? {
                                MatchSignal::Matched(after_sep) => after_sep,
                                other => {
                                    self.rewind(iter_mark);
                                    return Ok(other);
                                }
                            }
                        } else {
                            cur_pos
                        }
                    } else {
                        cur_pos
                    };
                    match self.match_node(body, step_pos, depth)? {
                        MatchSignal::Matched(next_pos) => {
                            count += 1;
                            let progressed = next_pos > cur_pos;
                            cur_pos = next_pos;
                            if !progressed && count >= min {
                                return self.match_quant_finish_k(
                                    cur_pos,
                                    count,
                                    sep,
                                    trailing_sep,
                                    depth,
                                    k,
                                );
                            }
                        }
                        other => {
                            self.rewind(iter_mark);
                            return Ok(other);
                        }
                    }
                }
            }

            // Greedy iterative loop recording O(1) 24-byte `Mark` checkpoints (zero cloning).
            let mut checkpoints: Vec<(usize, Mark)> = vec![(pos, self.mark())];
            let mut count = 0usize;
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let (cur_pos, _) = *checkpoints.last().unwrap();
                let iter_mark = self.mark();
                let step_pos = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur_pos, depth)? {
                            MatchSignal::Matched(after_sep) => after_sep,
                            MatchSignal::Fail => {
                                self.rewind(iter_mark);
                                break;
                            }
                            cut => {
                                self.rewind(iter_mark);
                                return Ok(cut);
                            }
                        }
                    } else {
                        cur_pos
                    }
                } else {
                    cur_pos
                };
                match self.match_node(body, step_pos, depth)? {
                    MatchSignal::Matched(next_pos) => {
                        count += 1;
                        let progressed = next_pos > cur_pos;
                        checkpoints.push((next_pos, self.mark()));
                        if !progressed && count >= min {
                            break;
                        }
                    }
                    MatchSignal::Fail => {
                        self.rewind(iter_mark);
                        break;
                    }
                    cut => {
                        self.rewind(iter_mark);
                        return Ok(cut);
                    }
                }
            }
            if count < min {
                return Ok(MatchSignal::Fail);
            }
            for idx in (min..checkpoints.len()).rev() {
                let (cp_pos, cp_mark) = checkpoints[idx];
                self.rewind(cp_mark);
                if idx < checkpoints.len() - 1 && self.record_trace {
                    let caps = self.current_trace_captures();
                    self.trace.push(TraceEvent {
                        kind: "backtrack",
                        rule: "<quant>".to_string(),
                        depth,
                        offset: cp_pos,
                        end: cp_pos,
                        detail: format!("count={}", idx),
                        captures: caps,
                    });
                }
                match self.match_quant_finish_k(cp_pos, idx, sep, trailing_sep, depth, k)? {
                    MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                    MatchSignal::Fail => {}
                    cut => return Ok(cut),
                }
            }
            return Ok(MatchSignal::Fail);
        }

        // General CPS quantifier for inline backtracking compound bodies
        // (e.g. `['ab' | 'a']+ 'b'`), rewinding via O(1) `Mark`.
        match mode {
            QuantMode::Lazy => self.match_quant_compound_lazy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                pos,
                depth,
                k,
            ),
            QuantMode::Greedy => self.match_quant_compound_greedy(
                body,
                0,
                min,
                max,
                sep,
                trailing_sep,
                pos,
                depth,
                k,
            ),
            QuantMode::Ratchet => unreachable!(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_compound_lazy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        if count >= min {
            let m = self.mark();
            match self.match_quant_finish_k(pos, count, sep, trailing_sep, depth, k)? {
                MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                MatchSignal::Fail => self.rewind(m),
                cut => {
                    self.rewind(m);
                    return Ok(cut);
                }
            }
        }
        if max.is_some_and(|m| count >= m) || count >= self.max_depth.saturating_mul(8) {
            return Ok(MatchSignal::Fail);
        }
        let prev_pos = pos;
        if count > 0 {
            if let Some(sep_node) = sep {
                return self.match_with_k(sep_node, pos, depth, &mut |eng, after_sep| {
                    eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                        if next == prev_pos && count + 1 >= min {
                            return eng2.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            );
                        }
                        eng2.match_quant_compound_lazy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )
                    })
                });
            }
        }
        self.match_with_k(body, pos, depth, &mut |eng, next| {
            if next == prev_pos && count + 1 >= min {
                return eng.match_quant_finish_k(next, count + 1, sep, trailing_sep, depth, k);
            }
            eng.match_quant_compound_lazy(
                body,
                count + 1,
                min,
                max,
                sep,
                trailing_sep,
                next,
                depth,
                k,
            )
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn match_quant_compound_greedy(
        &mut self,
        body: &RxNode,
        count: usize,
        min: usize,
        max: Option<usize>,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        self.tick()?;
        if max.is_none_or(|m| count < m) && count < self.max_depth.saturating_mul(8) {
            let prev_pos = pos;
            let m = self.mark();
            let extended = if count > 0 {
                if let Some(sep_node) = sep {
                    self.match_with_k(sep_node, pos, depth, &mut |eng, after_sep| {
                        eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                            if next == prev_pos && count + 1 >= min {
                                return eng2.match_quant_finish_k(
                                    next,
                                    count + 1,
                                    sep,
                                    trailing_sep,
                                    depth,
                                    k,
                                );
                            }
                            eng2.match_quant_compound_greedy(
                                body,
                                count + 1,
                                min,
                                max,
                                sep,
                                trailing_sep,
                                next,
                                depth,
                                k,
                            )
                        })
                    })?
                } else {
                    self.match_with_k(body, pos, depth, &mut |eng, next| {
                        if next == prev_pos && count + 1 >= min {
                            return eng.match_quant_finish_k(
                                next,
                                count + 1,
                                sep,
                                trailing_sep,
                                depth,
                                k,
                            );
                        }
                        eng.match_quant_compound_greedy(
                            body,
                            count + 1,
                            min,
                            max,
                            sep,
                            trailing_sep,
                            next,
                            depth,
                            k,
                        )
                    })?
                }
            } else {
                self.match_with_k(body, pos, depth, &mut |eng, next| {
                    if next == prev_pos && count + 1 >= min {
                        return eng.match_quant_finish_k(
                            next,
                            count + 1,
                            sep,
                            trailing_sep,
                            depth,
                            k,
                        );
                    }
                    eng.match_quant_compound_greedy(
                        body,
                        count + 1,
                        min,
                        max,
                        sep,
                        trailing_sep,
                        next,
                        depth,
                        k,
                    )
                })?
            };
            match extended {
                MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                    self.rewind(m);
                    return Ok(cut);
                }
                MatchSignal::Fail => self.rewind(m),
            }
        }
        if count >= min {
            return self.match_quant_finish_k(pos, count, sep, trailing_sep, depth, k);
        }
        Ok(MatchSignal::Fail)
    }

    fn match_quant_finish_k(
        &mut self,
        pos: usize,
        matched_count: usize,
        sep: Option<&RxNode>,
        trailing_sep: bool,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        if trailing_sep && matched_count > 0 {
            if let Some(sep_node) = sep {
                let m = self.mark();
                match self.match_with_k(sep_node, pos, depth, k)? {
                    MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                    MatchSignal::Fail => self.rewind(m),
                    cut => {
                        self.rewind(m);
                        return Ok(cut);
                    }
                }
            }
        }
        k(self, pos)
    }

    #[inline]
    fn match_literal(&self, lit: &str, pos: usize) -> Option<usize> {
        let rest = &self.input[pos..];
        if !self.flags.ignore_case {
            if rest.starts_with(lit) {
                Some(pos + lit.len())
            } else {
                None
            }
        } else {
            let mut r_chars = rest.chars();
            let mut consumed = 0usize;
            for lc in lit.chars() {
                let rc = r_chars.next()?;
                if !eq_char(rc, lc, true, self.flags.ascii) {
                    return None;
                }
                consumed += rc.len_utf8();
            }
            Some(pos + consumed)
        }
    }

    fn check_anchor(&self, anchor: Anchor, pos: usize) -> bool {
        match anchor {
            Anchor::StartOfString => pos == 0,
            Anchor::EndOfString => pos == self.input.len(),
            Anchor::StartOfLine => pos == 0 || self.input.as_bytes()[pos - 1] == b'\n',
            Anchor::EndOfLine => pos == self.input.len() || self.input.as_bytes()[pos] == b'\n',
            Anchor::WordBoundary => {
                let before = self.input[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self.input[pos..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before != after
            }
        }
    }

    fn match_default_ws(&mut self, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        let input = self.input;
        let ascii = self.flags.ascii;
        let before_word = input[..pos]
            .chars()
            .next_back()
            .is_some_and(|c| is_word_char(c, ascii));
        let after_word = input[pos..]
            .chars()
            .next()
            .is_some_and(|c| is_word_char(c, ascii));
        // Raku `<ws>`: fails between two adjacent word characters without whitespace;
        // otherwise consumes `\s*`.
        if before_word && after_word {
            return Ok(None);
        }
        let mut cur = pos;
        let mut scanned = 0usize;
        for ch in input[cur..].chars() {
            if is_ws_char(ch, ascii) {
                cur += ch.len_utf8();
                scanned += 1;
                if scanned & 63 == 0 {
                    self.tick()?;
                }
            } else {
                break;
            }
        }
        Ok(Some(cur))
    }

    fn match_builtin(
        &mut self,
        cls: BuiltinClass,
        pos: usize,
    ) -> Result<Option<usize>, RegexRuntimeError> {
        let input = self.input;
        let ascii = self.flags.ascii;
        match cls {
            BuiltinClass::Ws => self.match_default_ws(pos),
            BuiltinClass::Ident => {
                let mut chars = input[pos..].chars();
                let Some(first) = chars.next() else {
                    return Ok(None);
                };
                let valid_first = if ascii {
                    first.is_ascii_alphabetic() || first == '_'
                } else {
                    first.is_alphabetic() || first == '_'
                };
                if !valid_first {
                    return Ok(None);
                }
                let mut cur = pos + first.len_utf8();
                let mut scanned = 1usize;
                for ch in chars {
                    if is_word_char(ch, ascii) {
                        cur += ch.len_utf8();
                        scanned += 1;
                        if scanned & 63 == 0 {
                            self.tick()?;
                        }
                    } else {
                        break;
                    }
                }
                Ok(Some(cur))
            }
            other => {
                let Some(ch) = input[pos..].chars().next() else {
                    return Ok(None);
                };
                if other.matches_char(ch, ascii) {
                    Ok(Some(pos + ch.len_utf8()))
                } else {
                    Ok(None)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn raku_regex_features_separators_classes_and_captures() {
        let rx = RegexProgram::compile(
            "$<key>=<ident> '=' $<nums>=[ [ <digit>+ ]+ %% ',' ]",
            RegexFlags {
                sigspace: true,
                ..Default::default()
            },
        )
        .expect("compile raku regex");
        let mut budget = 100_000;
        let m = rx
            .find_first("  ports = 80, 443, 8080,  ", &mut budget)
            .unwrap()
            .expect("should match");
        assert_eq!(m.captures.get("key").map(String::as_str), Some("ports"));
        assert_eq!(
            m.captures.get("nums").map(String::as_str),
            Some("80, 443, 8080,  ")
        );
    }

    #[test]
    fn redos_pattern_halts_cleanly_at_step_budget() {
        let evil = RegexProgram::compile(
            "'a'* 'a'* 'a'* 'a'* 'a'* 'b'",
            RegexFlags::default(),
        )
        .unwrap();
        let mut budget = 5_000;
        let err = evil
            .find_first("aaaaaaaaaaaaaaaaaaaaaaaaaaac", &mut budget)
            .expect_err("pathological backtracking must hit step budget");
        assert_eq!(err, RegexRuntimeError::StepBudgetExceeded);
    }

    #[test]
    fn static_left_recursion_check_catches_cycle() {
        let mut g = BTreeMap::new();
        g.insert(
            "expr".to_string(),
            Arc::new(RegexProgram::compile("<expr> '+' <digit>", RegexFlags::default()).unwrap()),
        );
        let err = check_grammar_left_recursion(&g).expect_err("must reject left recursion");
        assert!(matches!(err, RegexRuntimeError::LeftRecursion(_)));
    }

    #[test]
    fn round_5_regex_capture_backtracking_lazy_perf_case_range_and_depth_cap() {
        // 1. Named & positional captures backtrack across suffix `'s'` / `'0'`.
        let rx_named =
            RegexProgram::compile("$<stem>=<alpha>+ 's'", RegexFlags::default()).unwrap();
        let mut budget = 10_000;
        let m = rx_named
            .find_first("cats", &mut budget)
            .unwrap()
            .expect("must backtrack inside named capture");
        assert_eq!(m.captures.get("stem").map(String::as_str), Some("cat"));

        let rx_pos = RegexProgram::compile("(<digit>+) '0'", RegexFlags::default()).unwrap();
        let m2 = rx_pos
            .find_first("100", &mut budget)
            .unwrap()
            .expect("must backtrack inside pos capture");
        assert_eq!(m2.pos, vec!["10".to_string()]);

        // 2. Quantified group backtracks inside alternation (`['ab' | 'a']+ 'b'` on `"ab"`).
        let rx_grp = RegexProgram::compile("['ab' | 'a']+ 'b'", RegexFlags::default()).unwrap();
        let m3 = rx_grp
            .find_first("ab", &mut budget)
            .unwrap()
            .expect("must backtrack inside quantified group");
        assert_eq!(m3.text, "ab");

        // 3. True lazy quantifier finishes in O(1) steps on a 50k string.
        let rx_lazy = RegexProgram::compile(".*? 'x'", RegexFlags::default()).unwrap();
        let mut big = String::from("x");
        big.push_str(&"a".repeat(50_000));
        let mut tight_budget = 200;
        let m4 = rx_lazy
            .find_first(&big, &mut tight_budget)
            .unwrap()
            .expect("lazy .*? must match immediately");
        assert_eq!(m4.text, "x");

        // 4. Case-insensitive `:i` cross-case range `<[Z..a]>` and Unicode folding.
        let rx_ci = RegexProgram::compile(
            "<[Z..a]>",
            RegexFlags {
                ignore_case: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(rx_ci.find_first("A", &mut budget).unwrap().is_some());
        assert!(rx_ci.find_first("z", &mut budget).unwrap().is_some());

        // 5. Deeply nested groups fail cleanly at compile time (no stack overflow).
        let deep = format!("{}{}", "(".repeat(100), ")".repeat(100));
        assert!(RegexProgram::compile(&deep, RegexFlags::default()).is_err());
    }

    #[test]
    fn raku_s05_ltm_longest_token_literal_specificity_declarative_prefix_and_ratchet() {
        let mut budget = 100_000;

        // 1. `|` (LTM) picks longest match `'ab'`, whereas `||` (ordered) picks `'a'`.
        let rx_ltm = RegexProgram::compile("'a' | 'ab'", RegexFlags::default()).unwrap();
        let rx_ord = RegexProgram::compile("'a' || 'ab'", RegexFlags::default()).unwrap();
        assert_eq!(
            rx_ltm.find_first("ab", &mut budget).unwrap().unwrap().text,
            "ab"
        );
        assert_eq!(
            rx_ord.find_first("ab", &mut budget).unwrap().unwrap().text,
            "a"
        );

        // 2. Literal specificity tie-break: exact literal `'ifdef'` beats `<ident>` and
        //    `'if' <alpha>+` on equal-length matches regardless of branch order.
        let rx_spec =
            RegexProgram::compile("$<id>=<ident> | $<kw>='ifdef'", RegexFlags::default()).unwrap();
        let m_spec = rx_spec.find_first("ifdef", &mut budget).unwrap().unwrap();
        assert_eq!(
            m_spec.captures.get("kw").map(String::as_str),
            Some("ifdef")
        );
        assert!(!m_spec.captures.contains_key("id"));

        let rx_partial_lit = RegexProgram::compile(
            "$<gen>=['if' <alpha>+] | $<exact>='ifdef'",
            RegexFlags::default(),
        )
        .unwrap();
        let m_part = rx_partial_lit
            .find_first("ifdef", &mut budget)
            .unwrap()
            .unwrap();
        assert_eq!(
            m_part.captures.get("exact").map(String::as_str),
            Some("ifdef")
        );

        // 3. Declarative prefix stops at frugal/lazy quantifier `.+?`:
        //    `'abcd'` (decl=4, lit=4) beats `'a' .+? 'z'` (decl=1, lit=1) on `"abcdz"`.
        let rx_decl =
            RegexProgram::compile("'a' .+? 'z' | 'abcd'", RegexFlags::default()).unwrap();
        let m_decl = rx_decl.find_first("abcdz", &mut budget).unwrap().unwrap();
        assert_eq!(m_decl.text, "abcd");

        // 4. Grammar subrule LTM specificity: `<kw>` ('return') beats `<id>` (<alpha>+)
        //    even when `<id>` is declared first.
        let mut g = BTreeMap::new();
        g.insert(
            "id".to_string(),
            Arc::new(RegexProgram::compile("<alpha>+", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "kw".to_string(),
            Arc::new(RegexProgram::compile("'return'", RegexFlags::default()).unwrap()),
        );
        g.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("^ [ <id> | <kw> ] $", RegexFlags::default()).unwrap()),
        );
        let (node, events) = parse_grammar(&g, "top", "return", &mut budget, true).unwrap();
        let root = node.expect("grammar must match");
        assert_eq!(root.children.len(), 1);
        assert_eq!(root.children[0].rule, "kw");
        assert!(
            events.iter().any(|ev| ev.kind == "ltm"),
            "trace must record LTM decision event"
        );

        // 5. CPS continuation backtracking vs `:r` ratchet cut on LTM `|`.
        let rx_bt = RegexProgram::compile("[ 'a' | 'ab' ] 'b'", RegexFlags::default()).unwrap();
        assert_eq!(
            rx_bt.find_first("ab", &mut budget).unwrap().unwrap().text,
            "ab"
        );

        let rx_ratchet = RegexProgram::compile(
            "[ 'a' | 'ab' ] 'b'",
            RegexFlags {
                ratchet: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(
            rx_ratchet.find_first("ab", &mut budget).unwrap().is_none(),
            ":r ratchet must not backtrack out of LTM winner `'ab'`"
        );

        // 6. Deepest-offset failure diagnostic and live trace captures.
        let mut g_fail = BTreeMap::new();
        g_fail.insert(
            "pair".to_string(),
            Arc::new(
                RegexProgram::compile(
                    "$<k>=<ident> '=' $<v>=<digit>+",
                    RegexFlags {
                        sigspace: true,
                        ..Default::default()
                    },
                )
                .unwrap(),
            ),
        );
        g_fail.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile("^ <pair> $", RegexFlags::default()).unwrap()),
        );
        let (ok_node, ok_events) =
            parse_grammar(&g_fail, "top", "port = 8080", &mut budget, true).unwrap();
        assert!(ok_node.is_some());
        let pair_match = ok_events
            .iter()
            .find(|e| e.kind == "match" && e.rule == "pair")
            .expect("pair match event");
        assert_eq!(pair_match.captures.get("k").map(String::as_str), Some("port"));
        assert_eq!(pair_match.captures.get("v").map(String::as_str), Some("8080"));

        let (fail_node, fail_events) =
            parse_grammar(&g_fail, "top", "port = abc", &mut budget, true).unwrap();
        assert!(fail_node.is_none());
        let pair_fail = fail_events
            .iter()
            .find(|e| e.kind == "fail" && e.rule == "pair")
            .expect("pair fail event");
        assert_eq!(pair_fail.end, 7, "must pinpoint byte 7 where <digit> failed");
        assert!(
            pair_fail.detail.contains("<digit>"),
            "expected <digit> in failure detail, got: {}",
            pair_fail.detail
        );
    }

    #[test]
    fn kikko_alpha_custom_ws_ascii_cut_lookahead_params_large_linear_and_bounds() {
        let mut budget = 1_000_000;

        // 1. Custom `<ws>` override skips ASCII space/LF + `#` comments, rejects `\r` and NBSP.
        let rule_a = RegexFlags::parse_adverbs(":rule:a").unwrap();
        let token_a = RegexFlags::parse_adverbs(":token:a").unwrap();
        assert!(rule_a.ratchet && rule_a.sigspace && rule_a.ascii);
        assert!(token_a.ratchet && !token_a.sigspace && token_a.ascii);

        let mut g = BTreeMap::new();
        g.insert(
            "ws".to_string(),
            Arc::new(RegexProgram::compile("[ <[\\ \\t\\n]> | '#' <-[\\n\\r]>* ]*", token_a).unwrap()),
        );
        g.insert(
            "keyword".to_string(),
            Arc::new(RegexProgram::compile("[ 'import' | 'let' ] <!before <alnum>>", token_a).unwrap()),
        );
        g.insert(
            "ident".to_string(),
            Arc::new(RegexProgram::compile("<!keyword> <alpha + [_]> <alnum + [_ -]>*", token_a).unwrap()),
        );
        g.insert(
            "scalar".to_string(),
            Arc::new(
                RegexProgram::compile(
                    "\"'\" <[\\x20.. \\x7E] - ['\\\\]>* \"'\" | <digit>+ | 'true' | 'false'",
                    token_a,
                )
                .unwrap(),
            ),
        );
        g.insert(
            "val".to_string(),
            Arc::new(
                RegexProgram::compile(
                    " <?eq($0, 'lambda')> <ident> ':' :: '[' [ <ident> ]* ']' | 'lib.mkDefault' :: <scalar> | <scalar> ",
                    rule_a,
                )
                .unwrap(),
            ),
        );
        g.insert(
            "attr".to_string(),
            Arc::new(
                RegexProgram::compile(
                    " $<k>=<ident> '=' :: [ <?eq($0, 'pkgs')> <val('lambda')> | <val('scalar')> ] ';' ",
                    rule_a,
                )
                .unwrap(),
            ),
        );
        g.insert(
            "top".to_string(),
            Arc::new(
                RegexProgram::compile(
                    " ^ '{' :: <attr('scalar')>* '}' $ ",
                    rule_a,
                )
                .unwrap(),
            ),
        );

        // Valid input with comments & custom `<ws>` parses cleanly to SpanNode.
        let ok_src = "# leading comment\n{\n  host = lib.mkDefault 'kikko'; # inline\n  port = 443;\n}\n";
        let (ok_res, _) =
            parse_grammar_spans(&g, "top", ok_src, GrammarOptions::default(), &mut budget, false);
        let root = ok_res.expect("custom ws + rule:a + parameterized rules must succeed");
        assert_eq!(root.children.len(), 2);
        assert_eq!(&ok_src[root.children[0].captures["k"].0..root.children[0].captures["k"].1], "host");

        // Cut (`::`) after `lib.mkDefault` commits and pinpoints exact line:col & expected tokens.
        let bad_functor = "{\n  host = lib.mkDefault { __functor = 1; };\n}\n";
        let (err_res, _) = parse_grammar_spans(
            &g,
            "top",
            bad_functor,
            GrammarOptions::default(),
            &mut budget,
            false,
        );
        let err = err_res.expect_err("lib.mkDefault { __functor } must fail after :: cut");
        assert!(err.committed, "failure after :: must be marked committed");
        assert_eq!(err.line, 2);
        assert_eq!(err.rule, "scalar");
        assert!(err.found.contains('{'), "expected '{{' in found, got: {}", err.found);

        // `:a` / `:ascii` rejects Unicode NBSP (`\u{00A0}`), Arabic-Indic digits, and BiDi overrides.
        let bad_nbsp = "{\n  host =\u{00A0}'kikko';\n}\n";
        let (nbsp_res, _) = parse_grammar_spans(
            &g,
            "top",
            bad_nbsp,
            GrammarOptions::default(),
            &mut budget,
            false,
        );
        let nbsp_err = nbsp_res.expect_err("NBSP must be rejected under custom ASCII ws");
        assert!(nbsp_err.found.contains("U+00A0"), "got: {:?}", nbsp_err);

        let bad_bidi = "{\n  host = '\u{202E}evil';\n}\n";
        let (bidi_res, _) = parse_grammar_spans(
            &g,
            "top",
            bad_bidi,
            GrammarOptions::default(),
            &mut budget,
            false,
        );
        let bidi_err = bidi_res.expect_err("BiDi override must be rejected");
        assert!(bidi_err.found.contains("U+202E"), "got: {:?}", bidi_err);

        let rx_ascii_ws = RegexProgram::compile("^ \\s+ $", RegexFlags::parse_adverbs(":a").unwrap()).unwrap();
        assert!(rx_ascii_ws.find_first(" \t\n", &mut budget).unwrap().is_some());
        assert!(rx_ascii_ws.find_first("\u{00A0}", &mut budget).unwrap().is_none());
        assert!(rx_ascii_ws.find_first("\u{2028}", &mut budget).unwrap().is_none());

        // `<!keyword>` rejects `import = 1;` while allowing `imported = 1;`.
        let bad_kw = "{ import = 1; }";
        assert!(parse_grammar_spans(&g, "top", bad_kw, GrammarOptions::default(), &mut budget, false).0.is_err());
        let ok_kw_prefix = "{ imported = 1; }";
        assert!(parse_grammar_spans(&g, "top", ok_kw_prefix, GrammarOptions::default(), &mut budget, false).0.is_ok());

        // Parameterized rule allows lambda only when arg == 'lambda'.
        let mut g_pkg = g.clone();
        g_pkg.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(" ^ '{' :: <attr('pkgs')>* '}' $ ", rule_a).unwrap()),
        );
        assert!(parse_grammar_spans(&g_pkg, "top", "{ packages = p: [ firefox git ]; }", GrammarOptions::default(), &mut budget, false).0.is_ok());
        assert!(parse_grammar_spans(&g, "top", "{ packages = p: [ firefox git ]; }", GrammarOptions::default(), &mut budget, false).0.is_err());

        // 1,000-entry file parses cleanly in linear time (proving the 384-item cap is gone).
        let mut big_nix = String::from("{\n");
        for i in 0..1000 {
            big_nix.push_str(&format!("  key_{} = {};\n", i, i));
        }
        big_nix.push_str("}\n");
        let mut big_budget = 2_000_000;
        let (big_res, _) = parse_grammar_spans(
            &g,
            "top",
            &big_nix,
            GrammarOptions::default(),
            &mut big_budget,
            false,
        );
        let big_node = big_res.expect("1,000-entry grammar must parse cleanly with no 384 cap");
        assert_eq!(big_node.children.len(), 1000);

        // Configurable `max_depth` and `max_bytes` fail cleanly with structured `ParseError`.
        let mut g_nest = BTreeMap::new();
        g_nest.insert(
            "list".to_string(),
            Arc::new(RegexProgram::compile("'[' <list>? ']'", token_a).unwrap()),
        );
        let deep_brackets = format!("{}{}", "[".repeat(120), "]".repeat(120));
        let (depth_err, _) = parse_grammar_spans(
            &g_nest,
            "list",
            &deep_brackets,
            GrammarOptions {
                max_depth: 32,
                ..Default::default()
            },
            &mut budget,
            false,
        );
        assert_eq!(depth_err.unwrap_err().kind, "Max-Depth");

        let (bytes_err, _) = parse_grammar_spans(
            &g,
            "top",
            &big_nix,
            GrammarOptions {
                max_bytes: 128,
                ..Default::default()
            },
            &mut budget,
            false,
        );
        assert_eq!(bytes_err.unwrap_err().kind, "Input-Too-Large");

        // Left-recursion check catches `ws: Qr:rule{ 'a'? 'b' }` nullable-prefix self-cycle statically,
        // while allowing `ws: Qr:rule{ 'a' 'b' }` which consumes `'a'` before `<ws>`.
        let mut g_bad_ws = BTreeMap::new();
        g_bad_ws.insert(
            "ws".to_string(),
            Arc::new(RegexProgram::compile("'a'? 'b'", rule_a).unwrap()),
        );
        let err_ws = check_grammar_left_recursion(&g_bad_ws)
            .expect_err("nullable-prefix sigspace ws calling itself must be rejected statically");
        assert!(matches!(err_ws, RegexRuntimeError::LeftRecursion(_)));

        let mut g_ok_ws = BTreeMap::new();
        g_ok_ws.insert(
            "ws".to_string(),
            Arc::new(RegexProgram::compile("'a' 'b'", rule_a).unwrap()),
        );
        assert!(check_grammar_left_recursion(&g_ok_ws).is_ok());

        // Silent consuming `<.ident>` omits child nodes while still consuming tokens.
        let mut g_silent = g.clone();
        g_silent.insert(
            "top".to_string(),
            Arc::new(RegexProgram::compile(" ^ <.ident> '=' <ident> $ ", rule_a).unwrap()),
        );
        let (silent_res, _) = parse_grammar_spans(
            &g_silent,
            "top",
            "lhs = rhs",
            GrammarOptions::default(),
            &mut budget,
            false,
        );
        let silent_root = silent_res.expect("<.ident> must consume silently");
        assert_eq!(silent_root.children.len(), 1);
        assert_eq!(
            &"lhs = rhs"[silent_root.children[0].start..silent_root.children[0].end],
            "rhs"
        );
    }
}
