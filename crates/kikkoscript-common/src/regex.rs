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

/// Adverbs controlling matching behavior (`rx:i:r:s:a{...}`, `rx:token:a{...}`, `rx:rule:a{...}`).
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

    fn matches_char(self, ch: char, ignore_case: bool, ascii: bool) -> bool {
        let eff = if ignore_case && matches!(self, BuiltinClass::Upper | BuiltinClass::Lower) {
            BuiltinClass::Alpha
        } else {
            self
        };
        if ascii {
            return match eff {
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
        match eff {
            BuiltinClass::Alpha => ch.is_alphabetic(),
            BuiltinClass::Digit => is_unicode_decimal_digit(ch),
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
            BuiltinClass::Blank => is_unicode_blank(ch),
            BuiltinClass::Upper => ch.is_uppercase(),
            BuiltinClass::Lower => ch.is_lowercase(),
            BuiltinClass::Word => ch.is_alphanumeric() || ch == '_',
            BuiltinClass::Print => !ch.is_control(),
            BuiltinClass::Graph => !ch.is_control() && !ch.is_whitespace(),
            BuiltinClass::Punct => is_unicode_punct(ch),
            BuiltinClass::Cntrl => ch.is_control(),
            BuiltinClass::Ws | BuiltinClass::Ident => false,
        }
    }
}

#[inline]
fn in_cp_ranges(cp: u32, table: &[(u32, u32)]) -> bool {
    table
        .binary_search_by(|&(lo, hi)| {
            if cp < lo {
                core::cmp::Ordering::Greater
            } else if cp > hi {
                core::cmp::Ordering::Less
            } else {
                core::cmp::Ordering::Equal
            }
        })
        .is_ok()
}

/// Unicode General Category `Nd` (Decimal_Number) ranges (UCD 15.1).
const UNICODE_ND_RANGES: &[(u32, u32)] = &[
    (0x0030, 0x0039),
    (0x0660, 0x0669),
    (0x06F0, 0x06F9),
    (0x07C0, 0x07C9),
    (0x0966, 0x096F),
    (0x09E6, 0x09EF),
    (0x0A66, 0x0A6F),
    (0x0AE6, 0x0AEF),
    (0x0B66, 0x0B6F),
    (0x0BE6, 0x0BEF),
    (0x0C66, 0x0C6F),
    (0x0CE6, 0x0CEF),
    (0x0D66, 0x0D6F),
    (0x0DE6, 0x0DEF),
    (0x0E50, 0x0E59),
    (0x0ED0, 0x0ED9),
    (0x0F20, 0x0F29),
    (0x1040, 0x1049),
    (0x1090, 0x1099),
    (0x17E0, 0x17E9),
    (0x1810, 0x1819),
    (0x1946, 0x194F),
    (0x19D0, 0x19D9),
    (0x1A80, 0x1A89),
    (0x1A90, 0x1A99),
    (0x1B50, 0x1B59),
    (0x1BB0, 0x1BB9),
    (0x1C40, 0x1C49),
    (0x1C50, 0x1C59),
    (0xA620, 0xA629),
    (0xA8D0, 0xA8D9),
    (0xA900, 0xA909),
    (0xA9D0, 0xA9D9),
    (0xA9F0, 0xA9F9),
    (0xAA50, 0xAA59),
    (0xABF0, 0xABF9),
    (0xFF10, 0xFF19),
    (0x104A0, 0x104A9),
    (0x10D30, 0x10D39),
    (0x11066, 0x1106F),
    (0x110F0, 0x110F9),
    (0x11136, 0x1113F),
    (0x111D0, 0x111D9),
    (0x112F0, 0x112F9),
    (0x11450, 0x11459),
    (0x114D0, 0x114D9),
    (0x11650, 0x11659),
    (0x116C0, 0x116C9),
    (0x11730, 0x11739),
    (0x118E0, 0x118E9),
    (0x11950, 0x11959),
    (0x11C50, 0x11C59),
    (0x11D50, 0x11D59),
    (0x11DA0, 0x11DA9),
    (0x11F50, 0x11F59),
    (0x16A60, 0x16A69),
    (0x16AC0, 0x16AC9),
    (0x16B50, 0x16B59),
    (0x1D7CE, 0x1D7FF),
    (0x1E140, 0x1E149),
    (0x1E2F0, 0x1E2F9),
    (0x1E4F0, 0x1E4F9),
    (0x1E950, 0x1E959),
    (0x1FBF0, 0x1FBF9),
];

/// Unicode General + CJK Punctuation ranges (`\p{P}` core blocks).
const UNICODE_PUNCT_RANGES: &[(u32, u32)] = &[
    (0x00A1, 0x00A1),
    (0x00A7, 0x00A7),
    (0x00AB, 0x00AB),
    (0x00B6, 0x00B7),
    (0x00BB, 0x00BB),
    (0x00BF, 0x00BF),
    (0x037E, 0x037E),
    (0x0387, 0x0387),
    (0x055A, 0x055F),
    (0x0589, 0x058A),
    (0x05BE, 0x05BE),
    (0x05C0, 0x05C0),
    (0x05C3, 0x05C3),
    (0x05C6, 0x05C6),
    (0x05F3, 0x05F4),
    (0x0609, 0x060A),
    (0x060C, 0x060D),
    (0x061B, 0x061B),
    (0x061E, 0x061F),
    (0x066A, 0x066D),
    (0x06D4, 0x06D4),
    (0x0964, 0x0965),
    (0x2010, 0x2027),
    (0x2030, 0x2043),
    (0x2045, 0x2051),
    (0x2053, 0x205E),
    (0x2E00, 0x2E5D),
    (0x3001, 0x3003),
    (0x3008, 0x3011),
    (0x3014, 0x301F),
    (0x3030, 0x3030),
    (0x303D, 0x303D),
    (0x30A0, 0x30A0),
    (0x30FB, 0x30FB),
    (0xFE10, 0xFE19),
    (0xFE30, 0xFE52),
    (0xFE54, 0xFE61),
    (0xFE63, 0xFE63),
    (0xFE68, 0xFE68),
    (0xFE6A, 0xFE6B),
    (0xFF01, 0xFF03),
    (0xFF05, 0xFF0A),
    (0xFF0C, 0xFF0F),
    (0xFF1A, 0xFF1B),
    (0xFF1F, 0xFF20),
    (0xFF3B, 0xFF3D),
    (0xFF3F, 0xFF3F),
    (0xFF5B, 0xFF5B),
    (0xFF5D, 0xFF5D),
    (0xFF5F, 0xFF65),
];

#[inline]
fn is_unicode_decimal_digit(ch: char) -> bool {
    if ch.is_ascii() {
        ch.is_ascii_digit()
    } else {
        in_cp_ranges(ch as u32, UNICODE_ND_RANGES)
    }
}

#[inline]
fn is_unicode_punct(ch: char) -> bool {
    if ch.is_ascii() {
        ch.is_ascii_punctuation()
    } else {
        in_cp_ranges(ch as u32, UNICODE_PUNCT_RANGES)
    }
}

#[inline]
fn is_unicode_blank(ch: char) -> bool {
    matches!(
        ch,
        ' ' | '\t'
            | '\u{00A0}'
            | '\u{1680}'
            | '\u{2000}'..='\u{200A}'
            | '\u{202F}'
            | '\u{205F}'
            | '\u{3000}'
    )
}

/// Pushes Unicode full case-folding (C+F) of `ch` onto `out`.
#[inline]
fn push_unicode_casefold(ch: char, out: &mut String) {
    match ch {
        '\u{00DF}' | '\u{1E9E}' => out.push_str("ss"),
        '\u{0130}' => out.push_str("i\u{0307}"),
        '\u{03C2}' => out.push('\u{03C3}'),
        '\u{0149}' => out.push_str("\u{02BC}n"),
        '\u{01F0}' => out.push_str("j\u{030C}"),
        '\u{0390}' => out.push_str("\u{03B9}\u{0308}\u{0301}"),
        '\u{03B0}' => out.push_str("\u{03C5}\u{0308}\u{0301}"),
        '\u{0587}' => out.push_str("\u{0565}\u{0582}"),
        '\u{FB00}' => out.push_str("ff"),
        '\u{FB01}' => out.push_str("fi"),
        '\u{FB02}' => out.push_str("fl"),
        '\u{FB03}' => out.push_str("ffi"),
        '\u{FB04}' => out.push_str("ffl"),
        '\u{FB05}' | '\u{FB06}' => out.push_str("st"),
        _ => {
            for lc in ch.to_lowercase() {
                out.push(lc);
            }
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
                        // Single-char case folding only (consistent with `eq_char`;
                        // prevents multi-char expansions like `'ß'` -> `"SS"` or
                        // `'ﬁ'` -> `"FI"` from matching ASCII `<[A..Z]>` ranges).
                        let single_lo = {
                            let mut it = ch.to_lowercase();
                            match (it.next(), it.next()) {
                                (Some(c), None) => Some(c),
                                _ => None,
                            }
                        };
                        let single_hi = {
                            let mut it = ch.to_uppercase();
                            match (it.next(), it.next()) {
                                (Some(c), None) => Some(c),
                                _ => None,
                            }
                        };
                        (ch >= lo && ch <= hi)
                            || single_lo.is_some_and(|c| c >= lo && c <= hi)
                            || single_hi.is_some_and(|c| c >= lo && c <= hi)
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
                CharAtom::Builtin(cls) => cls.matches_char(ch, ignore_case, ascii),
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

/// Anchor assertions (`^`, `$`, `^^`, `$$`, `\b`, `\B`, `<<`, `>>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Anchor {
    StartOfString,
    EndOfString,
    StartOfLine,
    EndOfLine,
    WordBoundary,
    NonWordBoundary,
    LeftWordBoundary,
    RightWordBoundary,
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
    /// Named angle-bracket builtin (`<digit>`, `<ident>`, `<ws>`, etc.) —
    /// overridable by a same-named rule in a record grammar.
    Builtin(BuiltinClass),
    /// Backslash character-class escape (`\d`, `\w`, `\s`, `\h`, `\v`) —
    /// never hijacked by user grammar rules of the same name.
    CharBuiltin(BuiltinClass),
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
    /// Zero-width positive (`<?after ...>`) or negative (`<!after ...>`) lookbehind.
    Lookbehind {
        positive: bool,
        body: Box<RxNode>,
    },
    /// Logical newline (`\R`: `\r\n` or single vertical whitespace char).
    LogicalNewline,
    /// Non-newline (`\N`: any scalar except vertical whitespace).
    NotNewline,
    /// Inline flag override group (`[:i ...]`, `[:!i ...]`, `[:s ...]`, `[:r ...]`, `[:a ...]`).
    WithFlags {
        flags: RegexFlags,
        body: Box<RxNode>,
    },
    /// Raku capture-start marker `<(` overriding returned match start offset.
    CaptureStart,
    /// Raku capture-end marker `)>` overriding returned match end offset.
    CaptureEnd,
    /// Raku proto dispatch placeholder `<*>` invoking all `<rule>:sym<...>`
    /// candidates in the grammar ranked by Longest-Token Matching.
    ProtoDispatch,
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
        /// Precomputed at compile time so `match_quant_with_k` never walks ASTs.
        body_backtracks: bool,
        sep_backtracks: bool,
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
        let adv = self.flags.format_adverbs();
        if adv.is_empty() {
            write!(f, "/{}/", self.source)
        } else {
            write!(f, "/{} {}/", adv, self.source)
        }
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
    pub alias: Option<String>,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, (usize, usize)>,
    pub captures_all: BTreeMap<String, Vec<(usize, usize)>>,
    pub children: Vec<SpanNode>,
}

impl Drop for SpanNode {
    fn drop(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let mut stack = core::mem::take(&mut self.children);
        while let Some(mut node) = stack.pop() {
            stack.extend(core::mem::take(&mut node.children));
        }
    }
}

impl SpanNode {
    /// Iterative post-order materialization of string slices from `input`
    /// (zero Rust stack recursion, safe on deep CSTs).
    pub fn materialize(self, input: &str) -> ParseNode {
        struct Frame {
            rule: String,
            alias: Option<String>,
            start: usize,
            end: usize,
            captures: BTreeMap<String, (usize, usize)>,
            captures_all: BTreeMap<String, Vec<(usize, usize)>>,
            pending: Vec<SpanNode>,
            built: Vec<ParseNode>,
        }
        let make_frame = |mut node: SpanNode| {
            let mut kids = core::mem::take(&mut node.children);
            kids.reverse();
            Frame {
                rule: core::mem::take(&mut node.rule),
                alias: node.alias.take(),
                start: node.start,
                end: node.end,
                captures: core::mem::take(&mut node.captures),
                captures_all: core::mem::take(&mut node.captures_all),
                pending: kids,
                built: Vec::new(),
            }
        };
        let mut stack = vec![make_frame(self)];
        while let Some(top) = stack.last_mut() {
            if let Some(child) = top.pending.pop() {
                stack.push(make_frame(child));
                continue;
            }
            let frame = stack.pop().unwrap();
            let text = input
                .get(frame.start..frame.end)
                .unwrap_or("")
                .to_string();
            let captures = frame
                .captures
                .into_iter()
                .map(|(k, (s, e))| (k, input.get(s..e).unwrap_or("").to_string()))
                .collect();
            let captures_all = frame
                .captures_all
                .into_iter()
                .map(|(k, spans)| {
                    (
                        k,
                        spans
                            .into_iter()
                            .map(|(s, e)| input.get(s..e).unwrap_or("").to_string())
                            .collect(),
                    )
                })
                .collect();
            let built = ParseNode {
                rule: frame.rule,
                alias: frame.alias,
                text,
                start: frame.start,
                end: frame.end,
                captures,
                captures_all,
                children: frame.built,
            };
            if let Some(parent) = stack.last_mut() {
                parent.built.push(built);
            } else {
                return built;
            }
        }
        unreachable!("SpanNode::materialize stack starts with root")
    }
}

/// Structured parse tree node produced by `grammar-parse` / `grammar-parse-tree`
/// / `grammar-parse-result`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseNode {
    pub rule: String,
    pub alias: Option<String>,
    pub text: String,
    pub start: usize,
    pub end: usize,
    pub captures: BTreeMap<String, String>,
    pub captures_all: BTreeMap<String, Vec<String>>,
    pub children: Vec<ParseNode>,
}

impl Drop for ParseNode {
    fn drop(&mut self) {
        if self.children.is_empty() {
            return;
        }
        let mut stack = core::mem::take(&mut self.children);
        while let Some(mut node) = stack.pop() {
            stack.extend(core::mem::take(&mut node.children));
        }
    }
}

/// Resource limits for [`parse_grammar_spans`] / [`parse_grammar_result`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrammarOptions {
    /// Maximum rule call nesting depth (default `96`).
    pub max_depth: usize,
    /// Maximum matcher step budget (default `5_000_000`).
    pub max_steps: usize,
    /// Maximum input length in bytes (default `16 MiB`, matching `grammar-default-opts`).
    pub max_bytes: usize,
    /// Maximum internal matcher trail & CST allocation budget in bytes (default `64 MiB`).
    pub max_alloc_bytes: usize,
}

impl Default for GrammarOptions {
    fn default() -> Self {
        GrammarOptions {
            max_depth: DEFAULT_MAX_RULE_DEPTH,
            max_steps: 5_000_000,
            max_bytes: 16 * 1024 * 1024,
            max_alloc_bytes: 64 * 1024 * 1024,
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

#[inline]
fn is_invisible_or_bidi(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{00A0}'
                | '\u{061C}'
                | '\u{200B}'
                | '\u{200E}'
                | '\u{200F}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{FEFF}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2066}'..='\u{2069}'
        )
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
        c if matches!(
            c,
            '\u{061C}' | '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
        ) =>
        {
            format!("BiDi override (U+{:04X})", c as u32)
        }
        c if c.is_control() => format!("control char (U+{:04X})", c as u32),
        _ => {
            let mut snippet = String::new();
            for ch in rest.chars().take(16) {
                if is_invisible_or_bidi(ch) {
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
        Self::compile_with_sym(pattern, flags, None)
    }

    /// Parses and compiles a Raku-style regex pattern with optional `:sym<...>`
    /// literal binding for `<sym>` inside `multi` grammar rules.
    pub fn compile_with_sym(
        pattern: &str,
        flags: RegexFlags,
        sym_literal: Option<&str>,
    ) -> Result<Self, String> {
        let mut parser = RxParser {
            src: pattern,
            pos: 0,
            flags,
            depth: 0,
            sym_literal,
            in_capture_markers: 0,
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
        self.find_first_bounded(input, step_budget, 64 * 1024 * 1024)
    }

    /// Searches `input` from the beginning for the first match, respecting `max_alloc_bytes`.
    pub fn find_first_bounded(
        &self,
        input: &str,
        step_budget: &mut usize,
        max_alloc_bytes: usize,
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
                max_alloc_bytes,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let mut total_bytes = m_end.saturating_sub(m_start);
                for (k, s, e) in &engine.cap_trail {
                    total_bytes = total_bytes.saturating_add(k.len() + (*e - *s) + 48);
                }
                for (s, e) in &engine.pos_trail {
                    total_bytes = total_bytes.saturating_add((*e - *s) + 24);
                }
                if total_bytes > max_alloc_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_alloc_bytes));
                }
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
                    text: input[m_start..m_end].to_string(),
                    start: m_start,
                    end: m_end,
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
        self.find_all_bounded(input, step_budget, usize::MAX)
    }

    /// Finds all non-overlapping matches in `input`, failing before allocating
    /// past `max_output_bytes`.
    pub fn find_all_bounded(
        &self,
        input: &str,
        step_budget: &mut usize,
        max_output_bytes: usize,
    ) -> Result<Vec<RegexMatch>, RegexRuntimeError> {
        let empty = BTreeMap::new();
        let mut out = Vec::new();
        let mut pos = 0usize;
        let mut alloc_used = 0usize;
        while pos <= input.len() {
            let rem_alloc = max_output_bytes.saturating_sub(alloc_used);
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                rem_alloc,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let mut item_bytes = m_end.saturating_sub(m_start).saturating_add(128);
                for (k, s, e) in &engine.cap_trail {
                    item_bytes = item_bytes.saturating_add(k.len() + (*e - *s) + 48);
                }
                for (s, e) in &engine.pos_trail {
                    item_bytes = item_bytes.saturating_add((*e - *s) + 24);
                }
                alloc_used = alloc_used.saturating_add(item_bytes);
                if alloc_used > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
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
                    text: input[m_start..m_end].to_string(),
                    start: m_start,
                    end: m_end,
                    captures,
                    pos: pos_caps,
                });
                let advance = end.max(m_end);
                if advance > pos {
                    pos = advance;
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

    /// Replaces all non-overlapping matches in `input` with `replacement`
    /// (expanding `$0`, `$1`, ..., `$<name>`, and `$$`), failing before
    /// allocating past `max_output_bytes`.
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
            let rem_alloc = max_output_bytes.saturating_sub(out.len());
            let mut engine = Matcher::new(
                input,
                &empty,
                self.flags,
                step_budget,
                DEFAULT_MAX_RULE_DEPTH,
                rem_alloc,
                false,
                "<regex>",
            );
            if let MatchSignal::Matched(end) = engine.match_top(&self.root, pos)? {
                let (m_start, m_end) = engine.effective_match_bounds(pos, end);
                let replace_start = m_start.max(cursor);
                let prefix_len = replace_start.saturating_sub(cursor);
                if out.len().saturating_add(prefix_len) > max_output_bytes {
                    return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
                }
                out.push_str(&input[cursor..replace_start]);
                append_expanded_replacement(
                    &mut out,
                    replacement,
                    input,
                    &engine.pos_trail,
                    &engine.cap_trail,
                    max_output_bytes,
                )?;
                cursor = m_end.max(replace_start);
                let advance = end.max(m_end);
                if advance > pos {
                    pos = advance;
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

/// Expands `$0`, `$1`, ..., `$<name>`, and `$$` in a `regex-replace` template
/// while strictly bounding `out.len() <= max_output_bytes`.
fn append_expanded_replacement(
    out: &mut String,
    template: &str,
    input: &str,
    pos_trail: &[(usize, usize)],
    cap_trail: &[(String, usize, usize)],
    max_output_bytes: usize,
) -> Result<(), RegexRuntimeError> {
    let push_checked = |out: &mut String, piece: &str| -> Result<(), RegexRuntimeError> {
        if out.len().saturating_add(piece.len()) > max_output_bytes {
            return Err(RegexRuntimeError::OutputLimitExceeded(max_output_bytes));
        }
        out.push_str(piece);
        Ok(())
    };
    let bytes = template.as_bytes();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'$' {
            if i > lit_start {
                push_checked(out, &template[lit_start..i])?;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == b'$' {
                push_checked(out, "$")?;
                i += 2;
                lit_start = i;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if let Ok(idx) = template[i + 1..j].parse::<usize>() {
                    if let Some(&(s, e)) = pos_trail.get(idx) {
                        push_checked(out, &input[s..e])?;
                    }
                }
                i = j;
                lit_start = i;
                continue;
            }
            if i + 2 < bytes.len() && bytes[i + 1] == b'<' {
                if let Some(rel_close) = template[i + 2..].find('>') {
                    let name = &template[i + 2..i + 2 + rel_close];
                    if !name.is_empty()
                        && name
                            .chars()
                            .all(|c| c.is_alphanumeric() || c == '_' || c == '-')
                    {
                        if let Some((_, s, e)) = cap_trail.iter().rev().find(|(k, _, _)| k == name)
                        {
                            push_checked(out, &input[*s..*e])?;
                        }
                        i = i + 2 + rel_close + 1;
                        lit_start = i;
                        continue;
                    }
                }
            }
            // Literal `$` when not followed by `$`, digit, or valid `<name>`
            push_checked(out, "$")?;
            i += 1;
            lit_start = i;
        } else {
            i += 1;
        }
    }
    if lit_start < template.len() {
        push_checked(out, &template[lit_start..])?;
    }
    Ok(())
}

/// Checks the grammar's static left-call graph for zero-consumption left-recursion
/// cycles iteratively (safe against deep rule chains with zero stack recursion).
pub fn check_grammar_left_recursion(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
) -> Result<(), RegexRuntimeError> {
    let mut budget = 5_000_000usize;
    check_grammar_left_recursion_budgeted(grammar, &mut budget)
}

/// Budgeted static left-recursion check charging `step_budget` on every AST node
/// visit and deduplicating shared `Arc<RegexProgram>` pointers across passes.
pub fn check_grammar_left_recursion_budgeted(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    let defined: BTreeSet<&str> = grammar.keys().map(String::as_str).collect();
    // Detect whether any subrule call in the grammar passes an empty literal `""`
    // argument; otherwise `$0` is treated as non-nullable for recursive delimiters.
    let mut has_empty_arg = false;
    let mut seen_ptrs: BTreeSet<usize> = BTreeSet::new();
    for prog in grammar.values() {
        let ptr = Arc::as_ptr(prog) as usize;
        if seen_ptrs.insert(ptr) && node_has_empty_arg(&prog.root, step_budget)? {
            has_empty_arg = true;
            break;
        }
    }

    let mut nullable: BTreeSet<String> = BTreeSet::new();
    // Bounded fixed-point nullability over grammar rules with per-pass Arc dedup.
    for _ in 0..=grammar.len() {
        let mut changed = false;
        let mut pass_cache: BTreeMap<usize, bool> = BTreeMap::new();
        for (name, prog) in grammar {
            if nullable.contains(name) {
                continue;
            }
            let ptr = Arc::as_ptr(prog) as usize;
            let is_null = if let Some(&cached) = pass_cache.get(&ptr) {
                cached
            } else {
                let v = node_nullable(
                    &prog.root,
                    &nullable,
                    &defined,
                    has_empty_arg,
                    step_budget,
                )?;
                pass_cache.insert(ptr, v);
                v
            };
            if is_null {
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
        collect_left_calls(
            name,
            &prog.root,
            &nullable,
            &defined,
            has_empty_arg,
            None,
            &mut targets,
            step_budget,
        )?;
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
            if *step_budget == 0 {
                return Err(RegexRuntimeError::StepBudgetExceeded);
            }
            *step_budget -= 1;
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

fn charge_static_step(step_budget: &mut usize) -> Result<(), RegexRuntimeError> {
    if *step_budget == 0 {
        return Err(RegexRuntimeError::StepBudgetExceeded);
    }
    *step_budget -= 1;
    Ok(())
}

fn node_has_empty_arg(node: &RxNode, step_budget: &mut usize) -> Result<bool, RegexRuntimeError> {
    charge_static_step(step_budget)?;
    Ok(match node {
        RxNode::Subrule { args, .. } => args
            .iter()
            .any(|a| matches!(a, RuleArg::Lit(s) if s.is_empty())),
        RxNode::Seq(xs) | RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                if node_has_empty_arg(x, step_budget)? {
                    return Ok(true);
                }
            }
            false
        }
        RxNode::Quant { body, sep, .. } => {
            node_has_empty_arg(body, step_budget)?
                || match sep {
                    Some(s) => node_has_empty_arg(s, step_budget)?,
                    None => false,
                }
        }
        RxNode::PosCapture(inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_has_empty_arg(inner, step_budget)?,
        _ => false,
    })
}

fn node_nullable(
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
    has_empty_arg: bool,
    step_budget: &mut usize,
) -> Result<bool, RegexRuntimeError> {
    charge_static_step(step_budget)?;
    Ok(match node {
        RxNode::Empty
        | RxNode::Anchor(_)
        | RxNode::Commit
        | RxNode::CommitRule
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::Lookahead { .. }
        | RxNode::Lookbehind { .. }
        | RxNode::ParamEq { .. } => true,
        RxNode::ParamRef(_) => has_empty_arg,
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
        | RxNode::LogicalNewline
        | RxNode::NotNewline
        | RxNode::CharBuiltin(_)
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_) => false,
        RxNode::ProtoDispatch => false,
        RxNode::Seq(xs) => {
            for x in xs {
                if !node_nullable(x, nullable_rules, defined_rules, has_empty_arg, step_budget)? {
                    return Ok(false);
                }
            }
            true
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                if node_nullable(x, nullable_rules, defined_rules, has_empty_arg, step_budget)? {
                    return Ok(true);
                }
            }
            false
        }
        RxNode::Quant { body, min, sep, .. } => {
            if *min == 0 {
                true
            } else if !node_nullable(body, nullable_rules, defined_rules, has_empty_arg, step_budget)? {
                false
            } else if *min >= 2 {
                match sep {
                    Some(s) => node_nullable(s, nullable_rules, defined_rules, has_empty_arg, step_budget)?,
                    None => true,
                }
            } else {
                true
            }
        }
        RxNode::PosCapture(inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => {
            node_nullable(inner, nullable_rules, defined_rules, has_empty_arg, step_budget)?
        }
        RxNode::Subrule {
            name,
            zero_width,
            negated,
            ..
        } => *zero_width || *negated || nullable_rules.contains(name),
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_left_calls(
    current_rule: &str,
    node: &RxNode,
    nullable_rules: &BTreeSet<String>,
    defined_rules: &BTreeSet<&str>,
    has_empty_arg: bool,
    param_guard: Option<(usize, &str)>,
    out: &mut BTreeSet<String>,
    step_budget: &mut usize,
) -> Result<(), RegexRuntimeError> {
    charge_static_step(step_budget)?;
    match node {
        RxNode::Subrule { name, args, .. } => {
            // Skip terminating parameterized mode transitions such as
            // `<?eq($0, 'a')> <val('b')>` where the called arg differs from the guard.
            if name == current_rule {
                if let Some((idx, expected)) = param_guard {
                    if let Some(RuleArg::Lit(arg_lit)) = args.get(idx) {
                        if arg_lit.as_str() != expected {
                            return Ok(());
                        }
                    }
                }
            }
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
            collect_left_calls(
                current_rule,
                body,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
        }
        RxNode::Seq(xs) => {
            let mut active_guard = param_guard;
            for x in xs {
                if let RxNode::ParamEq {
                    index,
                    value,
                    positive: true,
                } = x
                {
                    active_guard = Some((*index, value.as_str()));
                }
                collect_left_calls(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    active_guard,
                    out,
                    step_budget,
                )?;
                if !node_nullable(x, nullable_rules, defined_rules, has_empty_arg, step_budget)? {
                    break;
                }
            }
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            for x in xs {
                collect_left_calls(
                    current_rule,
                    x,
                    nullable_rules,
                    defined_rules,
                    has_empty_arg,
                    param_guard,
                    out,
                    step_budget,
                )?;
            }
        }
        RxNode::Quant { body, max, sep, .. } => {
            if *max == Some(0) {
                return Ok(());
            }
            collect_left_calls(
                current_rule,
                body,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
            if node_nullable(body, nullable_rules, defined_rules, has_empty_arg, step_budget)? {
                if let Some(s) = sep {
                    collect_left_calls(
                        current_rule,
                        s,
                        nullable_rules,
                        defined_rules,
                        has_empty_arg,
                        param_guard,
                        out,
                        step_budget,
                    )?;
                }
            }
        }
        RxNode::PosCapture(inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => {
            collect_left_calls(
                current_rule,
                inner,
                nullable_rules,
                defined_rules,
                has_empty_arg,
                param_guard,
                out,
                step_budget,
            )?;
        }
        RxNode::ProtoDispatch => {
            let prefix = format!("{}:sym<", current_rule);
            for &name in defined_rules {
                if name.starts_with(&prefix) && name.ends_with('>') {
                    out.insert(name.to_string());
                }
            }
        }
        _ => {}
    }
    Ok(())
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
    parse_grammar_spans_inner(
        grammar,
        start_rule,
        input,
        options,
        step_budget,
        record_trace,
        false,
    )
}

/// Same as [`parse_grammar_spans`], skipping the static left-recursion pass
/// when the caller has already verified and cached `check_grammar_left_recursion_budgeted`
/// for this immutable grammar instance.
pub fn parse_grammar_spans_prechecked(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
) -> (Result<SpanNode, ParseError>, Vec<TraceEvent>) {
    parse_grammar_spans_inner(
        grammar,
        start_rule,
        input,
        options,
        step_budget,
        record_trace,
        true,
    )
}

fn parse_grammar_spans_inner(
    grammar: &BTreeMap<String, Arc<RegexProgram>>,
    start_rule: &str,
    input: &str,
    options: GrammarOptions,
    step_budget: &mut usize,
    record_trace: bool,
    lr_prechecked: bool,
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

    // Enforce the stricter of caller's `options.max_steps` and fiber's remaining `step_budget`
    // BEFORE running static left-recursion analysis (blocking unbudgeted CPU DoS).
    let initial_outer = *step_budget;
    let mut effective_budget = initial_outer.min(options.max_steps);

    if !lr_prechecked {
        if let Err(err) = check_grammar_left_recursion_budgeted(grammar, &mut effective_budget) {
            let consumed = initial_outer
                .min(options.max_steps)
                .saturating_sub(effective_budget);
            *step_budget = initial_outer.saturating_sub(consumed);
            return (
                Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
                Vec::new(),
            );
        }
    }
    let Some(root_prog) = grammar.get(start_rule) else {
        let consumed = initial_outer
            .min(options.max_steps)
            .saturating_sub(effective_budget);
        *step_budget = initial_outer.saturating_sub(consumed);
        let err = RegexRuntimeError::MissingRule(start_rule.to_string());
        return (
            Err(runtime_err_to_parse_error(&err, start_rule, input, 0)),
            Vec::new(),
        );
    };

    let mut matcher = Matcher::new(
        input,
        grammar,
        root_prog.flags,
        &mut effective_budget,
        options.max_depth.max(1),
        options.max_alloc_bytes,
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
            let (m_start, m_end) = matcher.effective_match_bounds(0, end);
            let mut captures = BTreeMap::new();
            let mut captures_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
            for (k, s, e) in matcher.cap_trail {
                captures_all.entry(k.clone()).or_default().push((s, e));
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
                    offset: m_start,
                    end: m_end,
                    detail: input[m_start..m_end].to_string(),
                    captures: mat_caps,
                });
            }
            let node = SpanNode {
                rule: start_rule.to_string(),
                alias: None,
                start: m_start,
                end: m_end,
                captures,
                captures_all,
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
    let rule = match err {
        RegexRuntimeError::MissingRule(r) => r.clone(),
        _ => start_rule.to_string(),
    };
    ParseError {
        kind,
        offset,
        line,
        col,
        rule,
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
    let opts = GrammarOptions {
        max_depth: DEFAULT_MAX_RULE_DEPTH,
        max_steps: *step_budget,
        max_bytes: usize::MAX,
        max_alloc_bytes: 64 * 1024 * 1024,
    };
    let (res, trace) = parse_grammar_spans(grammar, start_rule, input, opts, step_budget, record_trace);
    match res {
        Ok(span_node) => Ok((Some(span_node.materialize(input)), trace)),
        Err(err) => match err.kind {
            "Step-Budget" => Err(RegexRuntimeError::StepBudgetExceeded),
            "Output-Limit" => Err(RegexRuntimeError::OutputLimitExceeded(opts.max_alloc_bytes)),
            "Max-Depth" => Err(RegexRuntimeError::MaxDepthExceeded),
            "Input-Too-Large" => Err(RegexRuntimeError::InputTooLarge(opts.max_bytes)),
            "Missing-Rule" => Err(RegexRuntimeError::MissingRule(err.rule)),
            "Left-Recursion" => {
                // Re-extract cycle list from formatted message cleanly.
                let cycle = err
                    .message
                    .strip_prefix("Left-recursive grammar cycle detected: ")
                    .unwrap_or(&err.message)
                    .split(" -> ")
                    .map(str::to_string)
                    .collect();
                Err(RegexRuntimeError::LeftRecursion(cycle))
            }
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
    sym_literal: Option<&'a str>,
    in_capture_markers: usize,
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
            if Some(ch) == stop {
                if ch == ')' && self.in_capture_markers > 0 && self.rest().starts_with(")>") {
                    // `)>` closes a `<( ... )>` capture marker, not an enclosing `(...)`.
                } else if ch == '>'
                    && self.rest().starts_with(">>")
                    && self.rest()[2..].trim_start().starts_with('>')
                {
                    // `>>` is a right word boundary before the closing `>` of `<?before ...>`.
                } else {
                    break;
                }
            }
            if ch == '|' {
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

        let body_backtracks = node_has_internal_backtracking(&atom);
        let sep_backtracks = sep
            .as_deref()
            .is_some_and(node_has_internal_backtracking);
        Ok(RxNode::Quant {
            body: Box::new(atom),
            min,
            max,
            mode,
            sep,
            trailing_sep,
            body_backtracks,
            sep_backtracks,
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
                let saved_flags = self.flags;
                let mut group_flags = saved_flags;
                let mut had_inline_adverb = false;
                loop {
                    let save_pos = self.pos;
                    self.skip_ws_and_comments();
                    if self.peek() == Some(':') && !self.rest().starts_with("::") {
                        self.bump(); // ':'
                        let negated = if self.peek() == Some('!') {
                            self.bump();
                            true
                        } else {
                            false
                        };
                        let name_start = self.pos;
                        while let Some(c) = self.peek() {
                            if c.is_ascii_alphabetic() {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        let adv = &self.src[name_start..self.pos];
                        match adv {
                            "i" | "ignorecase" => group_flags.ignore_case = !negated,
                            "r" | "ratchet" | "token" => group_flags.ratchet = !negated,
                            "s" | "sigspace" => group_flags.sigspace = !negated,
                            "a" | "ascii" => group_flags.ascii = !negated,
                            "rule" => {
                                group_flags.ratchet = !negated;
                                group_flags.sigspace = !negated;
                            }
                            other => {
                                return Err(format!(
                                    "Unknown inline regex adverb `:{}{}` inside `[...]` group",
                                    if negated { "!" } else { "" },
                                    other
                                ));
                            }
                        }
                        had_inline_adverb = true;
                    } else {
                        self.pos = save_pos;
                        break;
                    }
                }
                self.flags = group_flags;
                let inner_res = self.parse_alt(Some(']'));
                self.flags = saved_flags;
                let inner = inner_res?;
                if self.bump() != Some(']') {
                    return Err("Unclosed `[` group in regex".to_string());
                }
                if had_inline_adverb && group_flags != saved_flags {
                    Ok(RxNode::WithFlags {
                        flags: group_flags,
                        body: Box::new(inner),
                    })
                } else {
                    Ok(inner)
                }
            }
            '(' => {
                self.bump();
                let inner = self.parse_alt(Some(')'))?;
                if self.bump() != Some(')') {
                    return Err("Unclosed `(` capture group in regex".to_string());
                }
                Ok(RxNode::PosCapture(Box::new(inner)))
            }
            ')' if self.in_capture_markers > 0 && self.rest().starts_with(")>") => {
                self.pos += 2;
                self.in_capture_markers -= 1;
                Ok(RxNode::CaptureEnd)
            }
            '>' if self.rest().starts_with(">>") => {
                self.pos += 2;
                Ok(RxNode::Anchor(Anchor::RightWordBoundary))
            }
            '<' if self.rest().starts_with("<<") => {
                self.pos += 2;
                Ok(RxNode::Anchor(Anchor::LeftWordBoundary))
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
            'd' => RxNode::CharBuiltin(BuiltinClass::Digit),
            'D' => RxNode::NegBuiltin(BuiltinClass::Digit),
            'w' => RxNode::CharBuiltin(BuiltinClass::Word),
            'W' => RxNode::NegBuiltin(BuiltinClass::Word),
            's' => RxNode::CharBuiltin(BuiltinClass::Space),
            'S' => RxNode::NegBuiltin(BuiltinClass::Space),
            'h' => RxNode::CharBuiltin(BuiltinClass::HSpace),
            'H' => RxNode::NegBuiltin(BuiltinClass::HSpace),
            'v' => RxNode::CharBuiltin(BuiltinClass::VSpace),
            'V' => RxNode::NegBuiltin(BuiltinClass::VSpace),
            'b' => RxNode::Anchor(Anchor::WordBoundary),
            'B' => RxNode::Anchor(Anchor::NonWordBoundary),
            'N' => RxNode::NotNewline,
            'R' => RxNode::LogicalNewline,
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

        // Raku capture-start marker `<(`
        if self.peek() == Some('(') {
            self.bump();
            self.in_capture_markers += 1;
            return Ok(RxNode::CaptureStart);
        }

        self.skip_ws_and_comments();

        // Raku proto dispatch `<*>`
        if self.peek() == Some('*') {
            self.bump();
            self.skip_ws_and_comments();
            if self.bump() != Some('>') {
                return Err("Expected closing `>` in `<*>` proto dispatch".to_string());
            }
            return Ok(RxNode::ProtoDispatch);
        }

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
            if kw == "after" {
                self.skip_ws_and_comments();
                let prev_sigspace = self.flags.sigspace;
                let body = self.parse_alt(Some('>'))?;
                self.flags.sigspace = prev_sigspace;
                if self.bump() != Some('>') {
                    return Err("Expected closing `>` in `<?after ...>` / `<!after ...>`".to_string());
                }
                return Ok(RxNode::Lookbehind {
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

        // Named built-in class or grammar subrule `<ident>`, `<digit>`, `<alpha + [_]>`, `<alpha-[a]>`, `<val('lambda')>`
        let start = self.pos;
        while let Some(c) = self.peek() {
            if c == '-' {
                // Stop before `-` when the prefix is already a single-char builtin
                // and `-` introduces composite class subtraction (e.g., `<alpha-[a]>` or `<alnum-digit>`).
                let prefix = &self.src[start..self.pos];
                if BuiltinClass::from_name(prefix).is_some_and(BuiltinClass::is_single_char) {
                    let after_dash = &self.src[self.pos + 1..];
                    if after_dash.starts_with('[')
                        || after_dash.starts_with(|ch: char| ch.is_whitespace())
                        || after_dash.starts_with(|ch: char| ch.is_ascii_alphabetic())
                            && BuiltinClass::from_name(
                                after_dash
                                    .split(|ch: char| !ch.is_ascii_alphanumeric())
                                    .next()
                                    .unwrap_or(""),
                            )
                            .is_some_and(BuiltinClass::is_single_char)
                    {
                        break;
                    }
                }
                self.bump();
            } else if c.is_alphanumeric() || c == '_' {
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

        if args.is_empty() && name == "sym" && !negated {
            if let Some(sym_lit) = self.sym_literal {
                return Ok(RxNode::NamedCapture(
                    "sym".to_string(),
                    Box::new(RxNode::Literal(sym_lit.to_string())),
                ));
            }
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
                    if c.is_alphanumeric() || c == '_' {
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
                if self.peek() == Some(']') {
                    return Err("Missing range end before `]` in character class".to_string());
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
    cap_start_override: Option<usize>,
    cap_end_override: Option<usize>,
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

/// Hard ceiling on cumulative CPS recursion frames inside `Matcher` so neither
/// flat `Seq`s nor nested compound quantifiers can ever overflow the Rust stack
/// (even on 2 MiB unoptimized debug thread stacks).
const MAX_CPS_DEPTH: usize = 128;

/// Declarative prefix score for Raku S05 Longest-Token Matching (`|`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LtmScore {
    decl_len: usize,
    lit_prefix: usize,
    still_lit: bool,
    /// `true` once probing hits a procedural barrier (`::`, `:::`, lazy quant,
    /// `||`, or a backtracking sub-construct) so outer `Seq` probing stops here.
    terminated: bool,
}

impl LtmScore {
    const fn zero() -> Self {
        LtmScore {
            decl_len: 0,
            lit_prefix: 0,
            still_lit: true,
            terminated: false,
        }
    }

    fn key(self) -> (usize, usize) {
        (self.decl_len, self.lit_prefix)
    }
}

/// Precomputed at compile time on `RxNode::Quant` and used by `match_seq_with_k`
/// so matching never walks ASTs dynamically.
fn node_has_internal_backtracking(node: &RxNode) -> bool {
    match node {
        RxNode::AltOrdered(_) | RxNode::AltLongest(_) | RxNode::ProtoDispatch => true,
        RxNode::Quant {
            mode,
            body_backtracks,
            sep_backtracks,
            ..
        } => *mode != QuantMode::Ratchet || *body_backtracks || *sep_backtracks,
        RxNode::Seq(xs) => xs.iter().any(node_has_internal_backtracking),
        RxNode::PosCapture(inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. } => node_has_internal_backtracking(inner),
        _ => false,
    }
}

fn describe_expected_atom(node: &RxNode) -> Option<String> {
    match node {
        RxNode::Literal(s) => Some(format!("'{}'", s)),
        RxNode::AnyChar => Some(".".to_string()),
        RxNode::LogicalNewline => Some("\\R".to_string()),
        RxNode::NotNewline => Some("\\N".to_string()),
        RxNode::Anchor(a) => Some(
            match a {
                Anchor::StartOfString => "^",
                Anchor::EndOfString => "$",
                Anchor::StartOfLine => "^^",
                Anchor::EndOfLine => "$$",
                Anchor::WordBoundary => "\\b",
                Anchor::NonWordBoundary => "\\B",
                Anchor::LeftWordBoundary => "<<",
                Anchor::RightWordBoundary => ">>",
            }
            .to_string(),
        ),
        RxNode::Builtin(c) | RxNode::CharBuiltin(c) => Some(format!("<{}>", builtin_class_name(*c))),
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
    /// Cumulative CPS call depth guard preventing Rust stack overflow.
    cps_depth: usize,
    /// Hard byte budget bounding trail, checkpoint, and trace allocations.
    alloc_budget: usize,
    alloc_used: usize,
    record_trace: bool,
    trace: Vec<TraceEvent>,
    /// Flat zero-copy span trails (rolled back in O(1) via `Mark`).
    cap_trail: Vec<(String, usize, usize)>,
    pos_trail: Vec<(usize, usize)>,
    child_trail: Vec<SpanNode>,
    /// Optional `<(` / `)>` capture boundary overrides for the active rule.
    cap_start_override: Option<usize>,
    cap_end_override: Option<usize>,
    /// Active rule parameter stack (for parameterized rules `<val('lambda')>`).
    param_stack: Vec<Vec<String>>,
    /// Always-on farthest-failure diagnostic tracking.
    current_rule: String,
    furthest_pos: usize,
    furthest_rule: String,
    furthest_expected: Vec<String>,
    /// Highest committed (`::` / `:::`) failure, taking precedence over non-committed misses.
    committed_fail: Option<(usize, String, Vec<String>)>,
    /// Non-zero inside negative lookahead (`<!before>` / `<!rule>`) or `<ws>` so
    /// rejected speculative probes never pollute expected tokens or committed cuts.
    suppress_failures: usize,
}

impl<'a> Matcher<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        input: &'a str,
        grammar: &'a BTreeMap<String, Arc<RegexProgram>>,
        flags: RegexFlags,
        step_budget: &'a mut usize,
        max_depth: usize,
        alloc_budget: usize,
        record_trace: bool,
        start_rule: &str,
    ) -> Self {
        Matcher {
            input,
            grammar,
            flags,
            step_budget,
            max_depth,
            cps_depth: 0,
            alloc_budget,
            alloc_used: 0,
            record_trace,
            trace: Vec::new(),
            cap_trail: Vec::new(),
            pos_trail: Vec::new(),
            child_trail: Vec::new(),
            cap_start_override: None,
            cap_end_override: None,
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
    fn charge_alloc(&mut self, bytes: usize) -> Result<(), RegexRuntimeError> {
        let next = self.alloc_used.saturating_add(bytes);
        if next > self.alloc_budget {
            return Err(RegexRuntimeError::OutputLimitExceeded(self.alloc_budget));
        }
        self.alloc_used = next;
        Ok(())
    }

    #[inline]
    fn push_cap(&mut self, name: String, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
        self.charge_alloc(name.len().saturating_add(48))?;
        self.cap_trail.push((name, start, end));
        Ok(())
    }

    #[inline]
    fn push_pos(&mut self, start: usize, end: usize) -> Result<(), RegexRuntimeError> {
        self.charge_alloc(24)?;
        self.pos_trail.push((start, end));
        Ok(())
    }

    #[inline]
    fn push_child(&mut self, node: SpanNode) -> Result<(), RegexRuntimeError> {
        let est = node
            .rule
            .len()
            .saturating_add(node.captures.len().saturating_mul(48))
            .saturating_add(128);
        self.charge_alloc(est)?;
        self.child_trail.push(node);
        Ok(())
    }

    #[inline]
    fn push_trace(&mut self, ev: TraceEvent) -> Result<(), RegexRuntimeError> {
        let est = ev
            .rule
            .len()
            .saturating_add(ev.detail.len())
            .saturating_add(ev.captures.len().saturating_mul(48))
            .saturating_add(96);
        self.charge_alloc(est)?;
        self.trace.push(ev);
        Ok(())
    }

    #[inline]
    fn mark(&self) -> Mark {
        Mark {
            cap_len: self.cap_trail.len(),
            pos_len: self.pos_trail.len(),
            child_len: self.child_trail.len(),
            cap_start_override: self.cap_start_override,
            cap_end_override: self.cap_end_override,
        }
    }

    #[inline]
    fn rewind(&mut self, m: Mark) {
        self.cap_trail.truncate(m.cap_len);
        self.pos_trail.truncate(m.pos_len);
        self.child_trail.truncate(m.child_len);
        self.cap_start_override = m.cap_start_override;
        self.cap_end_override = m.cap_end_override;
    }

    #[inline]
    fn effective_match_bounds(&self, start: usize, end: usize) -> (usize, usize) {
        let s = self.cap_start_override.unwrap_or(start).clamp(start, end);
        let e = self.cap_end_override.unwrap_or(end).clamp(s, end);
        (s, e)
    }

    /// Evaluates a zero-width lookbehind `<?after body>` / `<!after body>` at `pos`
    /// by checking whether `body` matches any suffix of `&self.input[..pos]`.
    fn match_lookbehind(
        &mut self,
        body: &RxNode,
        pos: usize,
        depth: usize,
    ) -> Result<bool, RegexRuntimeError> {
        let prefix = &self.input[..pos];
        let mut rem_alloc = self.alloc_budget.saturating_sub(self.alloc_used);
        let max_depth = self.max_depth.saturating_sub(depth).max(1);
        // Fast path for a literal lookbehind when case-sensitive: check exact suffix.
        if !self.flags.ignore_case {
            if let RxNode::Literal(lit) = body {
                self.tick()?;
                return Ok(prefix.ends_with(lit.as_str()));
            }
        }
        // Scan backwards over UTF-8 char boundaries from `pos` down to `0` so
        // nearby matches succeed in O(suffix_len) without scanning the whole prefix.
        let mut starts = Vec::new();
        starts.push(pos);
        for (idx, _) in prefix.char_indices().rev() {
            starts.push(idx);
        }
        for start in starts {
            self.tick()?;
            let mut sub = Matcher::new(
                prefix,
                self.grammar,
                self.flags,
                self.step_budget,
                max_depth,
                rem_alloc,
                false,
                &self.current_rule,
            );
            sub.param_stack = self.param_stack.clone();
            sub.suppress_failures = 1;
            let sig = sub.match_with_k(body, start, 0, &mut |_, end| {
                if end == pos {
                    Ok(MatchSignal::Matched(end))
                } else {
                    Ok(MatchSignal::Fail)
                }
            })?;
            rem_alloc = rem_alloc.saturating_sub(sub.alloc_used);
            if matches!(sig, MatchSignal::Matched(e) if e == pos) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Collects all `<current_rule>:sym<...>` candidate rule names in the grammar.
    fn proto_candidates(&self) -> Vec<String> {
        let prefix = format!("{}:sym<", self.current_rule);
        self.grammar
            .keys()
            .filter(|k| k.starts_with(&prefix) && k.ends_with('>'))
            .cloned()
            .collect()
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

    fn record_committed_cand(&mut self, pos: usize, rule: String, expected: Vec<String>) {
        if self.suppress_failures > 0 {
            return;
        }
        let cand = (pos, rule, expected);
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
            RxNode::Literal(lit) => match self.match_literal(lit, pos)? {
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
                match self.match_literal(&lit, pos)? {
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
            RxNode::LogicalNewline => {
                let rest = &self.input[pos..];
                if rest.starts_with("\r\n") {
                    Ok(MatchSignal::Matched(pos + 2))
                } else if let Some(ch) = rest.chars().next() {
                    if BuiltinClass::VSpace.matches_char(ch, false, self.flags.ascii) {
                        Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                    } else {
                        self.note_failure(pos, node);
                        Ok(MatchSignal::Fail)
                    }
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::NotNewline => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if !BuiltinClass::VSpace.matches_char(ch, false, self.flags.ascii) {
                    Ok(MatchSignal::Matched(pos + ch.len_utf8()))
                } else {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::CaptureStart => {
                self.cap_start_override = Some(pos);
                Ok(MatchSignal::Matched(pos))
            }
            RxNode::CaptureEnd => {
                self.cap_end_override = Some(pos);
                Ok(MatchSignal::Matched(pos))
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                self.flags = *flags;
                let res = self.match_node(body, pos, depth);
                self.flags = prev;
                res
            }
            RxNode::Lookbehind { positive, body } => {
                let matched = self.match_lookbehind(body, pos, depth)?;
                if matched == *positive {
                    Ok(MatchSignal::Matched(pos))
                } else {
                    Ok(MatchSignal::Fail)
                }
            }
            RxNode::ProtoDispatch => {
                self.match_with_k(node, pos, depth, &mut |_, end| {
                    Ok(MatchSignal::Matched(end))
                })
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
            RxNode::CharBuiltin(cls) => match self.match_builtin(*cls, pos)? {
                Some(end) => Ok(MatchSignal::Matched(end)),
                None => {
                    self.note_failure(pos, node);
                    Ok(MatchSignal::Fail)
                }
            },
            RxNode::NegBuiltin(cls) => {
                let rest = &self.input[pos..];
                let Some(ch) = rest.chars().next() else {
                    self.note_failure(pos, node);
                    return Ok(MatchSignal::Fail);
                };
                if !cls.matches_char(ch, self.flags.ignore_case, self.flags.ascii) {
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
                let saved_committed = self.committed_fail.clone();
                if !*positive {
                    self.suppress_failures += 1;
                }
                let res = self.match_node(body, pos, depth);
                if !*positive {
                    self.suppress_failures -= 1;
                }
                self.rewind(m);
                self.committed_fail = saved_committed;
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
                body_backtracks,
                sep_backtracks,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                *body_backtracks,
                *sep_backtracks,
                pos,
                depth,
                &mut |_, end| Ok(MatchSignal::Matched(end)),
            ),
            RxNode::PosCapture(inner) => {
                let m = self.mark();
                match self.match_node(inner, pos, depth)? {
                    MatchSignal::Matched(end) => {
                        self.push_pos(pos, end)?;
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
                        for child in &mut self.child_trail[m.child_len..] {
                            if child.alias.is_none() {
                                child.alias = Some(name.clone());
                            }
                        }
                        self.push_cap(name.clone(), pos, end)?;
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
            self.push_trace(TraceEvent {
                kind: "enter",
                rule: rule_name.to_string(),
                depth: depth + 1,
                offset: pos,
                end: pos,
                detail: prog.source.clone(),
                captures: BTreeMap::new(),
            })?;
        }

        let sub_mark = self.mark();
        let prev_flags = self.flags;
        let prev_cap_start = self.cap_start_override.take();
        let prev_cap_end = self.cap_end_override.take();
        let prev_rule = core::mem::replace(&mut self.current_rule, rule_name.to_string());
        let outer_furthest_pos = self.furthest_pos;
        let outer_furthest_rule = core::mem::take(&mut self.furthest_rule);
        let outer_furthest_expected = core::mem::take(&mut self.furthest_expected);
        let saved_committed = if zero_width {
            Some(self.committed_fail.clone())
        } else {
            None
        };
        self.furthest_pos = pos;
        self.furthest_rule = rule_name.to_string();
        self.flags = prog.flags;
        // Always push a parameter frame (even empty) so `$0` is strictly lexically scoped.
        self.param_stack.push(eval_args);
        if negated {
            self.suppress_failures += 1;
        }

        let sub_res = self.match_node(&prog.root, pos, depth + 1);
        let sub_cap_start = self.cap_start_override;
        let sub_cap_end = self.cap_end_override;

        if negated {
            self.suppress_failures -= 1;
        }
        self.param_stack.pop();
        self.flags = prev_flags;
        self.cap_start_override = prev_cap_start;
        self.cap_end_override = prev_cap_end;
        self.current_rule = prev_rule;

        let sub_furthest_pos = self.furthest_pos;
        let sub_furthest_rule = core::mem::replace(&mut self.furthest_rule, outer_furthest_rule);
        let sub_furthest_expected =
            core::mem::replace(&mut self.furthest_expected, outer_furthest_expected);
        self.furthest_pos = outer_furthest_pos;
        if let Some(prev_cf) = saved_committed {
            self.committed_fail = prev_cf;
        }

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
                    if self.furthest_expected.is_empty() && !sub_furthest_rule.is_empty() {
                        self.furthest_rule = sub_furthest_rule.clone();
                    }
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
                let node_start = sub_cap_start.unwrap_or(pos).clamp(pos, end);
                let node_end = sub_cap_end.unwrap_or(end).clamp(node_start, end);
                let mut sub_caps = BTreeMap::new();
                let mut sub_caps_all: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
                for (k, s, e) in self.cap_trail.drain(sub_mark.cap_len..) {
                    sub_caps_all.entry(k.clone()).or_default().push((s, e));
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
                    self.push_trace(TraceEvent {
                        kind: "match",
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: node_start,
                        end: node_end,
                        detail: self.input[node_start..node_end].to_string(),
                        captures: mat_caps,
                    })?;
                }
                self.push_cap(rule_name.to_string(), node_start, node_end)?;
                self.push_child(SpanNode {
                    rule: rule_name.to_string(),
                    alias: None,
                    start: node_start,
                    end: node_end,
                    captures: sub_caps,
                    captures_all: sub_caps_all,
                    children: sub_children,
                })?;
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
                    self.push_trace(TraceEvent {
                        kind: "fail",
                        rule: rule_name.to_string(),
                        depth: depth + 1,
                        offset: pos,
                        end: sub_furthest_pos.max(pos),
                        detail,
                        captures: BTreeMap::new(),
                    })?;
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
        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
        }
        self.cps_depth += 1;
        let res = self.match_with_k_inner(node, pos, depth, k);
        self.cps_depth -= 1;
        res
    }

    fn match_with_k_inner(
        &mut self,
        node: &RxNode,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        match node {
            RxNode::Seq(items) => self.match_seq_with_k(items, 0, pos, depth, k),
            RxNode::PosCapture(inner) => {
                let start = pos;
                let m = self.mark();
                let res = self.match_with_k(inner, pos, depth, &mut |eng, mid| {
                    let cap_mark = eng.mark();
                    eng.push_pos(start, mid)?;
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
                    let mut tagged_indices = Vec::new();
                    for (idx, child) in eng.child_trail[m.child_len..].iter_mut().enumerate() {
                        if child.alias.is_none() {
                            child.alias = Some(name.clone());
                            tagged_indices.push(m.child_len + idx);
                        }
                    }
                    eng.push_cap(name.clone(), start, mid)?;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.rewind(cap_mark);
                        for idx in tagged_indices {
                            if let Some(child) = eng.child_trail.get_mut(idx) {
                                child.alias = None;
                            }
                        }
                    }
                    Ok(r)
                })?;
                if !matches!(res, MatchSignal::Matched(_)) {
                    self.rewind(m);
                }
                Ok(res)
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                let new_flags = *flags;
                self.flags = new_flags;
                let res = self.match_with_k(body, pos, depth, &mut |eng, mid| {
                    eng.flags = prev;
                    let r = k(eng, mid)?;
                    if !matches!(r, MatchSignal::Matched(_)) {
                        eng.flags = new_flags;
                    }
                    Ok(r)
                });
                self.flags = prev;
                res
            }
            RxNode::ProtoDispatch => {
                let cands = self.proto_candidates();
                if cands.is_empty() {
                    return Ok(MatchSignal::Fail);
                }
                let prev_trace = self.record_trace;
                let saved_furthest_pos = self.furthest_pos;
                let saved_furthest_rule = self.furthest_rule.clone();
                let saved_furthest_expected = self.furthest_expected.clone();
                let saved_committed = self.committed_fail.clone();
                self.record_trace = false;

                let mut ranked: Vec<(usize, usize, usize)> = Vec::with_capacity(cands.len());
                let probe_res: Result<(), RegexRuntimeError> = (|| {
                    for (ci, cname) in cands.iter().enumerate() {
                        let Some(prog) = self.grammar.get(cname).cloned() else {
                            continue;
                        };
                        let pm = self.mark();
                        let prev_flags = self.flags;
                        let prev_rule =
                            core::mem::replace(&mut self.current_rule, cname.clone());
                        self.flags = prog.flags;
                        self.param_stack.push(Vec::new());
                        let probed = self.probe_declarative_prefix(
                            &prog.root,
                            pos,
                            depth + 1,
                            LtmScore::zero(),
                        );
                        self.param_stack.pop();
                        self.flags = prev_flags;
                        self.current_rule = prev_rule;
                        self.rewind(pm);
                        if let Some((_, score)) = probed? {
                            ranked.push((score.decl_len, score.lit_prefix, ci));
                        }
                    }
                    Ok(())
                })();
                self.record_trace = prev_trace;
                probe_res?;

                if ranked.is_empty() {
                    self.committed_fail = saved_committed;
                    return Ok(MatchSignal::Fail);
                }
                self.furthest_pos = saved_furthest_pos;
                self.furthest_rule = saved_furthest_rule;
                self.furthest_expected = saved_furthest_expected;
                self.committed_fail = saved_committed.clone();

                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                let m = self.mark();
                for &(_, _, ci) in &ranked {
                    let cname = &cands[ci];
                    let sig = self.match_subrule(cname, false, false, false, &[], pos, depth)?;
                    match sig {
                        MatchSignal::Matched(mid) => {
                            let r = k(self, mid)?;
                            if matches!(r, MatchSignal::Matched(_)) {
                                return Ok(r);
                            }
                            self.rewind(m);
                            if self.flags.ratchet {
                                return Ok(MatchSignal::Fail);
                            }
                        }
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
                        }
                    }
                }
                Ok(MatchSignal::Fail)
            }
            RxNode::AltOrdered(branches) => {
                let m = self.mark();
                let saved_committed = self.committed_fail.clone();
                for b in branches {
                    let mut body_matched = false;
                    let sig = self.match_with_k(b, pos, depth, &mut |eng, mid| {
                        body_matched = true;
                        // Branch body succeeded; any earlier abandoned inner cut is superseded.
                        if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                            eng.committed_fail = saved_committed.clone();
                        }
                        k(eng, mid)
                    })?;
                    match sig {
                        MatchSignal::Matched(end) => return Ok(MatchSignal::Matched(end)),
                        MatchSignal::Fail => {
                            self.rewind(m);
                            if self.flags.ratchet && body_matched {
                                return Ok(MatchSignal::Fail);
                            }
                        }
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
                self.committed_fail = saved_committed.clone();

                ranked.sort_by(|a, b| {
                    b.0.cmp(&a.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| a.2.cmp(&b.2))
                });

                if self.record_trace && ranked.len() > 1 {
                    let (w_decl, w_lit, w_idx) = ranked[0];
                    let caps = self.current_trace_captures();
                    self.push_trace(TraceEvent {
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
                    })?;
                }

                let m = self.mark();
                for (rank_pos, &(_, _, bi)) in ranked.iter().enumerate() {
                    if rank_pos > 0 && self.record_trace {
                        let caps = self.current_trace_captures();
                        self.push_trace(TraceEvent {
                            kind: "backtrack",
                            rule: "<ltm>".to_string(),
                            depth,
                            offset: pos,
                            end: pos,
                            detail: format!("try branch #{}", bi),
                            captures: caps,
                        })?;
                    }
                    let mut body_matched = false;
                    let sig = self.match_with_k(&branches[bi], pos, depth, &mut |eng, mid| {
                        body_matched = true;
                        if eng.committed_fail.as_ref().is_some_and(|(p, _, _)| *p < mid) {
                            eng.committed_fail = saved_committed.clone();
                        }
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
                body_backtracks,
                sep_backtracks,
            } => self.match_quant_with_k(
                body,
                *min,
                *max,
                *mode,
                sep.as_deref(),
                *trailing_sep,
                *body_backtracks,
                *sep_backtracks,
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
            RxNode::Empty | RxNode::CaptureStart | RxNode::CaptureEnd => Ok(Some((pos, score))),
            RxNode::Commit | RxNode::CommitRule => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    ..score
                },
            ))),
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
                let saved_committed = self.committed_fail.clone();
                self.suppress_failures += 1;
                let res = self.match_node(body, pos, depth);
                self.suppress_failures -= 1;
                self.rewind(m);
                self.committed_fail = saved_committed;
                let matched = matches!(res?, MatchSignal::Matched(_));
                if matched == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::Lookbehind { positive, body } => {
                let matched = self.match_lookbehind(body, pos, depth)?;
                if matched == *positive {
                    Ok(Some((pos, score)))
                } else {
                    Ok(None)
                }
            }
            RxNode::WithFlags { flags, body } => {
                let prev = self.flags;
                self.flags = *flags;
                let res = self.probe_declarative_prefix(body, pos, depth, score);
                self.flags = prev;
                res
            }
            RxNode::ProtoDispatch => {
                let cands = self.proto_candidates();
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                for cname in &cands {
                    let Some(prog) = self.grammar.get(cname).cloned() else {
                        continue;
                    };
                    let prev_flags = self.flags;
                    let prev_rule =
                        core::mem::replace(&mut self.current_rule, cname.clone());
                    self.flags = prog.flags;
                    self.param_stack.push(Vec::new());
                    let cand = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                    self.param_stack.pop();
                    self.flags = prev_flags;
                    self.current_rule = prev_rule;
                    if let Some(c) = cand? {
                        match_count += 1;
                        if best.is_none_or(|(_, cur)| c.1.key() > cur.key()) {
                            best = Some(c);
                        }
                    }
                }
                if match_count > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
                Ok(best)
            }
            RxNode::Literal(lit) => match self.match_literal(lit, pos)? {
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
                match self.match_literal(&lit, pos)? {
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
                self.param_stack.push(Vec::new());
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                self.param_stack.pop();
                self.flags = prev_flags;
                res
            }
            RxNode::AnyChar
            | RxNode::LogicalNewline
            | RxNode::NotNewline
            | RxNode::Builtin(_)
            | RxNode::CharBuiltin(_)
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
                                terminated: score.terminated,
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
            RxNode::AltOrdered(branches) => {
                // Raku S05: `||` is procedural (first matching branch wins and
                // terminates the declarative prefix so outer `Seq` probing never
                // over-scores later branches or drops backtracking alternatives).
                for b in branches {
                    if let Some((end, mut cand)) =
                        self.probe_declarative_prefix(b, pos, depth, score)?
                    {
                        cand.terminated = true;
                        return Ok(Some((end, cand)));
                    }
                }
                Ok(None)
            }
            RxNode::AltLongest(branches) => {
                let mut best: Option<(usize, LtmScore)> = None;
                let mut match_count = 0usize;
                for b in branches {
                    if let Some(cand) = self.probe_declarative_prefix(b, pos, depth, score)? {
                        match_count += 1;
                        let better = match best {
                            None => true,
                            Some((_, cur)) => cand.1.key() > cur.key(),
                        };
                        if better {
                            best = Some(cand);
                        }
                    }
                }
                // If multiple branches matched (potential backtracking across
                // alternatives for an outer `Seq`), terminate declarative probing
                // here so an outer item never drops a valid shorter alternative.
                if match_count > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
                Ok(best)
            }
            RxNode::Quant {
                mode: QuantMode::Lazy,
                ..
            } => Ok(Some((
                pos,
                LtmScore {
                    terminated: true,
                    ..score
                },
            ))),
            RxNode::Quant {
                body,
                min,
                max,
                mode,
                sep,
                trailing_sep,
                body_backtracks,
                sep_backtracks,
            } => {
                let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                    && sep.is_none()
                    && *max == Some(*min);
                let mut best: Option<(usize, LtmScore)> = None;
                let mut yields = 0usize;
                let m = self.mark();
                let _ = self.match_quant_with_k(
                    body,
                    *min,
                    *max,
                    *mode,
                    sep.as_deref(),
                    *trailing_sep,
                    *body_backtracks,
                    *sep_backtracks,
                    pos,
                    depth,
                    &mut |_, mid| {
                        yields += 1;
                        let consumed = mid - pos;
                        let cand_score = LtmScore {
                            decl_len: score.decl_len + consumed,
                            lit_prefix: if score.still_lit && is_fixed_lit {
                                score.lit_prefix + consumed
                            } else {
                                score.lit_prefix
                            },
                            still_lit: score.still_lit && is_fixed_lit,
                            terminated: score.terminated,
                        };
                        if best.is_none_or(|(_, cur)| cand_score.key() > cur.key()) {
                            best = Some((mid, cand_score));
                        }
                        Ok(MatchSignal::Fail)
                    },
                )?;
                self.rewind(m);
                if yields > 1 {
                    if let Some((end, mut s)) = best {
                        s.terminated = true;
                        return Ok(Some((end, s)));
                    }
                }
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
                                        terminated: score.terminated,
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
                let prev_rule = core::mem::replace(&mut self.current_rule, name.clone());
                self.flags = prog.flags;
                self.param_stack.push(eval_args);
                let res = self.probe_declarative_prefix(&prog.root, pos, depth + 1, score);
                self.param_stack.pop();
                self.flags = prev_flags;
                self.current_rule = prev_rule;
                res
            }
        }
    }

    fn probe_seq_declarative(
        &mut self,
        items: &[RxNode],
        start_idx: usize,
        start_pos: usize,
        depth: usize,
        start_score: LtmScore,
    ) -> Result<Option<(usize, LtmScore)>, RegexRuntimeError> {
        let mut idx = start_idx;
        let mut pos = start_pos;
        let mut score = start_score;
        while idx < items.len() {
            if score.terminated {
                return Ok(Some((pos, score)));
            }
            match &items[idx] {
                // Raku S05: cut/commit (`::` / `:::`) and frugal/lazy quantifiers end the declarative prefix.
                RxNode::Commit | RxNode::CommitRule => {
                    score.terminated = true;
                    return Ok(Some((pos, score)));
                }
                RxNode::Quant {
                    mode: QuantMode::Lazy,
                    ..
                } => {
                    score.terminated = true;
                    return Ok(Some((pos, score)));
                }
                RxNode::Quant {
                    body,
                    min,
                    max,
                    mode,
                    sep,
                    trailing_sep,
                    body_backtracks,
                    sep_backtracks,
                } => {
                    if self.cps_depth >= MAX_CPS_DEPTH {
                        return Err(RegexRuntimeError::MaxDepthExceeded);
                    }
                    let is_fixed_lit = matches!(body.as_ref(), RxNode::Literal(_))
                        && sep.is_none()
                        && *max == Some(*min);
                    let mut best: Option<(usize, LtmScore)> = None;
                    let m = self.mark();
                    self.cps_depth += 1;
                    let quant_res = self.match_quant_with_k(
                        body,
                        *min,
                        *max,
                        *mode,
                        sep.as_deref(),
                        *trailing_sep,
                        *body_backtracks,
                        *sep_backtracks,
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
                                terminated: score.terminated,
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
                    );
                    self.cps_depth -= 1;
                    let _ = quant_res?;
                    self.rewind(m);
                    return Ok(best);
                }
                other => {
                    let Some((mid_pos, mid_score)) =
                        self.probe_declarative_prefix(other, pos, depth, score)?
                    else {
                        return Ok(None);
                    };
                    pos = mid_pos;
                    score = mid_score;
                    idx += 1;
                }
            }
        }
        Ok(Some((pos, score)))
    }

    fn match_seq_with_k(
        &mut self,
        items: &[RxNode],
        start_idx: usize,
        start_pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Iterate linearly over deterministic items AND `::`/`:::` cuts with O(1)
        // Rust stack so arbitrarily long flat `Seq`s never stack-overflow.
        let mut idx = start_idx;
        let mut pos = start_pos;
        let prefix_mark = self.mark();
        // Stack of active cuts: (is_rule_cut, cut_pos, saved_pos, saved_rule, saved_expected).
        // Empty Vec allocates nothing on the hot path.
        let mut commits: Vec<(bool, usize, usize, String, Vec<String>)> = Vec::new();
        let mut sig = MatchSignal::Matched(pos);
        let mut finished_loop = true;

        while idx < items.len() {
            match &items[idx] {
                RxNode::Commit | RxNode::CommitRule => {
                    self.tick()?;
                    let is_rule_cut = matches!(items[idx], RxNode::CommitRule);
                    if let Some(last) = commits.last_mut() {
                        if last.1 == pos {
                            // Consecutive cuts at the exact same position collapse cleanly
                            // (rule cut dominates alt cut) without growing `commits`.
                            last.0 |= is_rule_cut;
                            idx += 1;
                            continue;
                        }
                    }
                    self.charge_alloc(64)?;
                    let saved_pos = self.furthest_pos;
                    let saved_rule = core::mem::take(&mut self.furthest_rule);
                    let saved_expected = core::mem::take(&mut self.furthest_expected);
                    commits.push((is_rule_cut, pos, saved_pos, saved_rule, saved_expected));
                    self.furthest_pos = pos;
                    self.furthest_rule = self.current_rule.clone();
                    idx += 1;
                }
                item if !node_has_internal_backtracking(item) => {
                    match self.match_node(item, pos, depth)? {
                        MatchSignal::Matched(next_pos) => {
                            pos = next_pos;
                            idx += 1;
                        }
                        other => {
                            sig = other;
                            finished_loop = false;
                            break;
                        }
                    }
                }
                item => {
                    sig = self.match_with_k(item, pos, depth, &mut |eng, mid| {
                        eng.match_seq_with_k(items, idx + 1, mid, depth, k)
                    })?;
                    finished_loop = false;
                    break;
                }
            }
        }

        if finished_loop {
            sig = k(self, pos)?;
        }

        while let Some((is_rule_cut, _cut_pos, saved_pos, saved_rule, saved_expected)) = commits.pop() {
            let post_pos = self.furthest_pos;
            let post_rule = core::mem::replace(&mut self.furthest_rule, saved_rule);
            let post_expected = core::mem::replace(&mut self.furthest_expected, saved_expected);
            self.furthest_pos = saved_pos;
            if post_pos > self.furthest_pos && !post_expected.is_empty() {
                self.furthest_pos = post_pos;
                self.furthest_rule = post_rule.clone();
                self.furthest_expected = post_expected.clone();
            } else if !is_rule_cut && post_pos == self.furthest_pos {
                for item in &post_expected {
                    if self.furthest_expected.len() < 12 && !self.furthest_expected.contains(item) {
                        self.furthest_expected.push(item.clone());
                    }
                }
            }
            if is_rule_cut {
                if matches!(sig, MatchSignal::Fail | MatchSignal::CutAlt) {
                    self.record_committed_cand(post_pos, post_rule, post_expected);
                    sig = MatchSignal::CutRule;
                }
            } else if matches!(sig, MatchSignal::Fail) {
                self.record_committed_cand(post_pos, post_rule, post_expected);
                sig = MatchSignal::CutAlt;
            }
        }

        if !matches!(sig, MatchSignal::Matched(_)) {
            self.rewind(prefix_mark);
        }
        Ok(sig)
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
        body_backtracks: bool,
        sep_backtracks: bool,
        pos: usize,
        depth: usize,
        k: &mut dyn FnMut(&mut Self, usize) -> Result<MatchSignal, RegexRuntimeError>,
    ) -> Result<MatchSignal, RegexRuntimeError> {
        // Ultra-fast iterative Ratchet path: zero `Vec`, O(1) `Mark` rewind, O(N) time, O(1) stack.
        if mode == QuantMode::Ratchet {
            let mut cur_pos = pos;
            let mut count = 0usize;
            loop {
                if max.is_some_and(|m| count >= m) {
                    break;
                }
                let iter_mark = self.mark();
                let step_pos = if count > 0 {
                    if let Some(sep_node) = sep {
                        match self.match_node(sep_node, cur_pos, depth)? {
                            MatchSignal::Matched(after_sep) => after_sep,
                            MatchSignal::Fail => {
                                self.rewind(iter_mark);
                                break;
                            }
                            cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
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
                        cur_pos = next_pos;
                        if !progressed && count >= min {
                            break;
                        }
                    }
                    MatchSignal::Fail => {
                        self.rewind(iter_mark);
                        break;
                    }
                    cut @ (MatchSignal::CutAlt | MatchSignal::CutRule) => {
                        self.rewind(iter_mark);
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
        // backtrack internally (precomputed at compile time; zero AST walking).
        if !body_backtracks && !sep_backtracks {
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

            // Greedy iterative loop recording O(1) 24-byte `Mark` checkpoints (bounded by alloc_budget).
            let mut checkpoints: Vec<(usize, Mark)> = vec![(pos, self.mark())];
            self.charge_alloc(core::mem::size_of::<(usize, Mark)>())?;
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
                        self.charge_alloc(core::mem::size_of::<(usize, Mark)>())?;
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
                    self.push_trace(TraceEvent {
                        kind: "backtrack",
                        rule: "<quant>".to_string(),
                        depth,
                        offset: cp_pos,
                        end: cp_pos,
                        detail: format!("count={}", idx),
                        captures: caps,
                    })?;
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
        if max.is_some_and(|m| count >= m) {
            return Ok(MatchSignal::Fail);
        }
        if self.cps_depth >= MAX_CPS_DEPTH {
            return Err(RegexRuntimeError::MaxDepthExceeded);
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
        if max.is_none_or(|m| count < m) {
            if self.cps_depth >= MAX_CPS_DEPTH {
                return Err(RegexRuntimeError::MaxDepthExceeded);
            }
            let prev_pos = pos;
            let m = self.mark();
            let mut body_succeeded = false;
            let extended = if count > 0 {
                if let Some(sep_node) = sep {
                    self.match_with_k(sep_node, pos, depth, &mut |eng, after_sep| {
                        eng.match_with_k(body, after_sep, depth, &mut |eng2, next| {
                            body_succeeded = true;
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
                        body_succeeded = true;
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
                    body_succeeded = true;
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
                MatchSignal::CutRule => {
                    self.rewind(m);
                    return Ok(MatchSignal::CutRule);
                }
                MatchSignal::CutAlt => {
                    self.rewind(m);
                    if !body_succeeded {
                        return Ok(MatchSignal::CutAlt);
                    }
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
    fn match_literal(&mut self, lit: &str, pos: usize) -> Result<Option<usize>, RegexRuntimeError> {
        let rest = &self.input[pos..];
        if !self.flags.ignore_case {
            if rest.len() < lit.len() {
                return Ok(None);
            }
            let rb = rest.as_bytes();
            let lb = lit.as_bytes();
            let mut i = 0usize;
            while i < lb.len() {
                let end = (i + 64).min(lb.len());
                if i > 0 {
                    self.tick()?;
                }
                if rb[i..end] != lb[i..end] {
                    return Ok(None);
                }
                i = end;
            }
            Ok(Some(pos + lit.len()))
        } else if self.flags.ascii {
            let mut r_chars = rest.chars();
            let mut consumed = 0usize;
            let mut checked = 0usize;
            for lc in lit.chars() {
                checked += 1;
                if checked & 63 == 0 {
                    self.tick()?;
                }
                let Some(rc) = r_chars.next() else {
                    return Ok(None);
                };
                if !eq_char(rc, lc, true, true) {
                    return Ok(None);
                }
                consumed += rc.len_utf8();
            }
            Ok(Some(pos + consumed))
        } else {
            // Full Unicode multi-scalar case folding (`ß` <-> `ss`, `ﬁ` <-> `fi`, etc.).
            let mut folded_lit = String::with_capacity(lit.len());
            for lc in lit.chars() {
                push_unicode_casefold(lc, &mut folded_lit);
            }
            let target = folded_lit.as_str();
            if target.is_empty() {
                return Ok(Some(pos));
            }
            let mut matched = 0usize;
            let mut consumed = 0usize;
            let mut checked = 0usize;
            let mut ch_buf = String::with_capacity(8);
            for rc in rest.chars() {
                checked += 1;
                if checked & 63 == 0 {
                    self.tick()?;
                }
                ch_buf.clear();
                push_unicode_casefold(rc, &mut ch_buf);
                let rem = &target[matched..];
                if !rem.starts_with(ch_buf.as_str()) {
                    return Ok(None);
                }
                matched += ch_buf.len();
                consumed += rc.len_utf8();
                if matched == target.len() {
                    return Ok(Some(pos + consumed));
                }
            }
            Ok(None)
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
            Anchor::NonWordBoundary => {
                let before = self.input[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self.input[pos..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before == after
            }
            Anchor::LeftWordBoundary => {
                let before = self.input[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self.input[pos..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                !before && after
            }
            Anchor::RightWordBoundary => {
                let before = self.input[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                let after = self.input[pos..]
                    .chars()
                    .next()
                    .is_some_and(|c| is_word_char(c, self.flags.ascii));
                before && !after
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
                if other.matches_char(ch, self.flags.ignore_case, ascii) {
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

        // Left-recursion check catches `ws: rx:rule{ 'a'? 'b' }` nullable-prefix self-cycle statically,
        // while allowing `ws: rx:rule{ 'a' 'b' }` which consumes `'a'` before `<ws>`.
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
