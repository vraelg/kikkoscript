use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    sync::Arc,
    vec::Vec,
};
use core::{
    fmt,
    hash::{Hash, Hasher},
};

use super::{
    compiled::FirstSet,
    unicode::{eq_char, is_unicode_blank, is_unicode_decimal_digit, is_unicode_punct},
    vm::BytecodeModule,
};
use crate::error::RegexCompileError;

/// Adverbs controlling matching behavior (`:i`, `:r`, `:s`, `:a`, `:token`, `:rule`).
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
    /// Applies a single Raku regex adverb (`:i`, `:!i`, `:r`, `:!r`, `:s`, `:!s`,
    /// `:a`, `:!a`, `:ascii`, `:!ascii`, `:ignorecase`, `:!ignorecase`, `:ratchet`,
    /// `:!ratchet`, `:sigspace`, `:!sigspace`, `:token`, `:!token`, `:rule`,
    /// `:!rule`) to `self`.
    pub fn apply_adverb(&mut self, name: &str, negated: bool) -> Result<(), RegexCompileError> {
        match name {
            "i" | "ignorecase" => self.ignore_case = !negated,
            "r" | "ratchet" | "token" => self.ratchet = !negated,
            "s" | "sigspace" => self.sigspace = !negated,
            "a" | "ascii" => self.ascii = !negated,
            "rule" => {
                self.ratchet = !negated;
                self.sigspace = !negated;
            }
            other => {
                return Err(RegexCompileError::new(format!(
                    "Unknown regex adverb `:{}{}` (expected `:i`, `:!i`, `:r`, `:!r`, `:s`, `:!s`, `:a`, `:!a`, `:ascii`, `:!ascii`, `:ignorecase`, `:!ignorecase`, `:ratchet`, `:!ratchet`, `:sigspace`, `:!sigspace`, `:token`, `:!token`, `:rule`, or `:!rule`)",
                    if negated { "!" } else { "" },
                    other
                )));
            }
        }
        Ok(())
    }

    pub fn parse_adverbs(adverbs: &str) -> Result<Self, RegexCompileError> {
        let mut flags = RegexFlags::default();
        let bytes = adverbs.as_bytes();
        let mut pos = 0usize;
        while pos < bytes.len() {
            pos = super::parser::skip_ws_and_comments_from(adverbs, pos);
            if pos >= bytes.len() {
                break;
            }
            if bytes[pos] != b':' {
                return Err(RegexCompileError::new(format!(
                    "Expected `:` before regex adverb in `{}`",
                    adverbs
                )));
            }
            pos += 1;
            let negated = if pos < bytes.len() && bytes[pos] == b'!' {
                pos += 1;
                true
            } else {
                false
            };
            let start = pos;
            while pos < bytes.len()
                && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_')
            {
                pos += 1;
            }
            if pos == start {
                return Err(RegexCompileError::new(if negated {
                    "Expected regex adverb name after `:!`".to_string()
                } else {
                    "Expected regex adverb name after `:`".to_string()
                }));
            }
            flags.apply_adverb(&adverbs[start..pos], negated)?;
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

const _: () = {
    const fn variant_index(cls: BuiltinClass) -> usize {
        let idx = match cls {
            BuiltinClass::Alpha => 0,
            BuiltinClass::Digit => 1,
            BuiltinClass::Alnum => 2,
            BuiltinClass::XDigit => 3,
            BuiltinClass::Space => 4,
            BuiltinClass::HSpace => 5,
            BuiltinClass::VSpace => 6,
            BuiltinClass::Blank => 7,
            BuiltinClass::Upper => 8,
            BuiltinClass::Lower => 9,
            BuiltinClass::Word => 10,
            BuiltinClass::Print => 11,
            BuiltinClass::Graph => 12,
            BuiltinClass::Punct => 13,
            BuiltinClass::Cntrl => 14,
            BuiltinClass::Ws => 15,
            BuiltinClass::Ident => 16,
        };
        assert!(idx < BuiltinClass::ALL.len());
        assert!((BuiltinClass::ALL[idx] as u32) == (cls as u32));
        idx
    }
    let len = BuiltinClass::ALL.len();
    assert!(len > 0 && len < 32);
    assert!(variant_index(BuiltinClass::Ident) + 1 == len);
    let mut seen = 0u32;
    let mut i = 0usize;
    while i < len {
        let cls = BuiltinClass::ALL[i];
        let disc = cls as u32;
        assert!(disc < 32);
        assert!(variant_index(cls) == i);
        assert!(disc as usize == i);
        let bit = 1u32 << disc;
        assert!((seen & bit) == 0);
        seen |= bit;
        i += 1;
    }
    assert!(seen == ((1u32 << len) - 1));
};

impl BuiltinClass {
    pub(crate) const ALL: [BuiltinClass; 17] = [
        BuiltinClass::Alpha,
        BuiltinClass::Digit,
        BuiltinClass::Alnum,
        BuiltinClass::XDigit,
        BuiltinClass::Space,
        BuiltinClass::HSpace,
        BuiltinClass::VSpace,
        BuiltinClass::Blank,
        BuiltinClass::Upper,
        BuiltinClass::Lower,
        BuiltinClass::Word,
        BuiltinClass::Print,
        BuiltinClass::Graph,
        BuiltinClass::Punct,
        BuiltinClass::Cntrl,
        BuiltinClass::Ws,
        BuiltinClass::Ident,
    ];

    pub(super) fn from_name(name: &str) -> Option<Self> {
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

    pub(super) fn is_single_char(self) -> bool {
        !matches!(self, BuiltinClass::Ws | BuiltinClass::Ident)
    }

    pub(super) fn matches_char(self, ch: char, ignore_case: bool, ascii: bool) -> bool {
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

/// Custom Raku character class `<[a..z _]>` or negated `<-[\n]>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CharSet {
    pub negated: bool,
    pub chars: Vec<char>,
    pub ranges: Vec<(char, char)>,
}

impl CharSet {
    /// Computes a 128-bit ASCII membership bitmask for fast single-instruction
    /// ASCII checks (for non-ASCII scalars, callers fall back to [`CharSet::matches`]).
    pub fn ascii_mask(&self, ignore_case: bool, ascii: bool) -> u128 {
        let mut mask = 0u128;
        for b in 0u8..128 {
            let hit = if ascii {
                self.matches(b as char, ignore_case, true)
            } else {
                self.matches_single_unicode(b as char, ignore_case)
            };
            if hit {
                mask |= 1u128 << b;
            }
        }
        mask
    }

    /// Canonical Unicode single-scalar match (honoring NFC singleton equivalence
    /// such as `U+212A` <-> `'K'`, `U+037E` <-> `';'`, `U+1FEF` <-> ``'`'``,
    /// `U+212B` <-> `'Å'`). Expects `ch` to already be in NFC when non-ASCII.
    pub(super) fn matches_single_unicode(&self, ch: char, ignore_case: bool) -> bool {
        let ch_nfc = crate::unicode::norm::canon_decomp_1(ch).unwrap_or(ch);
        let mut hit = self.chars.iter().any(|&c| {
            let c_nfc = crate::unicode::norm::canon_decomp_1(c).unwrap_or(c);
            if ignore_case {
                eq_char(ch_nfc, c_nfc, true, false)
            } else {
                ch_nfc == c_nfc
            }
        });
        if !hit {
            hit = self.ranges.iter().any(|&(lo, hi)| {
                let lo_nfc = crate::unicode::norm::canon_decomp_1(lo).unwrap_or(lo);
                let hi_nfc = crate::unicode::norm::canon_decomp_1(hi).unwrap_or(hi);
                if ignore_case {
                    let single_fold = super::unicode::FoldedChars::of(ch_nfc).as_single();
                    let single_lo = {
                        let mut it = ch_nfc.to_lowercase();
                        match (it.next(), it.next()) {
                            (Some(c), None) => Some(c),
                            _ => None,
                        }
                    };
                    let single_hi = {
                        let mut it = ch_nfc.to_uppercase();
                        match (it.next(), it.next()) {
                            (Some(c), None) => Some(c),
                            _ => None,
                        }
                    };
                    (ch_nfc >= lo_nfc && ch_nfc <= hi_nfc)
                        || single_fold.is_some_and(|c| c >= lo_nfc && c <= hi_nfc)
                        || single_lo.is_some_and(|c| c >= lo_nfc && c <= hi_nfc)
                        || single_hi.is_some_and(|c| c >= lo_nfc && c <= hi_nfc)
                } else {
                    ch_nfc >= lo_nfc && ch_nfc <= hi_nfc
                }
            });
        }
        if self.negated {
            !hit
        } else {
            hit
        }
    }

    /// Matches a single UAX #29 grapheme cluster (provided in NFC) against this
    /// character class in Raku S05 Unicode mode. Single-scalar NFC graphemes
    /// (including composed `"e\u{0301}"` -> `'é'` and Hangul NFD -> Hangul LV/LVT)
    /// match canonically; multi-scalar NFC graphemes only match negated classes.
    pub(super) fn matches_grapheme(&self, g_nfc: &str, ignore_case: bool) -> bool {
        let mut chars = g_nfc.chars();
        let Some(first) = chars.next() else {
            return false;
        };
        if chars.next().is_none() {
            self.matches_single_unicode(first, ignore_case)
        } else {
            self.negated
        }
    }

    pub(super) fn matches(&self, ch: char, ignore_case: bool, ascii: bool) -> bool {
        if !ignore_case {
            let mut hit = self.chars.contains(&ch);
            if !hit {
                hit = self.ranges.iter().any(|&(lo, hi)| ch >= lo && ch <= hi);
            }
            return if self.negated { !hit } else { hit };
        }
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
                        let single_fold = super::unicode::FoldedChars::of(ch).as_single();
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
                            || single_fold.is_some_and(|c| c >= lo && c <= hi)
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
    pub(super) fn matches(&self, ch: char, ignore_case: bool, ascii: bool) -> bool {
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

    /// Matches a single UAX #29 grapheme cluster (provided in NFC) in Raku S05
    /// Unicode mode: built-in Unicode classes inspect the cluster's base scalar,
    /// while explicit `<[...]>` sets test canonical single-scalar equality.
    pub(super) fn matches_grapheme(&self, g_nfc: &str, ignore_case: bool) -> bool {
        let Some(base) = g_nfc.chars().next() else {
            return false;
        };
        let mut acc = false;
        for (is_add, atom) in &self.terms {
            let hit = match atom {
                CharAtom::Builtin(cls) => cls.matches_char(base, ignore_case, false),
                CharAtom::Set(set) => set.matches_grapheme(g_nfc, ignore_case),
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

/// Argument passed to a parameterized grammar subrule (`<val('lambda')>` or `<hclose($delim)>`).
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
    /// Matches the literal string passed as named rule parameter `$name` (lowered to slot index).
    ParamRef(usize),
    /// Within-rule positional capture backreference (`$0`, `$1`, ...), matching
    /// the slice previously captured by positional capture group `N` in the active rule.
    Backref(usize),
    /// Within-rule named capture backreference (`$<name>`), matching the slice
    /// most recently captured by `$<name>=...` or non-silent `<name>` in the active rule.
    NamedBackref(String),
    /// Pure zero-width equality guard `<?eq($mode, 'val')>`, `<?eq($a, $b)>`, or `<!eq(...)>`.
    ParamEq {
        index: usize,
        rhs: RuleArg,
        positive: bool,
    },
    Seq(Vec<RxNode>),
    /// Strictly ordered alternation (`||`): first succeeding branch wins.
    AltOrdered(Vec<RxNode>),
    /// Raku S05 Longest-Token Matching alternation (`|`): ranks branches by
    /// declarative prefix length, then exact literal prefix specificity, then
    /// declaration order, with full CPS backtracking (or ratchet cut under `:r`).
    AltLongest(Vec<RxNode>),
    /// Raku S05 sequential conjunction (`&&`): evaluates branches strictly left
    /// to right, requiring every branch to match the exact same `[pos..end]` span
    /// (rightmost branch varies fastest during backtracking).
    ConjOrdered {
        branches: Vec<RxNode>,
        /// Precomputed at compile time (`pure_span_preds[i]` is `true` when
        /// `branches[i]` cannot emit captures, traces, goals, subrules, or cuts)
        /// so `match_conj_exact` never walks ASTs at runtime.
        pure_span_preds: Vec<bool>,
    },
    /// Raku S05 declarative / LTM conjunction (`&`): participates in outer LTM
    /// declarative prefix scoring and requires every branch to match the exact
    /// same `[pos..end]` span, selecting the tightest declarative driver and
    /// preserving left-to-right capture order.
    ConjLongest {
        branches: Vec<RxNode>,
        /// Precomputed per-branch span-predicate purity flags.
        pure_span_preds: Vec<bool>,
        /// Precomputed fallback driver index (first greedy branch, or `0` if
        /// none) used when all declarative prefixes are terminated.
        fallback_driver_idx: usize,
    },
    /// Raku S05 goal matching (`open ~ goal inner`): matches `open`, then
    /// `inner`, then `goal` (inserting `<ws>` around `inner` when `:sigspace`
    /// whitespace is present). When `open` and `inner` match but `goal` cannot
    /// match after backtracking, records a committed expected-closer diagnostic
    /// pointing back to `open`'s line/column (`FAILGOAL` semantics).
    Goal {
        open: Box<RxNode>,
        goal: Box<RxNode>,
        inner: Box<RxNode>,
        sigspace: bool,
        /// Precomputed at compile time so `match_seq_with_k` never walks ASTs.
        has_backtracking: bool,
    },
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
    /// Positional capture group `(...)` carrying its Raku S05 static slot index
    /// within the enclosing capture scope (0-based; resets across `|`/`||` branches
    /// and inside nested `(...)` scopes).
    PosCapture(u16, Box<RxNode>),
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

/// Cached eagerly compiled standalone bytecode module and its estimated byte footprint.
#[derive(Clone)]
pub(super) struct StandaloneCompiled {
    pub(super) module: BytecodeModule,
    pub(super) compiled_bytes: usize,
}

/// Compiler-internal declaration kind for a regex compiled from a `grammar`
/// rule body (`token`, `rule`, or `regex`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GrammarRuleKind {
    Token,
    Rule,
    Regex,
}

impl GrammarRuleKind {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Token => "token",
            Self::Rule => "rule",
            Self::Regex => "regex",
        }
    }
}

/// Immutable compiled Raku-style regular expression (`Data::Regex`).
#[derive(Clone)]
pub struct RegexProgram {
    pub(super) source: String,
    pub(super) flags: RegexFlags,
    /// Compiler-internal provenance recorded ONLY when compiled from a `grammar`
    /// rule body (`token|rule|regex name { ... }`): stores `(rule_kind, grammar_flags)`
    /// where `grammar_flags` is the enclosing grammar's `flags #{...}` (`ascii`,
    /// `ignore_case`) active before in-body modifiers. `None` for ad-hoc `/.../`
    /// regexes and `.kkb`-decoded bytecode regexes. Not part of runtime equality,
    /// hashing, debug/display formatting, or `.kkb` v2 wire format.
    pub(super) grammar_origin: Option<(GrammarRuleKind, RegexFlags)>,
    /// Optional `:sym<...>` / `:sym('...')` literal bound for `<sym>` inside `multi` grammar rules.
    pub(super) sym_literal: Option<String>,
    /// Declared named rule parameter list (without leading `$`, e.g., `["delim"]` for `token hclose($delim)`).
    pub(super) params: Vec<String>,
    /// Precomputed flag: `true` if `root` contains any `$0`, `$1`, ... capture backreference
    /// (enables positional capture recording even during `flat_spans` highlight scanning).
    pub(super) has_backrefs: bool,
    /// Precomputed flag: `true` if `root` contains any `$<name>` named capture backreference
    /// (enables named capture recording even during `flat_spans` highlight scanning).
    pub(super) has_named_backrefs: bool,
    /// Precomputed bitmask of non-`ws` [`BuiltinClass`] variants referenced by
    /// `$<builtin_name>` named backreferences in `root`.
    pub(crate) builtin_br_mask: u32,
    /// Precomputed bitmask of [`BuiltinClass`] variants invoked via `RxNode::Builtin`
    /// (plus `BuiltinClass::Ws` when `RxNode::SigSpace` or sigspace `RxNode::Goal` appears)
    /// anywhere in `root`.
    pub(crate) builtin_call_mask: u32,
    /// Precomputed flag: `true` if `root` contains any `RxNode::Subrule`.
    pub(crate) has_subrules: bool,
    /// Precomputed flag: `true` if `root` contains any `<*>` proto dispatch placeholder.
    pub(crate) has_proto_dispatch: bool,
    /// Precomputed flag: `true` if `root` contains any `RxNode::Lookbehind`.
    pub(crate) has_lookbehind: bool,
    /// Precomputed flag: `true` if `root` contains any `RxNode::Lookahead`.
    pub(crate) has_lookahead: bool,
    pub(super) root: RxNode,
    /// Optional eagerly compiled standalone bytecode cache (when unparameterized and subrule-free).
    pub(super) standalone_bc: Option<Arc<StandaloneCompiled>>,
    /// Conservative lead-byte prefilter for standalone matching and searching.
    pub(super) standalone_first: Option<FirstSet>,
}

impl PartialEq for RegexProgram {
    fn eq(&self, other: &Self) -> bool {
        self.source == other.source
            && self.flags == other.flags
            && self.sym_literal == other.sym_literal
            && self.params == other.params
            && self.has_backrefs == other.has_backrefs
            && self.root == other.root
    }
}

impl Eq for RegexProgram {}

impl Hash for RegexProgram {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.source.hash(state);
        self.flags.hash(state);
        self.sym_literal.hash(state);
        self.params.hash(state);
        self.has_backrefs.hash(state);
        self.root.hash(state);
    }
}

impl fmt::Debug for RegexProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegexProgram")
            .field("source", &self.source)
            .field("flags", &self.flags)
            .field("sym_literal", &self.sym_literal)
            .field("params", &self.params)
            .field("has_backrefs", &self.has_backrefs)
            .field("root", &self.root)
            .finish()
    }
}

impl RegexProgram {
    /// Returns the original regex pattern source string.
    #[inline]
    pub fn source(&self) -> &str {
        &self.source
    }

    /// Returns the compiled regex flags.
    #[inline]
    pub fn flags(&self) -> RegexFlags {
        self.flags
    }

    /// Stamps compiler-internal grammar-rule provenance (`rule_kind`, enclosing
    /// grammar-level `flags #{...}`) on a regex compiled by the lexer from a
    /// `grammar` rule body.
    #[doc(hidden)]
    #[inline]
    pub fn with_grammar_origin(
        mut self,
        kind: GrammarRuleKind,
        grammar_flags: RegexFlags,
    ) -> Self {
        self.grammar_origin = Some((kind, grammar_flags));
        self
    }

    /// Returns `Some((kind, grammar_flags))` if this regex was compiled from a
    /// `grammar` rule body (`token|rule|regex name { ... }`), or `None` for
    /// ad-hoc `/.../` literals and `.kkb`-decoded regexes.
    #[doc(hidden)]
    #[inline]
    pub fn grammar_origin(&self) -> Option<(GrammarRuleKind, RegexFlags)> {
        self.grammar_origin
    }

    /// Returns the optional `:sym<...>` / `:sym('...')` literal bound for `<sym>`.
    #[inline]
    pub fn sym_literal(&self) -> Option<&str> {
        self.sym_literal.as_deref()
    }

    /// Returns the declared named rule parameter list (without leading `$`).
    #[inline]
    pub fn params(&self) -> &[String] {
        &self.params
    }

    /// Returns `true` if this pattern contains any positional capture backreference (`$0`, `$1`, ...).
    #[inline]
    pub fn has_backrefs(&self) -> bool {
        self.has_backrefs
    }

    /// Returns the compiled regex AST root node.
    #[inline]
    pub fn root(&self) -> &RxNode {
        &self.root
    }

    /// Returns `true` if this pattern contains a `<*>` proto dispatch placeholder.
    pub fn contains_proto_dispatch(&self) -> bool {
        self.has_proto_dispatch
    }
}

pub(super) fn node_has_backref(node: &RxNode) -> bool {
    max_backref_index(node).is_some()
}

pub(super) fn node_has_named_backref_budgeted<E, F>(
    node: &RxNode,
    step: &mut F,
) -> Result<bool, E>
where
    F: FnMut() -> Result<(), E>,
{
    step()?;
    match node {
        RxNode::NamedBackref(_) => Ok(true),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_has_named_backref_budgeted(x, step)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => Ok(node_has_named_backref_budgeted(open, step)?
            || node_has_named_backref_budgeted(goal, step)?
            || node_has_named_backref_budgeted(inner, step)?),
        RxNode::Quant { body, sep, .. } => Ok(node_has_named_backref_budgeted(body, step)?
            || match sep.as_deref() {
                Some(s) => node_has_named_backref_budgeted(s, step)?,
                None => false,
            }),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_has_named_backref_budgeted(inner, step),
        _ => Ok(false),
    }
}

pub(super) fn node_has_named_backref(node: &RxNode) -> bool {
    match node_has_named_backref_budgeted::<core::convert::Infallible, _>(node, &mut || Ok(())) {
        Ok(v) => v,
        Err(e) => match e {},
    }
}

/// Returns a bitmask of non-`ws` [`BuiltinClass`] variants directly referenced
/// by `$<builtin_name>` named backreferences within `node`.
pub(super) fn node_builtin_backref_mask(node: &RxNode) -> u32 {
    match node {
        RxNode::NamedBackref(name) => match BuiltinClass::from_name(name) {
            Some(cls) if cls != BuiltinClass::Ws => 1u32 << (cls as u32),
            _ => 0,
        },
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            xs.iter().fold(0u32, |acc, x| acc | node_builtin_backref_mask(x))
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            node_builtin_backref_mask(open)
                | node_builtin_backref_mask(goal)
                | node_builtin_backref_mask(inner)
        }
        RxNode::Quant { body, sep, .. } => {
            node_builtin_backref_mask(body) | sep.as_deref().map_or(0, node_builtin_backref_mask)
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_builtin_backref_mask(inner),
        _ => 0,
    }
}

/// Returns a bitmask of [`BuiltinClass`] variants invoked via `RxNode::Builtin`
/// (plus `BuiltinClass::Ws` for `RxNode::SigSpace` and sigspace `RxNode::Goal`)
/// anywhere within `node`.
pub(super) fn node_builtin_call_mask(node: &RxNode) -> u32 {
    match node {
        RxNode::Builtin(cls) => 1u32 << (*cls as u32),
        RxNode::SigSpace => 1u32 << (BuiltinClass::Ws as u32),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            xs.iter().fold(0u32, |acc, x| acc | node_builtin_call_mask(x))
        }
        RxNode::Goal {
            open,
            goal,
            inner,
            sigspace,
            ..
        } => {
            (if *sigspace {
                1u32 << (BuiltinClass::Ws as u32)
            } else {
                0
            }) | node_builtin_call_mask(open)
                | node_builtin_call_mask(goal)
                | node_builtin_call_mask(inner)
        }
        RxNode::Quant { body, sep, .. } => {
            node_builtin_call_mask(body) | sep.as_deref().map_or(0, node_builtin_call_mask)
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_builtin_call_mask(inner),
        _ => 0,
    }
}

pub(super) fn node_has_lookbehind(node: &RxNode) -> bool {
    match node {
        RxNode::Lookbehind { .. } => true,
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => xs.iter().any(node_has_lookbehind),
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            node_has_lookbehind(open)
                || node_has_lookbehind(goal)
                || node_has_lookbehind(inner)
        }
        RxNode::Quant { body, sep, .. } => {
            node_has_lookbehind(body) || sep.as_deref().is_some_and(node_has_lookbehind)
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. } => node_has_lookbehind(inner),
        _ => false,
    }
}

pub(super) fn node_has_lookahead(node: &RxNode) -> bool {
    match node {
        RxNode::Lookahead { .. } => true,
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => xs.iter().any(node_has_lookahead),
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            node_has_lookahead(open)
                || node_has_lookahead(goal)
                || node_has_lookahead(inner)
        }
        RxNode::Quant { body, sep, .. } => {
            node_has_lookahead(body) || sep.as_deref().is_some_and(node_has_lookahead)
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_has_lookahead(inner),
        _ => false,
    }
}

pub(super) fn node_contains_subrules_budgeted<E, F>(
    node: &RxNode,
    step: &mut F,
) -> Result<bool, E>
where
    F: FnMut() -> Result<(), E>,
{
    step()?;
    match node {
        RxNode::Subrule { .. } => Ok(true),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_contains_subrules_budgeted(x, step)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => Ok(node_contains_subrules_budgeted(open, step)?
            || node_contains_subrules_budgeted(goal, step)?
            || node_contains_subrules_budgeted(inner, step)?),
        RxNode::Quant { body, sep, .. } => Ok(node_contains_subrules_budgeted(body, step)?
            || match sep.as_deref() {
                Some(s) => node_contains_subrules_budgeted(s, step)?,
                None => false,
            }),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => node_contains_subrules_budgeted(inner, step),
        _ => Ok(false),
    }
}

pub(super) fn node_contains_subrules(node: &RxNode) -> bool {
    match node_contains_subrules_budgeted::<core::convert::Infallible, _>(node, &mut || Ok(())) {
        Ok(v) => v,
        Err(e) => match e {},
    }
}

pub(super) fn max_backref_index_budgeted<E, F>(
    node: &RxNode,
    step: &mut F,
) -> Result<Option<usize>, E>
where
    F: FnMut() -> Result<(), E>,
{
    step()?;
    match node {
        RxNode::Backref(idx) => Ok(Some(*idx)),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            let mut max_idx: Option<usize> = None;
            for x in xs {
                if let Some(m) = max_backref_index_budgeted(x, step)? {
                    max_idx = Some(max_idx.map_or(m, |prev| prev.max(m)));
                }
            }
            Ok(max_idx)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            let mut max_idx = max_backref_index_budgeted(open, step)?;
            for n in [goal.as_ref(), inner.as_ref()] {
                if let Some(m) = max_backref_index_budgeted(n, step)? {
                    max_idx = Some(max_idx.map_or(m, |prev| prev.max(m)));
                }
            }
            Ok(max_idx)
        }
        RxNode::Quant { body, sep, .. } => {
            let a = max_backref_index_budgeted(body, step)?;
            let b = match sep.as_deref() {
                Some(s) => max_backref_index_budgeted(s, step)?,
                None => None,
            };
            Ok(match (a, b) {
                (Some(x), Some(y)) => Some(x.max(y)),
                (x, y) => x.or(y),
            })
        }
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => max_backref_index_budgeted(inner, step),
        _ => Ok(None),
    }
}

pub(super) fn max_backref_index(node: &RxNode) -> Option<usize> {
    match max_backref_index_budgeted::<core::convert::Infallible, _>(node, &mut || Ok(())) {
        Ok(v) => v,
        Err(e) => match e {},
    }
}

pub(super) fn node_contains_proto_dispatch_budgeted<E, F>(
    node: &RxNode,
    step: &mut F,
) -> Result<bool, E>
where
    F: FnMut() -> Result<(), E>,
{
    step()?;
    match node {
        RxNode::ProtoDispatch => Ok(true),
        RxNode::Seq(xs)
        | RxNode::AltOrdered(xs)
        | RxNode::AltLongest(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            for x in xs {
                if node_contains_proto_dispatch_budgeted(x, step)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => Ok(node_contains_proto_dispatch_budgeted(open, step)?
            || node_contains_proto_dispatch_budgeted(goal, step)?
            || node_contains_proto_dispatch_budgeted(inner, step)?),
        RxNode::Quant { body, sep, .. } => Ok(node_contains_proto_dispatch_budgeted(body, step)?
            || match sep.as_deref() {
                Some(s) => node_contains_proto_dispatch_budgeted(s, step)?,
                None => false,
            }),
        RxNode::PosCapture(_, inner)
        | RxNode::NamedCapture(_, inner)
        | RxNode::WithFlags { body: inner, .. }
        | RxNode::Lookahead { body: inner, .. }
        | RxNode::Lookbehind { body: inner, .. } => {
            node_contains_proto_dispatch_budgeted(inner, step)
        }
        _ => Ok(false),
    }
}

pub(super) fn node_contains_proto_dispatch(node: &RxNode) -> bool {
    match node_contains_proto_dispatch_budgeted::<core::convert::Infallible, _>(
        node,
        &mut || Ok(()),
    ) {
        Ok(v) => v,
        Err(e) => match e {},
    }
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

/// Precomputed at compile time on `RxNode::Quant` / `RxNode::Goal` and used by
/// `match_seq_with_k` so matching never walks ASTs unnecessarily.
///
/// Ratchet-aware: under `flags.ratchet == true`, alternations (`|` / `||`),
/// `<*>` proto dispatches, and conjunctions (`&` / `&&`) commit to their first
/// matched span and do not yield alternative endpoints to outer continuations
/// unless a branch itself backtracks or contains a cut (`::` / `:::`) whose
/// committed-failure scope must see the outer continuation.
pub(super) fn node_has_internal_backtracking(node: &RxNode, flags: RegexFlags) -> bool {
    match node {
        RxNode::Commit | RxNode::CommitRule => true,
        RxNode::AltOrdered(branches) | RxNode::AltLongest(branches) => {
            if flags.ratchet {
                branches
                    .iter()
                    .any(|b| node_has_internal_backtracking(b, flags))
            } else {
                true
            }
        }
        RxNode::ConjOrdered { branches, .. } | RxNode::ConjLongest { branches, .. } => {
            if flags.ratchet {
                branches
                    .iter()
                    .any(|b| node_has_internal_backtracking(b, flags))
            } else {
                true
            }
        }
        RxNode::ProtoDispatch => !flags.ratchet,
        RxNode::Goal {
            has_backtracking, ..
        } => *has_backtracking,
        RxNode::Quant {
            mode,
            body_backtracks,
            sep_backtracks,
            ..
        } => *mode != QuantMode::Ratchet || *body_backtracks || *sep_backtracks,
        RxNode::Seq(xs) => xs
            .iter()
            .any(|x| node_has_internal_backtracking(x, flags)),
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            node_has_internal_backtracking(inner, flags)
        }
        RxNode::WithFlags {
            flags: inner_flags,
            body,
        } => node_has_internal_backtracking(body, *inner_flags),
        _ => false,
    }
}

/// Single linear bottom-up pass precomputing `pure_span_preds` and
/// `fallback_driver_idx` on every `ConjOrdered` and `ConjLongest` node so
/// runtime matching never walks ASTs to inspect branch purity or greediness.
///
/// Returns `(is_pure_conj_span_pred, is_non_greedy_driver)` for `node`.
pub(super) fn annotate_conj_metadata(node: &mut RxNode) -> (bool, bool) {
    match node {
        RxNode::Empty
        | RxNode::Literal(_)
        | RxNode::ParamRef(_)
        | RxNode::ParamEq { .. }
        | RxNode::Backref(_)
        | RxNode::NamedBackref(_)
        | RxNode::AnyChar
        | RxNode::LogicalNewline
        | RxNode::NotNewline
        | RxNode::CharBuiltin(_)
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_)
        | RxNode::Anchor(_)
        | RxNode::SigSpace => (true, false),
        RxNode::Commit
        | RxNode::CommitRule
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::Subrule { .. }
        | RxNode::Builtin(_)
        | RxNode::ProtoDispatch => (false, false),
        RxNode::WithFlags { body, .. } => annotate_conj_metadata(body),
        RxNode::PosCapture(_, inner) | RxNode::NamedCapture(_, inner) => {
            let (_, ng) = annotate_conj_metadata(inner);
            (false, ng)
        }
        RxNode::Lookahead { body, .. } | RxNode::Lookbehind { body, .. } => {
            let _ = annotate_conj_metadata(body);
            (false, false)
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            let (_, ng_o) = annotate_conj_metadata(open);
            let (_, ng_i) = annotate_conj_metadata(inner);
            let (_, ng_g) = annotate_conj_metadata(goal);
            (false, ng_o || ng_i || ng_g)
        }
        RxNode::Quant {
            body, sep, mode, ..
        } => {
            let (p_b, ng_b) = annotate_conj_metadata(body);
            let (p_s, ng_s) = match sep.as_deref_mut() {
                Some(s) => annotate_conj_metadata(s),
                None => (true, false),
            };
            (p_b && p_s, *mode == QuantMode::Lazy || ng_b || ng_s)
        }
        RxNode::Seq(xs) | RxNode::AltLongest(xs) => {
            let mut all_pure = true;
            let mut any_ng = false;
            for x in xs {
                let (p, ng) = annotate_conj_metadata(x);
                all_pure &= p;
                any_ng |= ng;
            }
            (all_pure, any_ng)
        }
        RxNode::AltOrdered(xs) => {
            let mut all_pure = true;
            for x in xs {
                let (p, _) = annotate_conj_metadata(x);
                all_pure &= p;
            }
            (all_pure, true)
        }
        RxNode::ConjOrdered {
            branches,
            pure_span_preds,
        } => {
            pure_span_preds.clear();
            pure_span_preds.reserve(branches.len());
            let mut all_pure = true;
            let mut any_ng = false;
            for b in branches {
                let (p, ng) = annotate_conj_metadata(b);
                pure_span_preds.push(p);
                all_pure &= p;
                any_ng |= ng;
            }
            (all_pure, any_ng)
        }
        RxNode::ConjLongest {
            branches,
            pure_span_preds,
            fallback_driver_idx,
        } => {
            pure_span_preds.clear();
            pure_span_preds.reserve(branches.len());
            let mut all_pure = true;
            let mut any_ng = false;
            let mut fallback = None;
            for (i, b) in branches.iter_mut().enumerate() {
                let (p, ng) = annotate_conj_metadata(b);
                pure_span_preds.push(p);
                all_pure &= p;
                any_ng |= ng;
                if !ng && fallback.is_none() {
                    fallback = Some(i);
                }
            }
            *fallback_driver_idx = fallback.unwrap_or(0);
            (all_pure, any_ng)
        }
    }
}

pub(super) fn describe_expected_atom(node: &RxNode) -> Option<String> {
    match node {
        RxNode::Literal(s) => Some(format!("'{}'", sanitize_display_snippet(s))),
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
        RxNode::Backref(idx) => Some(format!("${}", idx)),
        RxNode::NamedBackref(name) => Some(format!("$<{}>", name)),
        RxNode::Goal { open, .. } => describe_expected_atom(open),
        _ => None,
    }
}

pub(super) fn builtin_class_name(cls: BuiltinClass) -> &'static str {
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

pub(super) fn sanitize_display_snippet(s: &str) -> String {
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= 24 {
            out.push_str("...");
            break;
        }
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if super::types::is_invisible_or_bidi(c) => {
                let code = c as u32;
                if code <= 0xFF {
                    out.push_str(&format!("\\x{:02X}", code));
                } else {
                    out.push_str(&format!("\\u{{{:X}}}", code));
                }
            }
            c => out.push(c),
        }
    }
    out
}

/// Static occurrence cardinality of a subrule call or named capture within a
/// single grammar rule, used to synthesize statically typed heterogeneous
/// `actions Name for Grammar do ... end` contexts (`T` vs `Option T` vs `[T]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleCard {
    /// Guaranteed to match exactly once in every successful match of the rule.
    One,
    /// Matches at most once (optional `?` or absent in some alternation branches).
    ZeroOrOne,
    /// May match multiple times (`*`, `+`, `**`, or repeated in sequence).
    Many,
}

impl RuleCard {
    #[inline]
    fn seq(a: Option<RuleCard>, b: Option<RuleCard>) -> Option<RuleCard> {
        match (a, b) {
            (None, x) | (x, None) => x,
            (Some(_), Some(_)) => Some(RuleCard::Many),
        }
    }

    #[inline]
    fn alt_all(cards: &[Option<RuleCard>]) -> Option<RuleCard> {
        if cards.is_empty() || cards.iter().all(|c| c.is_none()) {
            return None;
        }
        if cards.iter().any(|c| matches!(c, Some(RuleCard::Many))) {
            return Some(RuleCard::Many);
        }
        if cards.iter().all(|c| matches!(c, Some(RuleCard::One))) {
            return Some(RuleCard::One);
        }
        Some(RuleCard::ZeroOrOne)
    }

    #[inline]
    fn scale_quant(self, min: usize, max: Option<usize>) -> Option<RuleCard> {
        if max == Some(0) {
            return None;
        }
        if min == 1 && max == Some(1) {
            return Some(self);
        }
        if min == 0 && max == Some(1) {
            return Some(match self {
                RuleCard::One | RuleCard::ZeroOrOne => RuleCard::ZeroOrOne,
                RuleCard::Many => RuleCard::Many,
            });
        }
        Some(RuleCard::Many)
    }
}

/// Static structural schema of a single grammar rule extracted from its
/// compiled [`RegexProgram`] AST.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RuleSchema {
    /// Typed child fields exposed on `ctx`: maps `field_name` (either an
    /// unaliased subrule name `<num>` or a `$<lhs>=<num>` alias) to
    /// `(target_rule_name, cardinality)`.
    pub subrules: alloc::collections::BTreeMap<String, (String, RuleCard)>,
    /// Named string captures `$<name>=...` mapped to their static cardinality.
    pub captures: alloc::collections::BTreeMap<String, RuleCard>,
    /// `true` if this rule contains `<*>` `ProtoDispatch`.
    pub has_proto_dispatch: bool,
}

#[derive(Default, Clone)]
struct SchemaAcc {
    /// field_name -> (Option<target_rule> where None means conflicting heterogeneous targets, card)
    subrules: alloc::collections::BTreeMap<String, (Option<String>, RuleCard)>,
    /// target_rule -> card for subrules not yet claimed by an inner `$<alias>=...`
    /// (mirrors runtime innermost-wins `FlatCstNode.alias_id` assignment).
    unaliased_subrules: alloc::collections::BTreeMap<String, RuleCard>,
    captures: alloc::collections::BTreeMap<String, RuleCard>,
    has_proto_dispatch: bool,
}

impl SchemaAcc {
    fn merge_seq(&mut self, other: SchemaAcc) {
        self.has_proto_dispatch |= other.has_proto_dispatch;
        for (k, (target, card)) in other.subrules {
            match self.subrules.get_mut(&k) {
                Some((existing_target, existing_card)) => {
                    if *existing_target != target {
                        *existing_target = None;
                    }
                    *existing_card = RuleCard::Many;
                }
                None => {
                    self.subrules.insert(k, (target, card));
                }
            }
        }
        for (k, card) in other.unaliased_subrules {
            match self.unaliased_subrules.get_mut(&k) {
                Some(existing) => *existing = RuleCard::Many,
                None => {
                    self.unaliased_subrules.insert(k, card);
                }
            }
        }
        for (k, card) in other.captures {
            match self.captures.get_mut(&k) {
                Some(existing) => *existing = RuleCard::Many,
                None => {
                    self.captures.insert(k, card);
                }
            }
        }
    }

    fn merge_alts(branches: &[SchemaAcc]) -> SchemaAcc {
        use alloc::collections::BTreeSet;
        let mut out = SchemaAcc {
            has_proto_dispatch: branches.iter().any(|b| b.has_proto_dispatch),
            ..SchemaAcc::default()
        };
        if branches.is_empty() {
            return out;
        }
        let mut sub_keys: BTreeSet<&str> = BTreeSet::new();
        let mut unaliased_keys: BTreeSet<&str> = BTreeSet::new();
        let mut cap_keys: BTreeSet<&str> = BTreeSet::new();
        for b in branches {
            for k in b.subrules.keys() {
                sub_keys.insert(k.as_str());
            }
            for k in b.unaliased_subrules.keys() {
                unaliased_keys.insert(k.as_str());
            }
            for k in b.captures.keys() {
                cap_keys.insert(k.as_str());
            }
        }
        for k in sub_keys {
            let cards: Vec<Option<RuleCard>> = branches
                .iter()
                .map(|b| b.subrules.get(k).map(|(_, c)| *c))
                .collect();
            if let Some(merged_card) = RuleCard::alt_all(&cards) {
                let mut target: Option<Option<String>> = None;
                let mut consistent = true;
                for b in branches {
                    if let Some((t, _)) = b.subrules.get(k) {
                        match &target {
                            None => target = Some(t.clone()),
                            Some(prev) if prev == t => {}
                            Some(_) => {
                                consistent = false;
                                break;
                            }
                        }
                    }
                }
                let final_target = if consistent {
                    target.flatten()
                } else {
                    None
                };
                out.subrules.insert(k.to_string(), (final_target, merged_card));
            }
        }
        for k in unaliased_keys {
            let cards: Vec<Option<RuleCard>> = branches
                .iter()
                .map(|b| b.unaliased_subrules.get(k).copied())
                .collect();
            if let Some(merged_card) = RuleCard::alt_all(&cards) {
                out.unaliased_subrules.insert(k.to_string(), merged_card);
            }
        }
        for k in cap_keys {
            let cards: Vec<Option<RuleCard>> =
                branches.iter().map(|b| b.captures.get(k).copied()).collect();
            if let Some(merged_card) = RuleCard::alt_all(&cards) {
                out.captures.insert(k.to_string(), merged_card);
            }
        }
        out
    }

    fn scale_quant(&self, min: usize, max: Option<usize>) -> SchemaAcc {
        let mut out = SchemaAcc {
            has_proto_dispatch: self.has_proto_dispatch && max != Some(0),
            ..SchemaAcc::default()
        };
        for (k, (t, c)) in &self.subrules {
            if let Some(sc) = c.scale_quant(min, max) {
                out.subrules.insert(k.clone(), (t.clone(), sc));
            }
        }
        for (k, c) in &self.unaliased_subrules {
            if let Some(sc) = c.scale_quant(min, max) {
                out.unaliased_subrules.insert(k.clone(), sc);
            }
        }
        for (k, c) in &self.captures {
            if let Some(sc) = c.scale_quant(min, max) {
                out.captures.insert(k.clone(), sc);
            }
        }
        out
    }
}

fn extract_node_schema(
    node: &RxNode,
    grammar_rules: &alloc::collections::BTreeSet<String>,
) -> SchemaAcc {
    match node {
        RxNode::Empty
        | RxNode::Literal(_)
        | RxNode::AnyChar
        | RxNode::LogicalNewline
        | RxNode::NotNewline
        | RxNode::Anchor(_)
        | RxNode::CharBuiltin(_)
        | RxNode::NegBuiltin(_)
        | RxNode::Class(_)
        | RxNode::CompositeClass(_)
        | RxNode::SigSpace
        | RxNode::Commit
        | RxNode::CommitRule
        | RxNode::CaptureStart
        | RxNode::CaptureEnd
        | RxNode::ParamRef(_)
        | RxNode::Backref(_)
        | RxNode::NamedBackref(_)
        | RxNode::ParamEq { .. }
        | RxNode::Lookahead { .. }
        | RxNode::Lookbehind { .. } => SchemaAcc::default(),
        RxNode::ProtoDispatch => SchemaAcc {
            has_proto_dispatch: true,
            ..SchemaAcc::default()
        },
        RxNode::Builtin(cls) => {
            let bname = builtin_class_name(*cls);
            let mut acc = SchemaAcc::default();
            if *cls != BuiltinClass::Ws && grammar_rules.contains(bname) {
                acc.subrules
                    .insert(bname.to_string(), (Some(bname.to_string()), RuleCard::One));
                acc.unaliased_subrules
                    .insert(bname.to_string(), RuleCard::One);
            }
            acc
        }
        RxNode::Subrule {
            name,
            silent,
            zero_width,
            negated,
            ..
        } => {
            let mut acc = SchemaAcc::default();
            if !*silent && !*zero_width && !*negated && grammar_rules.contains(name) {
                acc.subrules
                    .insert(name.clone(), (Some(name.clone()), RuleCard::One));
                acc.unaliased_subrules.insert(name.clone(), RuleCard::One);
            }
            acc
        }
        RxNode::PosCapture(_, inner) | RxNode::WithFlags { body: inner, .. } => {
            extract_node_schema(inner, grammar_rules)
        }
        RxNode::NamedCapture(alias, inner) => {
            let mut inner_acc = extract_node_schema(inner, grammar_rules);
            // Record the string capture `$<alias>=...`.
            let cap_card = RuleCard::seq(inner_acc.captures.get(alias).copied(), Some(RuleCard::One))
                .unwrap_or(RuleCard::One);
            inner_acc.captures.insert(alias.clone(), cap_card);

            // Mirror runtime innermost-wins `FlatCstNode.alias_id` assignment:
            // inspect only subrules not already claimed by an inner `$<...>=...`.
            // If all unclaimed subrules inside `$<alias>=...` target the same rule `R`,
            // expose `ctx.<alias>` as a typed field of `R`'s reducer output.
            let mut unique_target: Option<&str> = None;
            let mut homogeneous = true;
            let mut alias_card: Option<RuleCard> = None;
            for (target_rule, c) in &inner_acc.unaliased_subrules {
                match unique_target {
                    None => unique_target = Some(target_rule.as_str()),
                    Some(prev) if prev == target_rule.as_str() => {}
                    Some(_) => {
                        homogeneous = false;
                        break;
                    }
                }
                alias_card = RuleCard::seq(alias_card, Some(*c));
            }
            if homogeneous {
                if let (Some(target_rule), Some(card)) = (unique_target, alias_card) {
                    if alias != target_rule {
                        let target_owned = target_rule.to_string();
                        match inner_acc.subrules.get_mut(alias) {
                            Some((existing_target, existing_card)) => {
                                if existing_target.as_deref() != Some(target_owned.as_str()) {
                                    *existing_target = None;
                                }
                                *existing_card = RuleCard::Many;
                            }
                            None => {
                                inner_acc
                                    .subrules
                                    .insert(alias.clone(), (Some(target_owned), card));
                            }
                        }
                    }
                }
            } else if let Some((existing_target, _)) = inner_acc.subrules.get_mut(alias) {
                if existing_target.as_deref() != Some(alias.as_str()) {
                    *existing_target = None;
                }
            }
            // All unaliased subrule children matched inside `inner` receive
            // `alias_id = alias` at runtime and cannot be re-aliased by an outer capture.
            inner_acc.unaliased_subrules.clear();
            inner_acc
        }
        RxNode::Seq(xs)
        | RxNode::ConjOrdered { branches: xs, .. }
        | RxNode::ConjLongest { branches: xs, .. } => {
            let mut acc = SchemaAcc::default();
            for x in xs {
                acc.merge_seq(extract_node_schema(x, grammar_rules));
            }
            acc
        }
        RxNode::Goal {
            open, goal, inner, ..
        } => {
            let mut acc = extract_node_schema(open, grammar_rules);
            acc.merge_seq(extract_node_schema(inner, grammar_rules));
            acc.merge_seq(extract_node_schema(goal, grammar_rules));
            acc
        }
        RxNode::AltOrdered(xs) | RxNode::AltLongest(xs) => {
            let branches: Vec<SchemaAcc> = xs
                .iter()
                .map(|x| extract_node_schema(x, grammar_rules))
                .collect();
            SchemaAcc::merge_alts(&branches)
        }
        RxNode::Quant {
            body,
            min,
            max,
            sep,
            trailing_sep,
            ..
        } => {
            let body_acc = extract_node_schema(body, grammar_rules);
            let mut acc = body_acc.scale_quant(*min, *max);
            if let Some(s) = sep {
                let sep_min = min.saturating_sub(1);
                let sep_max = max.map(|m| if *trailing_sep { m } else { m.saturating_sub(1) });
                let sep_acc = extract_node_schema(s, grammar_rules).scale_quant(sep_min, sep_max);
                acc.merge_seq(sep_acc);
            }
            acc
        }
    }
}

impl RegexProgram {
    /// Extracts the static child-subrule and named-capture schema of this rule
    /// relative to the set of rule names declared in the enclosing grammar.
    pub fn extract_rule_schema(
        &self,
        grammar_rules: &alloc::collections::BTreeSet<String>,
    ) -> RuleSchema {
        let acc = extract_node_schema(&self.root, grammar_rules);
        let mut subrules = alloc::collections::BTreeMap::new();
        for (field, (target_opt, card)) in acc.subrules {
            if let Some(target) = target_opt {
                subrules.insert(field, (target, card));
            }
        }
        RuleSchema {
            subrules,
            captures: acc.captures,
            has_proto_dispatch: acc.has_proto_dispatch,
        }
    }
}
