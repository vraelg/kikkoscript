#![allow(non_local_definitions)] // proptest-derive 0.3.0 expands impl inside const

use alloc::{boxed::Box, string::String, sync::Arc};
use core::{
    f64,
    fmt::{Debug, Display, Formatter, Result},
};

use crate::{data::Data, rat::Rat, regex::RegexProgram};

/// Built-in KikkoScript literal values.
///
/// Rational payloads are boxed so `size_of::<Lit>()` stays compact (24 bytes,
/// 8-byte aligned), keeping `Token`, `TokenTree`, `AST`, `CST`, and `SST` stack
/// frames lean across recursive compiler passes.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "proptest", derive(proptest_derive::Arbitrary))]
pub enum Lit {
    /// IEEE-754 64-bit floating-point literal (e.g. scientific notation `1e0`, `1.5e-2`).
    Float(f64),
    /// Exact Clojure-style rational literal (e.g. `1/10`, `2/3`, `7/4`).
    Rat(Box<Rat>),
    /// Raku-style bare decimal literal (`0.1`, `19.99`, `81.0`), polymorphic
    /// over `Fractional` (`Float | Rat`): unifies directly with `Float` when
    /// expected and defaults to exact [`Rat`] otherwise.
    Decimal(Box<(Rat, f64)>),
    /// Pre-compiled Raku-style regular expression (`/.../`, `/:a .../`).
    Regex(Arc<RegexProgram>),
    Integer(i64),
    /// A UTF-8 encoded string.
    String(String),
    /// First-class interned keyword atom (`:host`, `:net.tls`, `:net.tls/verify`).
    Keyword(String),
    /// The empty tuple `()`.
    Unit,
    Boolean(bool),
}

impl Lit {
    #[inline]
    pub fn rat(r: Rat) -> Self {
        Lit::Rat(Box::new(r))
    }

    #[inline]
    pub fn decimal(r: Rat, f: f64) -> Self {
        Lit::Decimal(Box::new((r, f)))
    }

    pub fn into_data(self) -> Data {
        match self {
            Lit::Float(f) => Data::Float(f),
            Lit::Rat(r) => Data::Rat(r),
            Lit::Decimal(pair) => Data::rat(pair.0),
            Lit::Regex(rx) => Data::Regex(rx),
            Lit::Integer(i) => Data::Integer(i),
            Lit::String(s) => Data::String(s.into()),
            Lit::Keyword(k) => Data::Keyword(k.into()),
            Lit::Unit => Data::Unit,
            Lit::Boolean(b) => Data::Boolean(b),
        }
    }
}

impl From<Lit> for Data {
    #[inline]
    fn from(lit: Lit) -> Self {
        lit.into_data()
    }
}

impl Display for Lit {
    /// Displays some KikkoScript Lit in a pretty manner.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Lit::Float(n) => write!(f, "{}", n),
            Lit::Rat(r) => write!(f, "{}", r),
            Lit::Decimal(pair) => write!(f, "{}", pair.1),
            Lit::Regex(rx) => write!(f, "{}", rx),
            Lit::Integer(n) => write!(f, "{}", n),
            Lit::String(s) => write!(f, "{}", s),
            Lit::Keyword(k) => write!(f, ":{}", k),
            Lit::Unit => write!(f, "()"),
            Lit::Boolean(b) => {
                write!(f, "{}", if *b { "true" } else { "false" })
            }
        }
    }
}

/// Returns `true` when `s` is a single valid KikkoScript keyword identifier
/// segment (matching the compiler lexer's identifier grammar: non-empty,
/// leading alphabetic character or `_`, followed by alphanumeric characters,
/// `_`, or `-` strictly followed by an alphanumeric character).
pub fn is_valid_keyword_segment(s: &str) -> bool {
    let Some(first) = s.chars().next() else {
        return false;
    };
    if !(first.is_alphabetic() || first == '_') {
        return false;
    }
    let bytes = s.as_bytes();
    let end = bytes.len();
    let mut pos = first.len_utf8();
    while pos < end {
        let b = bytes[pos];
        if b < 0x80 {
            if b.is_ascii_alphanumeric() || b == b'_' {
                pos += 1;
            } else if b == b'-' {
                if pos + 1 < end {
                    let next = bytes[pos + 1];
                    if next < 0x80 {
                        if next.is_ascii_alphanumeric() {
                            pos += 2;
                            continue;
                        }
                    } else if let Some(ch) = s[pos + 1..end].chars().next() {
                        if ch.is_alphanumeric() {
                            pos += 1 + ch.len_utf8();
                            continue;
                        }
                    }
                }
                return false;
            } else {
                return false;
            }
        } else {
            let ch = s[pos..end].chars().next().unwrap();
            if ch.is_alphanumeric() {
                pos += ch.len_utf8();
            } else {
                return false;
            }
        }
    }
    true
}

/// Returns `true` when `s` is one or more dot-separated valid keyword segments
/// (e.g. `"host"`, `"net.tls"`, `"org.example.v1"`), rejecting leading/trailing
/// dots and empty segments (`""`, `".a"`, `"a."`, `"a..b"`).
pub fn is_valid_keyword_dotted(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(is_valid_keyword_segment)
}

/// Returns `true` when `s` is a valid canonical KikkoScript keyword body
/// (without leading `:`), either an unqualified/dotted keyword (`"host"`,
/// `"net.tls"`) or a single-slash qualified keyword (`"db/host"`,
/// `"net.tls/verify"`), strictly disallowing dots after `/`.
pub fn is_valid_keyword(s: &str) -> bool {
    match s.split_once('/') {
        None => is_valid_keyword_dotted(s),
        Some((ns, name)) => is_valid_keyword_dotted(ns) && is_valid_keyword_segment(name),
    }
}

#[cfg(test)]
mod keyword_tests {
    use super::{is_valid_keyword, is_valid_keyword_dotted, is_valid_keyword_segment};

    #[test]
    fn keyword_validators_match_lexer_grammar() {
        assert!(is_valid_keyword_segment("host"));
        assert!(is_valid_keyword_segment("_private"));
        assert!(is_valid_keyword_segment("http-2"));
        assert!(is_valid_keyword_segment("café-1"));
        assert!(!is_valid_keyword_segment(""));
        assert!(!is_valid_keyword_segment("1abc"));
        assert!(!is_valid_keyword_segment("-abc"));
        assert!(!is_valid_keyword_segment("abc-"));
        assert!(!is_valid_keyword_segment("a--b"));
        assert!(!is_valid_keyword_segment("a-_b"));
        assert!(!is_valid_keyword_segment("a.b"));
        assert!(!is_valid_keyword_segment("a/b"));

        assert!(is_valid_keyword_dotted("host"));
        assert!(is_valid_keyword_dotted("net.tls"));
        assert!(is_valid_keyword_dotted("a.b.c-1"));
        assert!(!is_valid_keyword_dotted(""));
        assert!(!is_valid_keyword_dotted(".a"));
        assert!(!is_valid_keyword_dotted("a."));
        assert!(!is_valid_keyword_dotted("a..b"));
        assert!(!is_valid_keyword_dotted("a/b"));

        assert!(is_valid_keyword("host"));
        assert!(is_valid_keyword("net.tls"));
        assert!(is_valid_keyword("db/host"));
        assert!(is_valid_keyword("net.tls/verify"));
        assert!(!is_valid_keyword(""));
        assert!(!is_valid_keyword("/host"));
        assert!(!is_valid_keyword("db/"));
        assert!(!is_valid_keyword("db/a.b"));
        assert!(!is_valid_keyword("a/b/c"));
        assert!(!is_valid_keyword("net..tls/verify"));
    }
}
