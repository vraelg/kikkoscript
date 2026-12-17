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
    /// Pre-compiled Raku-style regular expression (`rx{...}`, `rx:s{...}`, `rx{={...}=}`).
    Regex(Arc<RegexProgram>),
    Integer(i64),
    /// A UTF-8 encoded string.
    String(String),
    /// First-class interned keyword atom (`:host`, `:prod`, `:net-io`).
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
