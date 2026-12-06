#![allow(non_local_definitions)] // proptest-derive 0.3.0 expands impl inside const

use alloc::string::String;
use core::{
    f64,
    fmt::{Debug, Display, Formatter, Result},
};

use crate::data::Data;

/// Built-in KikkoScript literal values.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(feature = "proptest", derive(proptest_derive::Arbitrary))]
pub enum Lit {
    Float(f64),
    Integer(i64),
    /// A UTF-8 encoded string.
    String(String),
    /// The empty tuple `()`.
    Unit,
    Boolean(bool),
}

impl Lit {
    pub fn to_data(self) -> Data {
        match self {
            Lit::Float(f) => Data::Float(f),
            Lit::Integer(i) => Data::Integer(i),
            Lit::String(s) => Data::String(s.into()),
            Lit::Unit => Data::Unit,
            Lit::Boolean(b) => Data::Boolean(b),
        }
    }
}

impl Display for Lit {
    /// Displays some KikkoScript Lit in a pretty manner.
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Lit::Float(n) => write!(f, "{}", n),
            Lit::Integer(n) => write!(f, "{}", n),
            Lit::String(s) => write!(f, "{}", s),
            Lit::Unit => write!(f, "()"),
            Lit::Boolean(b) => {
                write!(f, "{}", if *b { "True" } else { "False" })
            }
        }
    }
}
