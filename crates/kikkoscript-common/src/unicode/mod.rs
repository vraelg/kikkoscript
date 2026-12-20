//! Zero-dependency, `no_std`-compatible Unicode utilities shared across
//! KikkoScript's regex/grammar engine and VM string primitives.

pub mod grapheme;
pub mod norm;
mod norm_tables;
