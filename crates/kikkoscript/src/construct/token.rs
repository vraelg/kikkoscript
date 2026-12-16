#![allow(non_local_definitions)] // proptest-derive 0.3.0 expands impl inside const

use core::fmt::Display;

use crate::{
    common::{Lit, Spanned},
    compat::*,
};

#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum Delim {
    Paren,
    Curly,
    Set,
    Square,
    DoEnd,
}

impl Display for Delim {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self {
            Delim::Paren => "parenthesis",
            Delim::Curly => "curly brackets",
            Delim::Set => "set literal (`#{ ... }`)",
            Delim::Square => "square brackets",
            Delim::DoEnd => "`do ... end` block",
        };

        write!(f, "{}", name)
    }
}

pub type Tokens = Vec<Spanned<Token>>;

#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum Token {
    // Grouping
    Open(Delim),
    Close(Delim),
    Sep,

    // Leafs
    Iden(String),
    Label(String),
    Op(String),
    Lit(Lit),
}

pub type TokenTrees = Vec<Spanned<TokenTree>>;

/// These are the different tokens the lexer will output.
/// `Token`s with data contain that data,
/// e.g. a boolean will be a `Lit::Boolean(...)`, not just a string.
/// `Token`s can be spanned using `Spanned<Token>`.
#[derive(Debug, Clone, PartialEq)]
pub enum TokenTree {
    // Grouping
    Block(Vec<Spanned<TokenTrees>>),
    Brace(Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),

    // Leafs
    Iden(String),
    Label(String),
    Op(String),
    Lit(Lit),
}

impl Display for TokenTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // Pretty formatting for diagnostics; use `Debug` for structural dumps.
        use TokenTree::*;
        match self {
            Block(_) => f.write_str("code block (`do ... end`)"),
            Brace(_) => f.write_str("tokens grouped by curly brackets"),
            Set(_) => f.write_str("set literal (`#{ ... }`)"),
            List(_) => f.write_str("tokens grouped by square brackets"),
            Form(_) => f.write_str("a group of tokens"),
            Iden(i) => write!(f, "identifier `{}`", i),
            Label(i) => write!(f, "type identifier `{}`", i),
            Op(o) => write!(f, "operator `{}`", o),
            Lit(l) => write!(f, "literal `{}`", l),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResIden {
    Macro,
    Type,
    Trait,
    Impl,
    Effect,
    Handle,
    Handler,
    Raise,
    Warn,
    Restart,
    Defer,
    Mut,
    If,
    Match,
    Mod,
    Use,
}

impl ResIden {
    pub fn try_new(name: &str) -> Option<ResIden> {
        use ResIden::*;
        Some(match name {
            "macro" => Macro,
            "type" => Type,
            "trait" => Trait,
            "impl" => Impl,
            "effect" => Effect,
            "handle" => Handle,
            "handler" => Handler,
            "raise" => Raise,
            "warn" => Warn,
            "restart" => Restart,
            "defer" => Defer,
            "mut" => Mut,
            "if" => If,
            "match" => Match,
            "mod" => Mod,
            "use" => Use,
            _ => {
                return None;
            }
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResOp {
    Assign,
    MutAssign,
    Lambda,
    Equal,
    NotEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    Pow,
    Compose,
    Field,
    Is,
    Pair,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    SmartMatch,
}

impl ResOp {
    pub fn try_new(name: &str) -> Option<ResOp> {
        use ResOp::*;
        Some(match name {
            "=" => Assign,
            ":=" => MutAssign,
            "->" => Lambda,
            "==" => Equal,
            "!=" => NotEqual,
            "<" => Less,
            ">" => Greater,
            "<=" => LessEqual,
            ">=" => GreaterEqual,
            "**" => Pow,
            "|>" => Compose,
            "." => Field,
            "::" => Is,
            "," => Pair,
            "+" => Add,
            "-" => Sub,
            "*" => Mul,
            "/" => Div,
            "%" => Rem,
            "~~" => SmartMatch,
            _ => {
                return None;
            }
        })
    }
}
