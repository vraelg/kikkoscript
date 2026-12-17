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
    /// Clojure-style auto-namespaced map literal (`#:ns{ :k v, :_/opt-out v }`).
    NsCurly(String),
    Set,
    Square,
    DoEnd,
}

impl Display for Delim {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Delim::Paren => f.write_str("parenthesis"),
            Delim::Curly => f.write_str("curly brackets"),
            Delim::NsCurly(ns) => write!(f, "namespaced map literal (`#:{} {{ ... }}`)", ns),
            Delim::Set => f.write_str("set literal (`#{ ... }`)"),
            Delim::Square => f.write_str("square brackets"),
            Delim::DoEnd => f.write_str("`do ... end` block"),
        }
    }
}

/// Whitespace adjacency recorded by [`Lexer`](crate::compiler::lex::Lexer) for
/// an operator token so the reader, macro `quote`, formatter, and Pratt parser
/// apply identical whitespace-sensitive rules across raw source and macro-expanded
/// token trees.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[cfg_attr(all(test, feature = "std"), derive(proptest_derive::Arbitrary))]
pub enum OpSpacing {
    /// Whitespace/delimiter/boundary on both sides (`a + b`, `a ~ b`).
    #[default]
    Spaced,
    /// Attached directly to adjacent tokens on both sides (`1+2`, `rec.field`, `foo~bar`).
    Tight,
    /// Whitespace/open-delimiter before, attached directly after (`-5`, `+3`, `.name`).
    Prefix,
    /// Attached directly before, whitespace/close-delimiter after (`a, b`, or typo `a- b`).
    Postfix,
    /// Manually constructed by a macro (`Op "+"`, `Op "-"`) without source spacing metadata.
    Synthetic,
}

impl OpSpacing {
    #[inline]
    pub const fn from_adj(space_before: bool, space_after: bool) -> Self {
        match (space_before, space_after) {
            (true, true) => Self::Spaced,
            (false, false) => Self::Tight,
            (true, false) => Self::Prefix,
            (false, true) => Self::Postfix,
        }
    }

    #[inline]
    pub const fn is_prefix(self) -> bool {
        matches!(self, Self::Prefix)
    }

    #[inline]
    pub const fn is_symmetric(self) -> bool {
        matches!(self, Self::Spaced | Self::Tight | Self::Synthetic)
    }

    #[inline]
    pub const fn is_tight(self) -> bool {
        matches!(self, Self::Tight)
    }

    #[inline]
    pub const fn is_postfix(self) -> bool {
        matches!(self, Self::Postfix)
    }

    #[inline]
    pub const fn is_synthetic(self) -> bool {
        matches!(self, Self::Synthetic)
    }

    #[inline]
    pub const fn to_tag(self) -> i64 {
        match self {
            Self::Spaced => 0,
            Self::Tight => 1,
            Self::Prefix => 2,
            Self::Postfix => 3,
            Self::Synthetic => 4,
        }
    }

    #[inline]
    pub const fn from_tag(tag: i64) -> Option<Self> {
        match tag {
            0 => Some(Self::Spaced),
            1 => Some(Self::Tight),
            2 => Some(Self::Prefix),
            3 => Some(Self::Postfix),
            4 => Some(Self::Synthetic),
            _ => None,
        }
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
    /// Clojure-style structural discard prefix (`#_`), consumed by [`Reader`](crate::compiler::read::Reader).
    Discard,

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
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
    /// Clojure-style auto-namespaced map literal (`#:ns{ :k v, :_/opt-out v }`).
    NsBrace(String, Vec<Spanned<TokenTrees>>),
    Set(TokenTrees),
    List(TokenTrees),
    Form(TokenTrees),

    // Leafs
    Iden(String),
    Label(String),
    Op(String, OpSpacing),
    Lit(Lit),
}

impl Display for TokenTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // Pretty formatting for diagnostics; use `Debug` for structural dumps.
        use TokenTree::*;
        match self {
            Block(_) => f.write_str("code block (`do ... end`)"),
            Brace(_) => f.write_str("tokens grouped by curly brackets"),
            NsBrace(ns, _) => write!(f, "namespaced map literal (`#:{} {{ ... }}`)", ns),
            Set(_) => f.write_str("set literal (`#{ ... }`)"),
            List(_) => f.write_str("tokens grouped by square brackets"),
            Form(_) => f.write_str("a group of tokens"),
            Iden(i) => write!(f, "identifier `{}`", i),
            Label(i) => write!(f, "type identifier `{}`", i),
            Op(o, _) => write!(f, "operator `{}`", o),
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
    OptCompose,
    Field,
    Is,
    Pair,
    Add,
    Sub,
    Concat,
    SeqConcat,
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
            "|?>" => OptCompose,
            "." => Field,
            "::" => Is,
            "," => Pair,
            "+" => Add,
            "-" => Sub,
            "~" => Concat,
            "++" => SeqConcat,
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
