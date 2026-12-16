use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::common::span::Span;

/// Structured runtime error category carried by [`Trace`].
///
/// Built-in VM categories are stored without heap allocation; embedders or
/// future subsystems may introduce custom categories via [`TraceKind::Other`].
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TraceKind {
    Arithmetic,
    Budget,
    Bytecode,
    Call,
    Concurrency,
    Condition,
    Effect,
    Field,
    HostFn,
    Indexing,
    Parallel,
    PatternMatching,
    Record,
    Reference,
    Resource,
    Restart,
    StackOverflow,
    Type,
    Warning,
    Other(String),
}

impl TraceKind {
    /// Parses a canonical error-category string into a typed [`TraceKind`].
    pub fn from_name(kind: &str) -> Self {
        match kind {
            "Arithmetic" => Self::Arithmetic,
            "Budget" => Self::Budget,
            "Bytecode" => Self::Bytecode,
            "Call" => Self::Call,
            "Concurrency" => Self::Concurrency,
            "Condition" => Self::Condition,
            "Effect" => Self::Effect,
            "Field" => Self::Field,
            "HostFn" => Self::HostFn,
            "Indexing" => Self::Indexing,
            "Parallel" => Self::Parallel,
            "Pattern Matching" => Self::PatternMatching,
            "Record" => Self::Record,
            "Reference" => Self::Reference,
            "Resource" => Self::Resource,
            "Restart" => Self::Restart,
            "StackOverflow" => Self::StackOverflow,
            "Type" => Self::Type,
            "Warning" => Self::Warning,
            other => Self::Other(other.to_string()),
        }
    }

    /// Returns the canonical display label for this error category.
    #[inline]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Arithmetic => "Arithmetic",
            Self::Budget => "Budget",
            Self::Bytecode => "Bytecode",
            Self::Call => "Call",
            Self::Concurrency => "Concurrency",
            Self::Condition => "Condition",
            Self::Effect => "Effect",
            Self::Field => "Field",
            Self::HostFn => "HostFn",
            Self::Indexing => "Indexing",
            Self::Parallel => "Parallel",
            Self::PatternMatching => "Pattern Matching",
            Self::Record => "Record",
            Self::Reference => "Reference",
            Self::Resource => "Resource",
            Self::Restart => "Restart",
            Self::StackOverflow => "StackOverflow",
            Self::Type => "Type",
            Self::Warning => "Warning",
            Self::Other(s) => s.as_str(),
        }
    }

    /// Returns `true` for uncatchable sandbox-limit errors (`Budget` and
    /// `Resource`) that must bypass `defer` / condition handlers and abort
    /// execution immediately.
    #[inline]
    pub fn is_uncatchable(&self) -> bool {
        matches!(self, Self::Budget | Self::Resource)
    }
}

impl From<&str> for TraceKind {
    #[inline]
    fn from(kind: &str) -> Self {
        Self::from_name(kind)
    }
}

impl From<String> for TraceKind {
    #[inline]
    fn from(kind: String) -> Self {
        Self::from_name(&kind)
    }
}

impl fmt::Display for TraceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Represents a runtime error with a typed [`TraceKind`] and source call stack.
#[derive(Debug, PartialEq, Eq)]
pub struct Trace {
    kind: TraceKind,
    message: String,
    spans: Vec<Span>,
}

impl Trace {
    /// Creates a new traceback.
    pub fn error(kind: impl Into<TraceKind>, message: &str, spans: Vec<Span>) -> Trace {
        Trace {
            kind: kind.into(),
            message: message.to_string(),
            spans,
        }
    }

    /// Appends an enclosing call-site [`Span`] while unwinding the stack.
    pub fn add_context(&mut self, span: Span) {
        self.spans.push(span);
    }

    /// Returns the error category string (e.g. `"Budget"`, `"Resource"`, `"Type"`).
    #[inline]
    pub fn kind(&self) -> &str {
        self.kind.as_str()
    }

    /// Returns the typed [`TraceKind`] category.
    #[inline]
    pub fn kind_enum(&self) -> &TraceKind {
        &self.kind
    }

    /// Returns `true` if this error is an uncatchable sandbox limit (`Budget`
    /// or `Resource`).
    #[inline]
    pub fn is_uncatchable(&self) -> bool {
        self.kind.is_uncatchable()
    }

    /// Returns the human-readable error message.
    #[inline]
    pub fn message(&self) -> &str {
        &self.message
    }

    /// Returns the stack of source [`Span`]s from innermost to outermost.
    #[inline]
    pub fn spans(&self) -> &[Span] {
        &self.spans
    }
}

impl fmt::Display for Trace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Traceback, most recent call last:")?;

        for span in self.spans.iter().rev() {
            fmt::Display::fmt(span, f)?;
        }

        write!(f, "Runtime {} Error: {}", self.kind, self.message)
    }
}

impl core::error::Error for Trace {}
