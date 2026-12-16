use alloc::{
    boxed::Box,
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
        match kind.as_str() {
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
            _ => Self::Other(kind),
        }
    }
}

impl fmt::Display for TraceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TraceInner {
    kind: TraceKind,
    message: String,
    spans: Vec<Span>,
}

/// Represents a runtime error with a typed [`TraceKind`] and source call stack.
///
/// Boxed behind a thin pointer (`<= 8` bytes) so `Result<T, Trace>` stays
/// compact on hot VM `step()` and builtin dispatch paths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace(Box<TraceInner>);

const _: () = assert!(core::mem::size_of::<Trace>() <= 8);

impl Trace {
    /// Creates a new traceback.
    pub fn error(kind: impl Into<TraceKind>, message: &str, spans: Vec<Span>) -> Trace {
        Trace(Box::new(TraceInner {
            kind: kind.into(),
            message: message.to_string(),
            spans,
        }))
    }

    /// Appends an enclosing call-site [`Span`] while unwinding the stack.
    pub fn add_context(&mut self, span: Span) {
        self.0.spans.push(span);
    }

    /// Returns the error category string (e.g. `"Budget"`, `"Resource"`, `"Type"`).
    #[inline]
    pub fn kind(&self) -> &str {
        self.0.kind.as_str()
    }

    /// Returns the typed [`TraceKind`] category.
    #[inline]
    pub fn kind_enum(&self) -> &TraceKind {
        &self.0.kind
    }

    /// Returns `true` if this error is an uncatchable sandbox limit (`Budget`
    /// or `Resource`).
    #[inline]
    pub fn is_uncatchable(&self) -> bool {
        self.0.kind.is_uncatchable()
    }

    /// Returns the human-readable error message.
    #[inline]
    pub fn message(&self) -> &str {
        &self.0.message
    }

    /// Returns the stack of source [`Span`]s from innermost to outermost.
    #[inline]
    pub fn spans(&self) -> &[Span] {
        &self.0.spans
    }
}

impl fmt::Display for Trace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Traceback, most recent call last:")?;

        for span in self.0.spans.iter().rev() {
            fmt::Display::fmt(span, f)?;
        }

        write!(f, "Runtime {} Error: {}", self.0.kind, self.0.message)
    }
}

impl core::error::Error for Trace {}
