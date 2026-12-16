use core::fmt;

use crate::{common::span::Span, compat::*};

/// Represents a note attached to a Syntax error,
/// i.e. a location in source code with an optional
/// specific hint or tip corresponding to this specific location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Note {
    pub span: Span,
    pub hint: Option<String>,
}

impl Note {
    pub fn new(span: Span) -> Note {
        Note { span, hint: None }
    }

    pub fn new_with_hint(hint: &str, span: &Span) -> Note {
        Note {
            span: span.clone(),
            hint: Some(hint.to_string()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SyntaxInner {
    reason: String,
    notes: Vec<Note>,
}

/// Represents a static error (syntax, semantics, etc.) found at compile time.
/// Ideally, each note included should have a distinct `Span` and hint.
/// Usually, one `Note` per error is enough.
///
/// Boxed behind a thin pointer (`<= 8` bytes) so `Result<T, Syntax>` stays
/// compact on hot compiler paths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Syntax(Box<SyntaxInner>);

const _: () = assert!(core::mem::size_of::<Syntax>() <= 8);

impl Syntax {
    /// Creates a new static error with a single note that does not have a hint.
    pub fn error(reason: &str, span: &Span) -> Syntax {
        Syntax::error_with_note(
            reason,
            Note {
                span: span.clone(),
                hint: None,
            },
        )
    }

    /// Creates a new static error with a single note that may or may not have a
    /// hint.
    pub fn error_with_note(reason: &str, note: Note) -> Syntax {
        Syntax(Box::new(SyntaxInner {
            reason: reason.to_string(),
            notes: vec![note],
        }))
    }

    /// Creates a syntax error without a note. This syntax error will not
    /// contain any location information, so only use it if you plan to add
    /// additional notes with [`add_note`] later.
    pub fn error_no_note(reason: &str) -> Syntax {
        Syntax(Box::new(SyntaxInner {
            reason: reason.to_string(),
            notes: vec![],
        }))
    }

    /// Extend a syntax error by adding another note to the error.
    pub fn add_note(mut self, note: Note) -> Self {
        self.0.notes.push(note);
        self
    }

    /// Returns the human-readable error reason.
    #[inline]
    pub fn reason(&self) -> &str {
        &self.0.reason
    }

    /// Mutably borrows the error reason string (for diagnostic enrichment).
    #[inline]
    pub fn reason_mut(&mut self) -> &mut String {
        &mut self.0.reason
    }

    /// Returns the source notes attached to this static error.
    #[inline]
    pub fn notes(&self) -> &[Note] {
        &self.0.notes
    }

    /// Mutably borrows the attached notes vector.
    #[inline]
    pub fn notes_mut(&mut self) -> &mut Vec<Note> {
        &mut self.0.notes
    }

    /// Consumes this error into `(reason, notes)`.
    pub fn into_parts(self) -> (String, Vec<Note>) {
        let inner = *self.0;
        (inner.reason, inner.notes)
    }
}

impl fmt::Display for Syntax {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for note in self.0.notes.iter() {
            let formatted = note.span.format();

            if let Some(ref hint) = note.hint {
                let pad = " ".repeat(formatted.gutter_padding());
                if formatted.is_multiline() {
                    writeln!(f, "{}", formatted)?;
                    writeln!(f, "{} |- note: {}", pad, hint)?;
                    writeln!(f, "{} |", pad)?;
                } else {
                    writeln!(
                        f,
                        "In {}:{}:{}",
                        formatted.path,
                        formatted.start + 1,
                        formatted.start_col + 1
                    )?;
                    writeln!(f, "{} |", pad)?;
                    writeln!(f, "{} | {}", formatted.start + 1, formatted.lines[0])?;
                    writeln!(
                        f,
                        "{} | {}{} note: {}",
                        pad,
                        " ".repeat(formatted.start_col),
                        "^".repeat(formatted.carrots().unwrap_or(1).max(1)),
                        hint,
                    )?;
                    writeln!(f, "{} |", pad)?;
                }
            } else {
                write!(f, "{}", formatted)?;
            }
            for (macro_name, call_site) in note.span.macro_trace() {
                let cs = call_site.format();
                writeln!(
                    f,
                    "note: in expansion of macro `{}` at {}:{}:{}",
                    macro_name,
                    cs.path,
                    cs.start + 1,
                    cs.start_col + 1,
                )?;
            }
        }
        write!(f, "Syntax Error: {}", self.0.reason)
    }
}

impl core::error::Error for Syntax {}

#[cfg(test)]
mod test {
    use super::*;
    use crate::common::source::Source;

    #[test]
    fn error() {
        // This is just a demo to check formatting
        // might not coincide with an actual KikkoScript error
        let source = Source::source("x = \"Hello, world\" -> y + 1");
        let error = Syntax::error(
            "Unexpected token '\"Hello, world!\"'",
            &Span::new(&source, 4, 14),
        );

        let target = r#"In ./source:1:5
  |
1 | x = "Hello, world" -> y + 1
  |     ^^^^^^^^^^^^^^
Syntax Error: Unexpected token '"Hello, world!"'"#;

        let result = format!("{}", error);
        assert_eq!(result, target);
    }
}
