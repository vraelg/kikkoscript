use core::fmt;

use crate::{common::span::Span, compat::*};

/// Represents a note attached to a Syntax error,
/// i.e. a location in source code with an optional
/// specific hint or tip corresponding this this specific location
#[derive(Debug, PartialEq, Eq)]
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

/// Represents a static error (syntax, semantics, etc.) found at compile time.
/// Ideally, each note included should have a distinct `Span` and hint.
/// Usually, one `Note` per error is enough.
#[derive(Debug, PartialEq, Eq)]
pub struct Syntax {
    pub reason: String,
    pub notes: Vec<Note>,
}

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
        Syntax {
            reason: reason.to_string(),
            notes: vec![note],
        }
    }

    /// Creates a syntax error without a note. This syntax error will not
    /// contain any location information, so only use it if you plan to add
    /// additional notes with [`add_note`] later.
    pub fn error_no_note(reason: &str) -> Syntax {
        Syntax {
            reason: reason.to_string(),
            notes: vec![],
        }
    }

    /// Extend a syntax error by adding another note to the error.
    pub fn add_note(mut self, note: Note) -> Self {
        self.notes.push(note);
        self
    }
}

impl fmt::Display for Syntax {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for note in self.notes.iter() {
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
        write!(f, "Syntax Error: {}", self.reason)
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
