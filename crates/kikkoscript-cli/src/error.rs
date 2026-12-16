//! Structured top-level CLI error type preserving causal error chains and
//! separating clean non-zero exits (e.g. JSON check diagnostics or script
//! `Exit(code)`) from fatal error messages.

use std::{error::Error, fmt, io};

use kikkoscript::{HostError, ModuleLoadError};

#[derive(Debug)]
pub enum CliError {
    /// Exit immediately with `code` without printing an extra `Fatal:` line
    /// (for example when `--json` already printed structured diagnostics or a
    /// script cleanly raised `Exit(code)`).
    SilentExit(i32),
    /// Error propagated from `kikkoscript::Host`.
    Host(HostError),
    /// Filesystem or process I/O error with human context.
    Io { context: String, source: io::Error },
    /// Module loading failure preserving its underlying I/O cause when present.
    Module(ModuleLoadError),
    /// Formatted CLI diagnostic message.
    Message(String),
}

impl CliError {
    pub fn io(context: impl Into<String>, source: io::Error) -> Self {
        CliError::Io {
            context: context.into(),
            source,
        }
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CliError::SilentExit(code) => write!(f, "exited with status {}", code),
            CliError::Host(err) => write!(f, "{}", err),
            CliError::Io { context, source } => write!(f, "{}: {}", context, source),
            CliError::Module(err) => write!(f, "{}", err),
            CliError::Message(msg) => f.write_str(msg),
        }
    }
}

impl Error for CliError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            CliError::SilentExit(_) | CliError::Message(_) => None,
            CliError::Host(err) => Some(err),
            CliError::Io { source, .. } => Some(source),
            CliError::Module(err) => Some(err),
        }
    }
}

impl From<String> for CliError {
    fn from(msg: String) -> Self {
        CliError::Message(msg)
    }
}

impl From<&str> for CliError {
    fn from(msg: &str) -> Self {
        CliError::Message(msg.to_string())
    }
}

impl From<HostError> for CliError {
    fn from(err: HostError) -> Self {
        CliError::Host(err)
    }
}

impl From<ModuleLoadError> for CliError {
    fn from(err: ModuleLoadError) -> Self {
        CliError::Module(err)
    }
}
