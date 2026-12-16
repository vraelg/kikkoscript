//! Thin, boxed, `Send + Sync` error types for `kikkoscript-common` (`#![no_std] + alloc`).

use alloc::{boxed::Box, string::String};
use core::fmt::{self, Display, Formatter};

/// Failure encoding or decoding `.kkb` v2 bytecode.
#[allow(clippy::box_collection)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BytecodeError(Box<String>);

impl BytecodeError {
    pub fn new(message: impl Into<String>) -> Self {
        Self(Box::new(message.into()))
    }

    pub fn message(&self) -> &str {
        &self.0
    }
}

impl Display for BytecodeError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl core::error::Error for BytecodeError {}

impl From<String> for BytecodeError {
    fn from(s: String) -> Self {
        Self(Box::new(s))
    }
}

impl From<&str> for BytecodeError {
    fn from(s: &str) -> Self {
        Self(Box::new(String::from(s)))
    }
}

impl From<VerifyError> for BytecodeError {
    fn from(err: VerifyError) -> Self {
        Self(err.0)
    }
}

/// Failure verifying a compiled [`crate::lambda::Lambda`] bytecode stream.
#[allow(clippy::box_collection)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError(Box<String>);

impl VerifyError {
    pub fn new(message: impl Into<String>) -> Self {
        Self(Box::new(message.into()))
    }

    pub fn message(&self) -> &str {
        &self.0
    }
}

impl Display for VerifyError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl core::error::Error for VerifyError {}

impl From<String> for VerifyError {
    fn from(s: String) -> Self {
        Self(Box::new(s))
    }
}

impl From<&str> for VerifyError {
    fn from(s: &str) -> Self {
        Self(Box::new(String::from(s)))
    }
}

#[derive(Debug)]
struct ModuleLoadErrorInner {
    message: String,
    #[cfg(feature = "std")]
    io_source: Option<std::io::Error>,
}

/// Failure loading a KikkoScript source file or module directory tree.
#[derive(Debug)]
pub struct ModuleLoadError(Box<ModuleLoadErrorInner>);

impl ModuleLoadError {
    pub fn new(message: impl Into<String>) -> Self {
        Self(Box::new(ModuleLoadErrorInner {
            message: message.into(),
            #[cfg(feature = "std")]
            io_source: None,
        }))
    }

    #[cfg(feature = "std")]
    pub fn with_io(message: impl Into<String>, source: std::io::Error) -> Self {
        Self(Box::new(ModuleLoadErrorInner {
            message: message.into(),
            io_source: Some(source),
        }))
    }

    pub fn message(&self) -> &str {
        &self.0.message
    }
}

impl Display for ModuleLoadError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.message)
    }
}

impl core::error::Error for ModuleLoadError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        #[cfg(feature = "std")]
        {
            self.0
                .io_source
                .as_ref()
                .map(|e| e as &(dyn core::error::Error + 'static))
        }
        #[cfg(not(feature = "std"))]
        {
            None
        }
    }
}

impl From<String> for ModuleLoadError {
    fn from(s: String) -> Self {
        Self::new(s)
    }
}

/// Failure compiling a Raku-style regular expression or grammar rule.
#[allow(clippy::box_collection)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegexCompileError(Box<String>);

impl RegexCompileError {
    pub fn new(message: impl Into<String>) -> Self {
        Self(Box::new(message.into()))
    }

    pub fn message(&self) -> &str {
        &self.0
    }
}

impl Display for RegexCompileError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl core::error::Error for RegexCompileError {}

impl From<String> for RegexCompileError {
    fn from(s: String) -> Self {
        Self(Box::new(s))
    }
}

impl From<&str> for RegexCompileError {
    fn from(s: &str) -> Self {
        Self(Box::new(String::from(s)))
    }
}

/// Error returned by [`TryFrom<u8>`] for [`crate::opcode::Opcode`] when a byte
/// does not correspond to a valid opcode discriminant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InvalidOpcodeError(pub u8);

impl Display for InvalidOpcodeError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "invalid opcode byte: {}", self.0)
    }
}

impl core::error::Error for InvalidOpcodeError {}

const _: () = {
    assert!(core::mem::size_of::<BytecodeError>() <= 8);
    assert!(core::mem::size_of::<VerifyError>() <= 8);
    assert!(core::mem::size_of::<ModuleLoadError>() <= 8);
    assert!(core::mem::size_of::<RegexCompileError>() <= 8);
    assert!(core::mem::size_of::<InvalidOpcodeError>() <= 8);
};
