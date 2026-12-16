use core::{any::type_name, error::Error, fmt};
#[cfg(feature = "std")]
use std::io;

use crate::{
    common::{
        data::Data,
        effect::Effect as RaisedEffect,
        inject::Inject,
        lambda::Lambda,
    },
    compat::*,
    compiler::syntax::Syntax,
    vm::{fiber::ResumeSignal, trace::Trace},
};

/// Default call-stack frame limit used by [`Host::sandbox`].
pub const SANDBOX_MAX_FRAMES: usize = 256;
/// Default cumulative heap allocation budget (16 MiB) used by [`Host::sandbox`].
pub const SANDBOX_MEMORY_BUDGET: usize = 16 * 1024 * 1024;
/// Default maximum readable file size (4 MiB) enforced by [`Host::with_read_root`].
pub const SANDBOX_MAX_READ_BYTES: usize = 4 * 1024 * 1024;

/// Unified error type returned by [`Host`] compilation, sandboxing, and
/// execution methods. Implements `std::error::Error + Send + Sync`.
#[derive(Debug)]
pub enum HostError {
    /// Compile-time lex/read/expand/parse/hoist/type error.
    Syntax(Syntax),
    /// Runtime VM trace (unhandled effect/condition, stack overflow, budget
    /// exhaustion, or host handler error).
    Runtime(Trace),
    /// Filesystem error while loading a script or module directory.
    #[cfg(feature = "std")]
    Io(io::Error),
    /// Script returned a value that did not deserialize into the requested Rust
    /// [`Inject`] type.
    TypeMismatch {
        expected: &'static str,
        actual: Data,
    },
    /// Recorded [`EffectTrace`] replay diverged from the script's actual
    /// yielded effect sequence.
    ReplayDivergence(String),
    /// Pre-compiled [`HostBytecode`] was executed on a [`Host`] whose registered
    /// lexical globals do not match the globals it was compiled against.
    GlobalMismatch {
        expected: Vec<String>,
        actual: Vec<String>,
    },
    /// Script cleanly terminated via `Exit` (`std.io.exit`) after unwinding all
    /// active lexical `defer` cleanups in LIFO order.
    Exit(i32),
}

/// Pre-compiled immutable bytecode paired with the exact sorted host global
/// binding fingerprint it was compiled against, preventing accidental global
/// index mismatches across hosts.
#[derive(Debug, Clone)]
pub struct HostBytecode {
    pub(super) lambda: Arc<Lambda>,
    pub(super) expected_globals: Vec<String>,
}

impl HostBytecode {
    /// Returns the underlying immutable bytecode [`Lambda`].
    pub fn lambda(&self) -> &Arc<Lambda> {
        &self.lambda
    }

    /// Returns the sorted global binding names expected by this bytecode.
    pub fn expected_globals(&self) -> &[String] {
        &self.expected_globals
    }

    /// Serializes this verified [`HostBytecode`] (including its sorted
    /// `expected_globals` fingerprint) into deterministic `.kkb` v2 bytes with
    /// a 32-byte FIPS 180-4 SHA-256 integrity trailer.
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        crate::common::bytecode::encode_host_bytecode(&self.lambda, &self.expected_globals)
    }

    /// Decodes, SHA-256 verifies, remaps generative user effect IDs, and runs
    /// full bytecode/CFG verification (`Lambda::verify_detailed`) on `.kkb` v2
    /// bytes into a [`HostBytecode`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let (lambda, expected_globals) = crate::common::bytecode::decode_host_bytecode(bytes)?;
        Ok(HostBytecode {
            lambda,
            expected_globals,
        })
    }

    /// Like [`HostBytecode::from_bytes`], additionally rejecting any reserved
    /// built-in `std.*` [`EffectId`](crate::common::effect::EffectId) (`< 100`,
    /// other than core `Condition` / `Warning`) so untrusted `.kkb` payloads
    /// cannot forge authenticated host capability tokens.
    pub fn from_bytes_untrusted(bytes: &[u8]) -> Result<Self, String> {
        let (lambda, expected_globals) =
            crate::common::bytecode::decode_host_bytecode_untrusted(bytes)?;
        Ok(HostBytecode {
            lambda,
            expected_globals,
        })
    }
}

/// A single recorded host interaction captured by [`Host::eval_source_recorded`].
#[derive(Debug, Clone, PartialEq)]
pub struct EffectEvent {
    pub name: String,
    pub is_condition: bool,
    pub is_warning: bool,
    pub payload: Data,
    pub response: ResumeSignal,
}

/// Deterministic log of every yielded effect/condition/warning and its host
/// [`ResumeSignal`], replayable offline via [`Host::replay_source`] with zero
/// ambient IO or registered capabilities.
///
/// # Cross-Process Replay Disclaimer (`UserData`)
///
/// Effects whose payloads or responses are plain KikkoScript [`Data`] values
/// (ints, floats including canonical `NaN`, strings, lists, maps, sets,
/// records, labels, bytes) are self-contained and portable.
///
/// Effects that return or accept opaque [`UserDataHandle`](crate::UserDataHandle)
/// values (such as [`Host::with_tcp_allowlist`] socket handles or custom
/// [`Host::with_user_data`] Rust objects) hold process-local `Arc<dyn Any>`
/// pointers. In-process replay via [`Host::replay_source`] /
/// [`Host::replay_str`] works cleanly within the same process, but opaque
/// `UserData` handles cannot be serialized to disk and replayed in a separate
/// OS process. If you need cross-process record/replay, model external
/// resources using plain `Data` identifiers (for example integer or string
/// handles) instead of `UserData`.
///
/// # Determinism & Replay Safety (`Host::with_fn`)
///
/// Native Rust functions registered via [`Host::with_fn`], [`Host::with_raw_fn`],
/// [`HostModule::with_fn`], or [`HostModule::with_raw_fn`] execute inline
/// outside the algebraic effect log and are **not** captured in `EffectTrace`.
/// See the `# Determinism & Replay Safety` section on [`Host::with_fn`].
#[derive(Debug, Clone, Default, PartialEq)]
pub struct EffectTrace {
    pub events: Vec<EffectEvent>,
}


impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostError::Syntax(err) => write!(f, "{}", err),
            HostError::Runtime(trace) => write!(f, "{}", trace),
            #[cfg(feature = "std")]
            HostError::Io(err) => write!(f, "Host IO error: {}", err),
            HostError::TypeMismatch { expected, actual } => write!(
                f,
                "Host type mismatch: expected Rust `{}` but script evaluated to `{}`",
                expected,
                actual.format_preview(256)
            ),
            HostError::ReplayDivergence(msg) => write!(f, "Effect replay divergence: {}", msg),
            HostError::GlobalMismatch { expected, actual } => write!(
                f,
                "Host bytecode global mismatch: compiled with globals {:?} but host provides {:?}",
                expected, actual
            ),
            HostError::Exit(code) => write!(f, "Process exited with status {}", code),
        }
    }
}

impl Error for HostError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            HostError::Syntax(err) => Some(err),
            HostError::Runtime(trace) => Some(trace),
            #[cfg(feature = "std")]
            HostError::Io(err) => Some(err),
            HostError::TypeMismatch { .. }
            | HostError::ReplayDivergence(_)
            | HostError::GlobalMismatch { .. }
            | HostError::Exit(_) => None,
        }
    }
}

impl From<Syntax> for HostError {
    fn from(err: Syntax) -> Self {
        HostError::Syntax(err)
    }
}

impl From<Trace> for HostError {
    fn from(trace: Trace) -> Self {
        HostError::Runtime(trace)
    }
}

#[cfg(feature = "std")]
impl From<io::Error> for HostError {
    fn from(err: io::Error) -> Self {
        HostError::Io(err)
    }
}

pub(super) type EffectHandler<'a> =
    Box<dyn FnMut(&mut RaisedEffect) -> Option<Result<ResumeSignal, String>> + 'a>;
pub(super) type ConditionHandler<'a> =
    Box<dyn FnMut(&RaisedEffect) -> Option<Result<ResumeSignal, String>> + 'a>;
pub(super) type WarningHandler<'a> = Box<dyn FnMut(&RaisedEffect) -> Result<ResumeSignal, String> + 'a>;


/// Language edition selector for forward-compatible syntax and semantics
/// (`[package] edition = "2026"` in `Umibudo.toml` or [`Host::with_edition`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Edition {
    /// KikkoScript 2026 edition (current v2.x surface syntax and semantics).
    #[default]
    E2026,
}

impl Edition {
    /// Parses a manifest edition string (currently `"2026"`).
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "2026" => Ok(Edition::E2026),
            other => Err(format!(
                "Unsupported KikkoScript edition `{}` (supported editions: \"2026\")",
                other
            )),
        }
    }

    /// Returns the canonical string name of this edition.
    pub const fn as_str(self) -> &'static str {
        match self {
            Edition::E2026 => "2026",
        }
    }
}

impl core::fmt::Display for Edition {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}


pub(super) fn normalize_exit_code(code: i64) -> i32 {
    if code == 0 {
        0
    } else if (1..=255).contains(&code) {
        code as i32
    } else {
        1
    }
}


pub(super) fn deserialize_as<T: Inject>(data: Data) -> Result<T, HostError> {
    let preview = data.clone();
    T::deserialize(data).ok_or(HostError::TypeMismatch {
        expected: type_name::<T>(),
        actual: preview,
    })
}

