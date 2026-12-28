use alloc::sync::Weak;
use core::{any::type_name, error::Error, fmt};
#[cfg(feature = "std")]
use std::io;

use crate::{
    common::{
        Data,
        effect::Effect as RaisedEffect,
        BytecodeError,
        Inject,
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

/// Payload for [`HostError::TypeMismatch`], boxed to keep [`HostError`] thin.
#[derive(Debug, Clone)]
pub struct TypeMismatchError {
    pub expected: &'static str,
    pub actual: Data,
}

/// Payload for [`HostError::GlobalMismatch`], boxed to keep [`HostError`] thin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GlobalMismatchError {
    pub expected: Vec<String>,
    pub actual: Vec<String>,
}

/// Unified error type returned by [`Host`] compilation, sandboxing, and
/// execution methods. Implements `core::error::Error + Send + Sync` and stays
/// compact (`<= 16` bytes) on hot paths.
#[non_exhaustive]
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
    TypeMismatch(Box<TypeMismatchError>),
    /// Recorded [`EffectTrace`] replay diverged from the script's actual
    /// yielded effect sequence.
    ReplayDivergence(Box<String>),
    /// Pre-compiled [`HostBytecode`] was executed on a [`Host`] whose registered
    /// lexical globals do not match the globals it was compiled against.
    GlobalMismatch(Box<GlobalMismatchError>),
    /// Script cleanly terminated via `Exit` (`std.io.exit`) after unwinding all
    /// active lexical `defer` cleanups in LIFO order.
    Exit(i32),
}

const _: () = assert!(core::mem::size_of::<HostError>() <= 16);

impl HostError {
    /// Constructs a [`HostError::TypeMismatch`].
    pub fn type_mismatch(expected: &'static str, actual: Data) -> Self {
        HostError::TypeMismatch(Box::new(TypeMismatchError { expected, actual }))
    }

    /// Constructs a [`HostError::ReplayDivergence`].
    pub fn replay_divergence(msg: impl Into<String>) -> Self {
        HostError::ReplayDivergence(Box::new(msg.into()))
    }

    /// Constructs a [`HostError::GlobalMismatch`].
    pub fn global_mismatch(expected: Vec<String>, actual: Vec<String>) -> Self {
        HostError::GlobalMismatch(Box::new(GlobalMismatchError { expected, actual }))
    }
}

/// Pre-compiled immutable bytecode paired with the exact sorted host global
/// binding fingerprint it was compiled against, preventing accidental global
/// index mismatches across hosts.
///
/// Every `HostBytecode` instance is constructed only after passing full
/// bytecode/CFG verification (`Lambda::verify_detailed`) and scanning for
/// reserved built-in `std.*` effect IDs. Because the inner [`Arc<Lambda>`] is
/// strictly immutable and private to this crate, repeated execution via
/// [`Host::run_bytecode`] safely reuses that verification proof.
#[derive(Debug, Clone)]
pub struct HostBytecode {
    pub(super) lambda: Arc<Lambda>,
    pub(super) expected_globals: Vec<String>,
    pub(super) has_builtin_std_effect: bool,
}

impl HostBytecode {
    /// Constructs a [`HostBytecode`] from an already-verified root [`Lambda`].
    pub(super) fn from_verified(lambda: Arc<Lambda>, expected_globals: Vec<String>) -> Self {
        let has_builtin_std_effect = lambda.contains_builtin_std_effect();
        HostBytecode {
            lambda,
            expected_globals,
            has_builtin_std_effect,
        }
    }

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
    pub fn to_bytes(&self) -> Result<Vec<u8>, BytecodeError> {
        crate::common::bytecode::encode_host_bytecode(&self.lambda, &self.expected_globals)
    }

    /// Decodes, SHA-256 verifies, remaps generative user effect IDs, and runs
    /// full bytecode/CFG verification (`Lambda::verify_detailed`) on `.kkb` v2
    /// bytes into a [`HostBytecode`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BytecodeError> {
        let (lambda, expected_globals) = crate::common::bytecode::decode_host_bytecode(bytes)?;
        Ok(Self::from_verified(lambda, expected_globals))
    }

    /// Like [`HostBytecode::from_bytes`], additionally rejecting any reserved
    /// built-in `std.*` [`EffectId`](crate::common::effect::EffectId) (`< 100`,
    /// other than core `Condition` / `Warning`) so untrusted `.kkb` v2 payloads
    /// cannot forge authenticated host capability tokens.
    pub fn from_bytes_untrusted(bytes: &[u8]) -> Result<Self, BytecodeError> {
        let (lambda, expected_globals) =
            crate::common::bytecode::decode_host_bytecode_untrusted(bytes)?;
        Ok(HostBytecode {
            lambda,
            expected_globals,
            has_builtin_std_effect: false,
        })
    }
}

/// Redaction policy governing how sensitive host effects are stored inside an
/// [`EffectTrace`] captured by [`Host::eval_source_recorded`] and friends.
///
/// Regardless of policy, `Read-Password`, `Read-Password-Secret`, and any
/// `Data::SecretBytes` value appearing anywhere inside an effect payload or
/// response are **always** redacted unconditionally and cannot be replayed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum TraceRedactionPolicy {
    /// Default fail-closed policy: redacts `Read-Password`,
    /// `Read-Password-Secret`, `Read-Env`, `Read-All-Env`, `Read-Environ`,
    /// `Csprng-Bytes`, and any nested `Data::SecretBytes` in payloads or
    /// responses.
    #[default]
    RedactSensitive,
    /// Explicit opt-in policy for deterministic test harnesses that need to
    /// record and replay synthetic `Read-Env`, `Read-All-Env`, `Read-Environ`,
    /// and `Csprng-Bytes` interactions. `Read-Password`, `Read-Password-Secret`,
    /// and any `Data::SecretBytes` in payloads or responses remain
    /// unconditionally redacted.
    AllowEnvAndCsprng,
}

/// A single recorded host interaction captured by [`Host::eval_source_recorded`].
#[derive(Debug, Clone, PartialEq)]
pub struct EffectEvent {
    pub name: String,
    pub is_condition: bool,
    pub is_warning: bool,
    pub payload: Data,
    pub response: ResumeSignal,
    /// `true` when either `payload` or `response` was redacted for sensitivity;
    /// redacted events always fail closed during [`Host::replay_source`].
    pub redacted: bool,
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
#[derive(Debug, Clone, Default)]
pub struct EffectTrace {
    pub events: Vec<EffectEvent>,
    /// Weak handles to frozen `UpvalueCell`s allocated when snapshotting
    /// `EffectEvent.payload` / `EffectEvent.response`, allowing [`Drop`] to
    /// break isolated cyclic `mut` closure cycles deterministically.
    pub(super) frozen_upvalues: Vec<Weak<crate::common::UpvalueCell>>,
}

impl PartialEq for EffectTrace {
    fn eq(&self, other: &Self) -> bool {
        self.events == other.events
    }
}

impl Drop for EffectTrace {
    fn drop(&mut self) {
        if self.frozen_upvalues.is_empty() {
            return;
        }
        self.events.clear();
        crate::vm::fiber::reclaim_isolated_upvalue_cycles(core::mem::take(
            &mut self.frozen_upvalues,
        ));
    }
}


impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostError::Syntax(err) => write!(f, "{}", err),
            HostError::Runtime(trace) => write!(f, "{}", trace),
            #[cfg(feature = "std")]
            HostError::Io(err) => write!(f, "Host IO error: {}", err),
            HostError::TypeMismatch(err) => {
                if matches!(err.actual, Data::Closure(_) | Data::Lambda(_)) {
                    write!(
                        f,
                        "Host type mismatch: expected Rust `{}` but script evaluated to `{}` (hint: if invoking via `call_fn`/`call_method`, ensure the KikkoScript function is fully applied and monomorphic with no unresolved trait constraints such as `To-String` or `Arith`)",
                        err.expected,
                        err.actual.format_preview(256)
                    )
                } else {
                    write!(
                        f,
                        "Host type mismatch: expected Rust `{}` but script evaluated to `{}`",
                        err.expected,
                        err.actual.format_preview(256)
                    )
                }
            }
            HostError::ReplayDivergence(msg) => write!(f, "Effect replay divergence: {}", msg),
            HostError::GlobalMismatch(err) => write!(
                f,
                "Host bytecode global mismatch: compiled with globals {:?} but host provides {:?}",
                err.expected, err.actual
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
            HostError::TypeMismatch(_)
            | HostError::ReplayDivergence(_)
            | HostError::GlobalMismatch(_)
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


/// Failure parsing a KikkoScript language edition string.
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::box_collection)] // Keeps `EditionError` thin (<= 8 bytes).
pub struct EditionError(Box<String>);

const _: () = assert!(core::mem::size_of::<EditionError>() <= 8);

impl EditionError {
    pub fn message(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for EditionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for EditionError {}

/// Language edition selector for forward-compatible syntax and semantics
/// (`[package] edition = "2026"` in `Umibudo.toml` or [`Host::with_edition`]).
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Edition {
    /// KikkoScript 2026 edition (current v2.x surface syntax and semantics).
    #[default]
    E2026,
}

impl Edition {
    /// Parses a manifest edition string (currently `"2026"`).
    pub fn parse(raw: &str) -> Result<Self, EditionError> {
        match raw.trim() {
            "2026" => Ok(Edition::E2026),
            other => Err(EditionError(Box::new(format!(
                "Unsupported KikkoScript edition `{}` (supported editions: \"2026\")",
                other
            )))),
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
    T::deserialize(data).ok_or_else(|| HostError::type_mismatch(type_name::<T>(), preview))
}

