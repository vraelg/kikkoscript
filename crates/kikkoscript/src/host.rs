//! Ergonomic, capability-based Rust embedding & sandboxing API for KikkoScript.
//!
//! [`Host`] provides a 100%-safe-Rust, zero-ambient-IO execution host designed
//! for embedding KikkoScript inside Rust applications (such as Kikko and NixOS
//! tooling):
//!
//! - **Static type & effect verification on by default** (can be toggled via
//!   [`Host::with_typecheck`]).
//! - **Inline native Rust functions & typed module bundles**: Register fast
//!   native Rust callbacks ([`Host::with_fn`], [`Host::with_raw_fn`]), opaque
//!   `Send + Sync` handles ([`Host::with_user_data`]), and grouped
//!   [`HostModule`] namespaces ([`Host::with_module`]) callable with zero
//!   suspension overhead.
//! - **Bidirectional Rust ↔ KikkoScript calls**: Compile once via
//!   [`Host::compile_bytecode`] / [`Host::run_bytecode`] or evaluate exported
//!   functions/modules and call them repeatedly via [`Host::call_fn`] and
//!   [`Host::call_method`].
//! - **O(1) capability-based effects & runtime-agnostic async**: Register typed
//!   `#[derive(Effect)]` handlers ([`Host::on_effect`], [`Host::with_io`],
//!   [`Host::with_env_map`], [`Host::with_read_root`]) or drive async effects
//!   via [`Host::eval_str_async`] / [`Host::run_closure_async`] on any executor
//!   (Tokio, async-std, smol, or a custom poll loop) with zero runtime deps.
//! - **First-class Lisp-grade condition & restart hooks**: Register Rust-side
//!   policies via [`Host::on_condition`] and [`Host::on_warning`].
//! - **Deterministic resource sandboxing & record/replay**: [`Host::sandbox`]
//!   caps steps, call frames, and cumulative heap growth; [`EffectTrace`]
//!   records and replays effectful runs offline.

use core::{
    any::{type_name, Any},
    error::Error,
    fmt,
    future::Future,
};
#[cfg(feature = "std")]
use std::{
    fs, io,
    path::{Path, PathBuf},
};

use crate::{
    common::{
        closure::Closure,
        data::Data,
        effect::{Effect as RaisedEffect, EffectId},
        inject::Inject,
        lambda::Lambda,
        module::Module,
        source::Source,
        span::Span,
        ty::{EffectRow, FieldRow, RowVarId, Ty, TyVarId},
        EffectType,
    },
    compat::*,
    compiler::{
        compile_ast, compile_ast_checked_with_globals_and_effects, syntax::Syntax,
    },
    kernel::{
        ClockMonotonic, ClockNow, Exit, IsTty, OsArgs, OsUid, OsUidInfo, OsUmask, Random, ReadEnv,
    },
    prelude::{build_module_ast_with_full_options, build_source_ast_with_full_options},
    vm::{
        fiber::{Fiber, ResumeSignal, Step, DEFAULT_MAX_FRAMES},
        trace::Trace,
    },
};
#[cfg(feature = "std")]
pub use crate::host_os::{
    current_os_all_uids, current_os_uid, current_os_umask, read_os_csprng_bytes, JailedDirCap,
    MAX_CSPRNG_BYTES,
};
#[cfg(feature = "std")]
use crate::{
    host_os,
    host_term::{PosixTermDriver, TermDriver},
    kernel::{
        self, ClockSleep, CsprngBytes, DirChmod, DirList, DirLstat, DirMkdir, DirMkdirAll,
        DirPathQuery, DirReadBytes, DirReadFile, DirReadlink, DirRemove, DirRemoveAll, DirRename,
        DirSymlink, DirWriteBytes, Exec, ExecInteractive, ExecProc, ExecShell, Flush, FsLstat,
        FsMktempDir, FsStat, MktempDirResult, OsCwd, OsPid, OsWhich, ParMap, ProcError, ProcOutput,
        ReadBytes, ReadFile, ReadLine, ReadStdin, ReadStdinBytes, TcpClose, TcpOpen, TcpTryRead,
        TcpWrite, TermEnterAlt, TermEnterRaw, TermEvent, TermExitAlt, TermExitRaw, TermHideCursor,
        TermReadEvent, TermShowCursor, TermSize, TermWrite, WriteErr,
    },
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
    lambda: Arc<Lambda>,
    expected_globals: Vec<String>,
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
    /// `expected_globals` fingerprint) into deterministic `.kkb` v1 bytes with
    /// a 32-byte FIPS 180-4 SHA-256 integrity trailer.
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        crate::common::bytecode::encode_host_bytecode(&self.lambda, &self.expected_globals)
    }

    /// Decodes, SHA-256 verifies, and runs full bytecode/CFG verification
    /// (`Lambda::verify_detailed`) on `.kkb` v1 bytes into a [`HostBytecode`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let (lambda, expected_globals) = crate::common::bytecode::decode_host_bytecode(bytes)?;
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

/// A named bundle of native Rust functions, typed values, and opaque
/// [`UserDataHandle`](crate::UserDataHandle)s exposed to KikkoScript as a
/// first-class structural module record (`mod-name.fn-name arg`).
#[derive(Debug, Clone)]
pub struct HostModule {
    name: String,
    exports: BTreeMap<String, Data>,
    export_tys: BTreeMap<String, Ty>,
}

impl HostModule {
    /// Creates an empty host module bound under lexical name `name`.
    pub fn new(name: impl Into<String>) -> Self {
        HostModule {
            name: name.into(),
            exports: BTreeMap::new(),
            export_tys: BTreeMap::new(),
        }
    }

    /// Returns the lexical module name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Registers a typed native Rust function on this module.
    ///
    /// # Determinism & Replay Safety
    ///
    /// Like Rust's `unsafe` boundary for memory invariants, `with_fn` is a
    /// **trusted determinism escape hatch**. Closures registered here execute
    /// inline with zero effect suspension and are **invisible** to the effect
    /// type checker and [`EffectTrace`].
    ///
    /// To preserve deterministic execution and [`Host::replay_source`] fidelity,
    /// the caller must guarantee that `func` is referentially transparent
    /// (depends solely on its input `A`, with no wall-clock reads, OS entropy,
    /// ambient IO, or observable mutable host state). Any stateful or
    /// nondeterministic capability should instead be registered as an algebraic
    /// effect via [`Host::on_effect`].
    pub fn with_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        let wrapped = wrap_typed_host_fn(qualified, true, func);
        self.exports.insert(fn_name.clone(), wrapped);
        self.export_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(A::ty()),
                ret: Box::new(R::ty()),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Like [`HostModule::with_fn`], explicitly marking the callback as impure
    /// (stateful or non-parallelizable) so `std.par` / `Host::par_call` reject
    /// passing it across parallel worker threads.
    pub fn with_impure_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        let wrapped = wrap_typed_host_fn(qualified, false, func);
        self.exports.insert(fn_name.clone(), wrapped);
        self.export_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(A::ty()),
                ret: Box::new(R::ty()),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Registers a raw `Data -> Result<Data, String>` native Rust function on
    /// this module (useful for variadic callbacks or inspecting `UserData`).
    ///
    /// # Determinism & Replay Safety
    ///
    /// Same trusted escape-hatch contract as [`Host::with_fn`]: `func` runs
    /// outside [`EffectTrace`] and outside static effect rows. Only register
    /// pure, deterministic functions here; route IO, time, entropy, or mutable
    /// host state through [`Host::on_effect`].
    pub fn with_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        self.exports.insert(fn_name.clone(), Data::host_fn(qualified, func));
        self.export_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(Ty::Var(TyVarId(0))),
                ret: Box::new(Ty::Var(TyVarId(0))),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Like [`HostModule::with_raw_fn`], marking the callback as impure so
    /// `std.par` / `Host::par_call` refuse to invoke it across worker threads.
    pub fn with_impure_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let qualified = format!("{}.{}", self.name, fn_name);
        self.exports
            .insert(fn_name.clone(), Data::impure_host_fn(qualified, func));
        self.export_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(Ty::Var(TyVarId(0))),
                ret: Box::new(Ty::Var(TyVarId(0))),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Registers a serialized Rust value on this module.
    pub fn with_value<T: Inject>(mut self, name: impl Into<String>, value: T) -> Self {
        let key = name.into();
        self.exports.insert(key.clone(), T::serialize(value));
        self.export_tys.insert(key, T::ty());
        self
    }

    /// Registers an opaque `Send + Sync` Rust object on this module.
    ///
    /// # Cross-Process Replay Disclaimer
    ///
    /// Opaque `UserData` handles are process-local `Arc<dyn Any>` pointers and
    /// cannot be serialized across OS processes for offline [`EffectTrace`]
    /// replay. Use plain `Data` identifiers if traces must cross process
    /// boundaries.
    pub fn with_user_data<T: Any + Send + Sync + 'static>(
        mut self,
        name: impl Into<String>,
        value: T,
    ) -> Self {
        let key = name.into();
        self.exports.insert(key.clone(), Data::user_data(value));
        self.export_tys
            .insert(key, Ty::Named(String::from("UserData"), Vec::new()));
        self
    }

    /// Consumes this module into `(name, Data::Record(exports))`.
    pub fn into_binding(self) -> (String, Data) {
        (self.name, Data::record(self.exports))
    }

    fn into_binding_with_ty(self) -> (String, Data, Ty) {
        let ty = Ty::Record(FieldRow::from_fields(self.export_tys, None));
        (self.name, Data::record(self.exports), ty)
    }
}

fn wrap_typed_host_fn<A, R, F>(name: String, is_pure: bool, func: F) -> Data
where
    A: Inject,
    R: Inject,
    F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
{
    let diag_name = name.clone();
    let body = move |raw: Data| {
        // Inspect the static type tag in O(1) without cloning `raw` so uniquely
        // owned `Arc` containers move into `A::deserialize` with zero copies.
        let kind_name = raw.kind_name();
        let arg = A::deserialize(raw).ok_or_else(|| {
            format!(
                "Host function `{}` expected Rust `{}` argument, found `{}`",
                diag_name,
                type_name::<A>(),
                kind_name
            )
        })?;
        let ret = func(arg)?;
        Ok(R::serialize(ret))
    };
    if is_pure {
        Data::host_fn(name, body)
    } else {
        Data::impure_host_fn(name, body)
    }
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

type EffectHandler<'a> =
    Box<dyn FnMut(&mut RaisedEffect) -> Option<Result<ResumeSignal, String>> + 'a>;
type ConditionHandler<'a> =
    Box<dyn FnMut(&RaisedEffect) -> Option<Result<ResumeSignal, String>> + 'a>;
type WarningHandler<'a> = Box<dyn FnMut(&RaisedEffect) -> Result<ResumeSignal, String> + 'a>;

#[cfg(feature = "std")]
#[derive(Debug, Clone, Default)]
enum ExecEnvPolicy {
    /// Default-clean environment (`Command::env_clear`); `Exec-Shell` forwards
    /// only `PATH` while `Exec` and `Exec-Proc` pass zero ambient variables.
    #[default]
    Clear,
    /// Explicitly inherit the full host environment (`Host::with_exec_env_inherit`).
    Inherit,
    AllowKeys(BTreeSet<String>),
    ExplicitMap(BTreeMap<String, String>),
}

#[cfg(feature = "std")]
#[derive(Debug, Clone, Default)]
struct ExecPolicy {
    timeout: Option<std::time::Duration>,
    env: ExecEnvPolicy,
    /// Optional set of canonical root directories that `Exec-Proc` `cwd` is
    /// confined within (`None` = unrestricted real non-symlink directories;
    /// `Some(vec)` = must be strictly inside one of the allowed roots).
    allowed_cwd_roots: Option<Vec<PathBuf>>,
}

/// Returns `true` for dynamic-linker, shell-startup, or runtime code-injection
/// environment variable names that scripts must never supply via `Exec-Proc`.
#[cfg(feature = "std")]
pub(crate) fn is_forbidden_exec_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    upper.starts_with("LD_")
        || upper.starts_with("DYLD_")
        || upper.starts_with("BASH_FUNC_")
        || matches!(
            upper.as_str(),
            "BASH_ENV"
                | "ENV"
                | "IFS"
                | "CDPATH"
                | "GLOBIGNORE"
                | "PS4"
                | "SHELLOPTS"
                | "BASHOPTS"
                | "PERL5OPT"
                | "PERL5LIB"
                | "PYTHONSTARTUP"
                | "PYTHONPATH"
                | "RUBYOPT"
                | "NODE_OPTIONS"
                | "GCONV_PATH"
                | "LOCPATH"
                | "HOSTALIASES"
                | "RES_OPTIONS"
                | "GIT_SSH_COMMAND"
                | "GIT_EXEC_PATH"
                | "GIT_CONFIG_PARAMETERS"
                | "GIT_CONFIG_COUNT"
        )
}

#[cfg(feature = "std")]
fn apply_exec_env(
    cmd: &mut std::process::Command,
    policy: &ExecEnvPolicy,
    keep_path_for_shell: bool,
) {
    match policy {
        ExecEnvPolicy::Clear => {
            cmd.env_clear();
            if keep_path_for_shell {
                if let Some(path) = std::env::var_os("PATH") {
                    cmd.env("PATH", path);
                }
            }
        }
        ExecEnvPolicy::Inherit => {}
        ExecEnvPolicy::AllowKeys(keys) => {
            cmd.env_clear();
            for key in keys {
                if let Some(val) = std::env::var_os(key) {
                    cmd.env(key, val);
                }
            }
        }
        ExecEnvPolicy::ExplicitMap(map) => {
            cmd.env_clear();
            for (k, v) in map {
                cmd.env(k, v);
            }
        }
    }
}

/// Resolves a bare executable name against the host process `PATH` prior to
/// `Command::env_clear()`, so allowlisted programs work on NixOS and hermetic
/// sandboxes (where binaries live outside `/usr/bin`) without leaking the
/// host `PATH` into the child or allowing guest `env` overrides to hijack
/// binary lookup.
#[cfg(feature = "std")]
fn resolve_exec_program(prog: &str) -> PathBuf {
    if !prog.contains('/') && !prog.contains('\\') {
        if let Some(resolved) = crate::host_os::os_which(prog) {
            return PathBuf::from(resolved);
        }
    }
    PathBuf::from(prog)
}

#[cfg(feature = "std")]
fn exec_proc_with_policy(
    req: ExecProc,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<ProcOutput, ProcError> {
    use std::process::Command;

    let Some((prog, args)) = req.argv.split_first() else {
        return Err(ProcError::Denied(
            "Exec-Proc expects a non-empty argv list `[program, ...]`".to_string(),
        ));
    };
    if req.argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
        return Err(ProcError::Denied(
            "Exec-Proc argv contains NUL byte".to_string(),
        ));
    }
    if let Some(allow) = allowlist {
        if !allow.contains(prog) {
            return Err(ProcError::Denied(format!(
                "Exec-Proc access denied: program '{}' is not in allowlist",
                prog
            )));
        }
    }
    let mut c = Command::new(resolve_exec_program(prog));
    c.args(args);
    if let Some(ref cwd) = req.cwd {
        if cwd.bytes().any(|b| b == 0) {
            return Err(ProcError::Denied(
                "Exec-Proc cwd contains NUL byte".to_string(),
            ));
        }
        let cwd_path = Path::new(cwd);
        let lmeta = match fs::symlink_metadata(cwd_path) {
            Ok(m) => m,
            Err(err) => {
                return Err(ProcError::SpawnFailed(format!(
                    "Exec-Proc cwd '{}' unavailable: {}",
                    cwd, err
                )));
            }
        };
        if lmeta.file_type().is_symlink() {
            return Err(ProcError::Denied(format!(
                "Exec-Proc cwd '{}' cannot be a symlink",
                cwd
            )));
        }
        if !lmeta.file_type().is_dir() {
            return Err(ProcError::SpawnFailed(format!(
                "Exec-Proc cwd '{}' is not a directory",
                cwd
            )));
        }
        let canon_cwd = fs::canonicalize(cwd_path).map_err(|err| {
            ProcError::SpawnFailed(format!("Exec-Proc cwd '{}' unavailable: {}", cwd, err))
        })?;
        if let Some(ref roots) = policy.allowed_cwd_roots {
            let permitted = roots.iter().any(|root| {
                fs::canonicalize(root)
                    .map(|canon_root| canon_cwd.starts_with(&canon_root))
                    .unwrap_or(false)
            });
            if !permitted {
                return Err(ProcError::Denied(format!(
                    "Exec-Proc cwd '{}' is outside allowed working directory roots",
                    cwd
                )));
            }
        }
        c.current_dir(&canon_cwd);
    }
    if let Some(ref explicit_env) = req.env {
        match &policy.env {
            ExecEnvPolicy::ExplicitMap(_) => {
                return Err(ProcError::Denied(
                    "Exec-Proc script env overrides are forbidden when host locks an explicit env map"
                        .to_string(),
                ));
            }
            ExecEnvPolicy::AllowKeys(allowed) => {
                for k in explicit_env.keys() {
                    if !allowed.contains(k) {
                        return Err(ProcError::Denied(format!(
                            "Exec-Proc env key '{}' is not in host allowlist",
                            k
                        )));
                    }
                }
            }
            ExecEnvPolicy::Clear | ExecEnvPolicy::Inherit => {}
        }
        for (k, v) in explicit_env {
            if k.is_empty()
                || k.contains('=')
                || k.bytes().any(|b| b == 0)
                || v.bytes().any(|b| b == 0)
            {
                return Err(ProcError::Denied(format!(
                    "Exec-Proc env entry '{}' is invalid",
                    k
                )));
            }
            if is_forbidden_exec_env_key(k) {
                return Err(ProcError::Denied(format!(
                    "Exec-Proc env key '{}' is forbidden by security policy",
                    k
                )));
            }
        }
        c.env_clear();
        for (k, v) in explicit_env {
            c.env(k, v);
        }
    } else {
        apply_exec_env(&mut c, &policy.env, false);
    }
    const MAX_GUEST_PROC_TIMEOUT_MS: u64 = 600_000;
    let effective_timeout = match req.timeout_ms {
        Some(ms) if ms <= 0 => {
            return Err(ProcError::Denied(
                "Exec-Proc timeout-ms must be positive".to_string(),
            ));
        }
        Some(ms) => {
            let guest_dur =
                std::time::Duration::from_millis((ms as u64).min(MAX_GUEST_PROC_TIMEOUT_MS));
            Some(match policy.timeout {
                Some(host_max) => host_max.min(guest_dur),
                None => guest_dur,
            })
        }
        None => policy.timeout,
    };
    crate::kernel::run_proc_bounded_with_timeout(
        &mut c,
        &format!("Exec-Proc `{}`", prog),
        req.stdin.0.as_slice(),
        SANDBOX_MAX_READ_BYTES,
        effective_timeout,
    )
}

#[cfg(feature = "std")]
fn exec_interactive_with_policy(
    req: ExecInteractive,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<i64, ProcError> {
    use std::process::{Command, Stdio};

    let Some((prog, args)) = req.argv.split_first() else {
        return Err(ProcError::Denied(
            "Exec-Interactive expects a non-empty argv list `[program, ...]`".to_string(),
        ));
    };
    if req.argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
        return Err(ProcError::Denied(
            "Exec-Interactive argv contains NUL byte".to_string(),
        ));
    }
    if let Some(allow) = allowlist {
        if !allow.contains(prog) {
            return Err(ProcError::Denied(format!(
                "Exec-Interactive access denied: program '{}' is not in allowlist",
                prog
            )));
        }
    }
    let mut c = Command::new(resolve_exec_program(prog));
    c.args(args);
    if let Some(ref cwd) = req.cwd {
        if cwd.bytes().any(|b| b == 0) {
            return Err(ProcError::Denied(
                "Exec-Interactive cwd contains NUL byte".to_string(),
            ));
        }
        let cwd_path = Path::new(cwd);
        let lmeta = match fs::symlink_metadata(cwd_path) {
            Ok(m) => m,
            Err(err) => {
                return Err(ProcError::SpawnFailed(format!(
                    "Exec-Interactive cwd '{}' unavailable: {}",
                    cwd, err
                )));
            }
        };
        if lmeta.file_type().is_symlink() {
            return Err(ProcError::Denied(format!(
                "Exec-Interactive cwd '{}' cannot be a symlink",
                cwd
            )));
        }
        if !lmeta.file_type().is_dir() {
            return Err(ProcError::SpawnFailed(format!(
                "Exec-Interactive cwd '{}' is not a directory",
                cwd
            )));
        }
        let canon_cwd = fs::canonicalize(cwd_path).map_err(|err| {
            ProcError::SpawnFailed(format!(
                "Exec-Interactive cwd '{}' unavailable: {}",
                cwd, err
            ))
        })?;
        if let Some(ref roots) = policy.allowed_cwd_roots {
            let permitted = roots.iter().any(|root| {
                fs::canonicalize(root)
                    .map(|canon_root| canon_cwd.starts_with(&canon_root))
                    .unwrap_or(false)
            });
            if !permitted {
                return Err(ProcError::Denied(format!(
                    "Exec-Interactive cwd '{}' is outside allowed working directory roots",
                    cwd
                )));
            }
        }
        c.current_dir(&canon_cwd);
    }
    if let Some(ref explicit_env) = req.env {
        match &policy.env {
            ExecEnvPolicy::ExplicitMap(_) => {
                return Err(ProcError::Denied(
                    "Exec-Interactive script env overrides are forbidden when host locks an explicit env map"
                        .to_string(),
                ));
            }
            ExecEnvPolicy::AllowKeys(allowed) => {
                for k in explicit_env.keys() {
                    if !allowed.contains(k) {
                        return Err(ProcError::Denied(format!(
                            "Exec-Interactive env key '{}' is not in host allowlist",
                            k
                        )));
                    }
                }
            }
            ExecEnvPolicy::Clear | ExecEnvPolicy::Inherit => {}
        }
        for (k, v) in explicit_env {
            if k.is_empty()
                || k.contains('=')
                || k.bytes().any(|b| b == 0)
                || v.bytes().any(|b| b == 0)
            {
                return Err(ProcError::Denied(format!(
                    "Exec-Interactive env entry '{}' is invalid",
                    k
                )));
            }
            if is_forbidden_exec_env_key(k) {
                return Err(ProcError::Denied(format!(
                    "Exec-Interactive env key '{}' is forbidden by security policy",
                    k
                )));
            }
        }
        c.env_clear();
        for (k, v) in explicit_env {
            c.env(k, v);
        }
    } else {
        apply_exec_env(&mut c, &policy.env, false);
    }
    let status = c
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|err| {
            ProcError::SpawnFailed(format!("Exec-Interactive `{}` failed to spawn: {}", prog, err))
        })?;
    Ok(status.code().unwrap_or(-1) as i64)
}

#[cfg(feature = "std")]
#[derive(Debug, Clone)]
struct ParPolicy {
    max_threads: Option<usize>,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    /// Live parent fiber remaining budgets published by `run_fiber_inner` /
    /// `run_closure_async` right before invoking `Par-Map`, and debited back
    /// unconditionally upon return (on both success and error).
    active_step_budget: Option<Option<usize>>,
    active_memory_budget: Option<Option<usize>>,
    consumed_steps: usize,
    consumed_bytes: usize,
    /// Out-of-band failure kind (`"Budget"` or `"Resource"`) recorded ONLY by
    /// `Host::with_par` so untrusted scripts can never spoof uncatchable
    /// budget/resource errors via host handler error strings.
    failure_kind: Option<&'static str>,
}

#[cfg(feature = "std")]
impl Default for ParPolicy {
    fn default() -> Self {
        ParPolicy {
            max_threads: None,
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            active_step_budget: None,
            active_memory_budget: None,
            consumed_steps: 0,
            consumed_bytes: 0,
            failure_kind: None,
        }
    }
}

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

#[cfg(feature = "std")]
struct HostStreams<'a> {
    stdout_writer: Option<&'a mut dyn io::Write>,
    stderr_writer: Option<&'a mut dyn io::Write>,
    stdin_reader: Option<&'a mut dyn io::BufRead>,
    stdin_max_bytes: usize,
    term_driver: Option<Box<dyn TermDriver + 'a>>,
}

#[cfg(feature = "std")]
impl<'a> Default for HostStreams<'a> {
    fn default() -> Self {
        Self {
            stdout_writer: None,
            stderr_writer: None,
            stdin_reader: None,
            stdin_max_bytes: SANDBOX_MAX_READ_BYTES,
            term_driver: None,
        }
    }
}

/// Capability-based KikkoScript embedding host and sandbox.
pub struct Host<'a> {
    edition: Edition,
    use_prelude: bool,
    typecheck: bool,
    strict_effects: bool,
    io_registered: bool,
    stderr_registered: bool,
    stdin_registered: bool,
    term_registered: bool,
    exit_registered: bool,
    allow_macros: bool,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    #[cfg(feature = "std")]
    max_parallel_threads: Option<usize>,
    #[cfg(feature = "std")]
    par_policy: Arc<std::sync::Mutex<ParPolicy>>,
    #[cfg(feature = "std")]
    exec_policy: Arc<std::sync::Mutex<ExecPolicy>>,
    #[cfg(feature = "std")]
    streams: Option<Box<HostStreams<'a>>>,
    /// Native host functions, values, `UserData`, and `HostModule`s bound in
    /// lexical scope for every compiled script (sorted deterministically).
    globals: BTreeMap<String, Data>,
    /// Static KikkoScript types for every registered global binding, enforced
    /// at compile time when `self.typecheck` is enabled.
    global_tys: BTreeMap<String, Ty>,
    /// Static `(arg_ty, ret_ty)` signatures for registered host effect handlers,
    /// enforced at compile time on unhandled user-declared effects escaping to
    /// this host.
    effect_sigs: BTreeMap<String, (Ty, Ty)>,
    /// O(1) direct dispatch table for typed `#[derive(Effect)]` handlers.
    named_effect_handlers: HashMap<&'static str, EffectHandler<'a>>,
    /// Fallback handlers covering multiple effects.
    fallback_effect_handlers: Vec<EffectHandler<'a>>,
    condition_handlers: Vec<ConditionHandler<'a>>,
    warning_handler: Option<WarningHandler<'a>>,
}

impl<'a> Default for Host<'a> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> Host<'a> {
    /// Creates a new [`Host`] with the standard prelude enabled, static
    /// Hindley-Milner + effect-row type checking enabled, and zero ambient
    /// host capabilities.
    pub fn new() -> Self {
        Host {
            edition: Edition::default(),
            use_prelude: true,
            typecheck: true,
            strict_effects: false,
            io_registered: false,
            stderr_registered: false,
            stdin_registered: false,
            term_registered: false,
            exit_registered: false,
            allow_macros: true,
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            #[cfg(feature = "std")]
            max_parallel_threads: None,
            #[cfg(feature = "std")]
            par_policy: Arc::new(std::sync::Mutex::new(ParPolicy::default())),
            #[cfg(feature = "std")]
            exec_policy: Arc::new(std::sync::Mutex::new(ExecPolicy::default())),
            #[cfg(feature = "std")]
            streams: None,
            globals: BTreeMap::new(),
            global_tys: BTreeMap::new(),
            effect_sigs: BTreeMap::new(),
            named_effect_handlers: HashMap::new(),
            fallback_effect_handlers: Vec::new(),
            condition_handlers: Vec::new(),
            warning_handler: None,
        }
    }

    #[cfg(feature = "std")]
    fn streams_mut(&mut self) -> &mut HostStreams<'a> {
        self.streams
            .get_or_insert_with(|| Box::new(HostStreams::default()))
    }

    /// Creates a resource-bounded [`Host`] suitable for running untrusted or
    /// plugin scripts, capping VM steps to `step_budget`, call frames to
    /// [`SANDBOX_MAX_FRAMES`], and heap growth to [`SANDBOX_MEMORY_BUDGET`].
    pub fn sandbox(step_budget: usize) -> Self {
        Host::new()
            .with_max_frames(SANDBOX_MAX_FRAMES)
            .with_step_budget(step_budget)
            .with_memory_budget(SANDBOX_MEMORY_BUDGET)
    }

    /// Selects the KikkoScript language [`Edition`] used by this host.
    pub fn with_edition(mut self, edition: Edition) -> Self {
        self.edition = edition;
        self
    }

    /// Returns the currently configured KikkoScript [`Edition`].
    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Enables or disables automatic injection of KikkoScript's standard
    /// prelude (`prelude.kk`). Enabled by default.
    pub fn with_prelude(mut self, enabled: bool) -> Self {
        self.use_prelude = enabled;
        self
    }

    /// Enables or disables static Hindley-Milner + row + effect type checking
    /// prior to bytecode generation. Enabled by default.
    pub fn with_typecheck(mut self, enabled: bool) -> Self {
        self.typecheck = enabled;
        self
    }

    /// When enabled, rejects scripts at compile time if they leave any
    /// algebraic `effect` unhandled at top level that is not registered on this
    /// [`Host`] (via `with_io`, `with_clock`, `on_effect`, etc.).
    pub fn with_strict_effects(mut self, enabled: bool) -> Self {
        self.strict_effects = enabled;
        self
    }

    /// Returns the set of algebraic effect names currently registered on this
    /// [`Host`].
    pub fn registered_effect_names(&self) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = self
            .named_effect_handlers
            .keys()
            .map(|k| (*k).to_string())
            .collect();
        if self.io_registered {
            out.insert("Show".to_string());
            out.insert("Write".to_string());
            out.insert("Flush".to_string());
            out.insert("Exit".to_string());
        }
        if self.stderr_registered {
            out.insert("Write-Err".to_string());
            out.insert("Flush".to_string());
        }
        if self.stdin_registered {
            out.insert("Read-Line".to_string());
            out.insert("Read-Stdin".to_string());
            out.insert("Read-Stdin-Bytes".to_string());
        }
        if self.term_registered {
            for name in [
                "Term-Enter-Raw",
                "Term-Exit-Raw",
                "Term-Enter-Alt",
                "Term-Exit-Alt",
                "Term-Hide-Cursor",
                "Term-Show-Cursor",
                "Term-Size",
                "Term-Write",
                "Term-Read-Event",
            ] {
                out.insert(name.to_string());
            }
        }
        if self.exit_registered {
            out.insert("Exit".to_string());
        }
        out
    }

    fn verify_strict_effects(
        &self,
        inferred: &crate::common::ty::InferredType,
        source: &Arc<Source>,
    ) -> Result<(), HostError> {
        if !self.strict_effects {
            return Ok(());
        }
        let registered = self.registered_effect_names();
        let mut missing: Vec<&str> = Vec::new();
        for tag in &inferred.effects {
            if tag.is_condition() || tag.is_warning() {
                continue;
            }
            if !registered.contains(&tag.name) {
                missing.push(tag.name.as_str());
            }
        }
        if missing.is_empty() {
            Ok(())
        } else {
            Err(HostError::Syntax(Syntax::error(
                &format!(
                    "Unhandled top-level effect(s) not registered on Host: {}",
                    missing.join(", ")
                ),
                &Span::point(source, 0),
            )))
        }
    }

    /// Enables or disables user-defined compile-time `macro` declarations in
    /// guest scripts (built-in prelude macros remain available when prelude is
    /// enabled). Set `false` for untrusted configuration or rule workloads that
    /// should never execute compile-time macro code.
    pub fn with_macros(mut self, enabled: bool) -> Self {
        self.allow_macros = enabled;
        self
    }

    /// Sets the maximum non-tail call-frame depth for executed fibers.
    pub fn with_max_frames(mut self, max_frames: usize) -> Self {
        self.max_frames = max_frames;
        #[cfg(feature = "std")]
        if let Ok(mut p) = self.par_policy.lock() {
            p.max_frames = max_frames;
        }
        self
    }

    /// Sets a deterministic VM instruction step budget per script invocation.
    pub fn with_step_budget(mut self, step_budget: usize) -> Self {
        self.step_budget = Some(step_budget);
        #[cfg(feature = "std")]
        if let Ok(mut p) = self.par_policy.lock() {
            p.step_budget = Some(step_budget);
        }
        self
    }

    /// Sets a cumulative heap allocation budget (in bytes) per script invocation.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.memory_budget = Some(bytes);
        #[cfg(feature = "std")]
        if let Ok(mut p) = self.par_policy.lock() {
            p.memory_budget = Some(bytes);
        }
        self
    }

    /// Caps the maximum number of OS worker threads spawned by [`Host::par_call`]
    /// and [`Host::with_par`] (`std.par.{ par-map, par-filter, par-flat-map }`).
    /// Values below `1` are clamped to `1`. Defaults to
    /// `std::thread::available_parallelism()`.
    #[cfg(feature = "std")]
    pub fn with_max_parallel_threads(mut self, max_threads: usize) -> Self {
        let clamped = max_threads.max(1);
        self.max_parallel_threads = Some(clamped);
        if let Ok(mut p) = self.par_policy.lock() {
            p.max_threads = Some(clamped);
        }
        self
    }

    /// Registers a typed native Rust function callable directly inline from
    /// KikkoScript (`name arg`) with zero effect-suspension overhead.
    ///
    /// # Determinism & Replay Safety
    ///
    /// `with_fn` is a **trusted determinism escape hatch**, analogous in discipline
    /// to Rust's `unsafe` boundary for memory safety:
    ///
    /// - Calls to `func` execute directly in Rust without yielding an algebraic
    ///   effect, so they are **not recorded** in [`EffectTrace`] and **not
    ///   tracked** in KikkoScript's static `can ...` effect rows.
    /// - If `func` reads wall-clock time, OS randomness, environment variables,
    ///   filesystem/network state, or interior-mutable host state (`Atomic*`,
    ///   `Mutex`), deterministic replay via [`Host::replay_source`] is silently
    ///   broken.
    /// - Only register **pure, referentially transparent** Rust functions here
    ///   (math, hashing, compression, parsing). Register any IO, time, RNG, or
    ///   stateful host capability as an algebraic effect via [`Host::on_effect`].
    pub fn with_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let wrapped = wrap_typed_host_fn(fn_name.clone(), true, func);
        self.globals.insert(fn_name.clone(), wrapped);
        self.global_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(A::ty()),
                ret: Box::new(R::ty()),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Like [`Host::with_fn`], explicitly marking the callback as impure so
    /// `std.par` / `Host::par_call` reject invoking it across parallel worker
    /// threads.
    pub fn with_impure_fn<A, R, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        A: Inject,
        R: Inject,
        F: Fn(A) -> Result<R, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        let wrapped = wrap_typed_host_fn(fn_name.clone(), false, func);
        self.globals.insert(fn_name.clone(), wrapped);
        self.global_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(A::ty()),
                ret: Box::new(R::ty()),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Registers a raw `Data -> Result<Data, String>` native Rust callback
    /// callable inline from KikkoScript.
    ///
    /// # Determinism & Replay Safety
    ///
    /// Same trusted determinism escape-hatch contract as [`Host::with_fn`]:
    /// `func` bypasses [`EffectTrace`] and static effect rows. Register only
    /// pure deterministic helpers here; use [`Host::on_effect`] for any
    /// stateful or nondeterministic host capability.
    pub fn with_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        self.globals
            .insert(fn_name.clone(), Data::host_fn(fn_name.clone(), func));
        self.global_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(Ty::Var(TyVarId(0))),
                ret: Box::new(Ty::Var(TyVarId(0))),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Like [`Host::with_raw_fn`], marking the callback as impure so `std.par`
    /// and `Host::par_call` refuse to invoke it across parallel workers.
    pub fn with_impure_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        self.globals
            .insert(fn_name.clone(), Data::impure_host_fn(fn_name.clone(), func));
        self.global_tys.insert(
            fn_name,
            Ty::Function {
                arg: Box::new(Ty::Var(TyVarId(0))),
                ret: Box::new(Ty::Var(TyVarId(0))),
                effect: EffectRow::Var(RowVarId(0)),
            },
        );
        self
    }

    /// Injects a serialized Rust value as a lexical global binding visible to
    /// scripts compiled by this host.
    pub fn with_value<T: Inject>(mut self, name: impl Into<String>, value: T) -> Self {
        let key = name.into();
        self.globals.insert(key.clone(), T::serialize(value));
        self.global_tys.insert(key, T::ty());
        self
    }

    /// Injects an opaque `Send + Sync` Rust object (`DBPool`, `Regex`, etc.)
    /// as a lexical global binding visible to scripts compiled by this host.
    ///
    /// # Cross-Process Replay Disclaimer
    ///
    /// Opaque `UserData` handles are process-local `Arc<dyn Any>` pointers:
    /// in-process [`Host::replay_source`] works cleanly, but traces containing
    /// `UserData` cannot be serialized and replayed in a different OS process.
    pub fn with_user_data<T: Any + Send + Sync + 'static>(
        mut self,
        name: impl Into<String>,
        value: T,
    ) -> Self {
        let key = name.into();
        self.globals.insert(key.clone(), Data::user_data(value));
        self.global_tys
            .insert(key, Ty::Named(String::from("UserData"), Vec::new()));
        self
    }

    /// Registers a grouped [`HostModule`] bundle, exposing its native functions
    /// and values as `<module-name>.<item-name>` in KikkoScript.
    pub fn with_module(mut self, module: HostModule) -> Self {
        let (name, record, ty) = module.into_binding_with_ty();
        self.globals.insert(name.clone(), record);
        self.global_tys.insert(name, ty);
        self
    }

    /// Grants the standard kernel IO effects (`Write`, `Show`, `Choice`,
    /// `Flush`), routing `Write` payloads into `writer`.
    #[cfg(feature = "std")]
    pub fn with_io(mut self, writer: &'a mut dyn io::Write) -> Self {
        self.io_registered = true;
        self.streams_mut().stdout_writer = Some(writer);
        self.effect_sigs
            .insert(String::from("Write"), (Data::ty(), Ty::Unit));
        self.effect_sigs
            .insert(String::from("Show"), (Data::ty(), Ty::Unit));
        self.effect_sigs.insert(
            String::from("Choice"),
            (crate::kernel::Choice::ty(), Data::ty()),
        );
        self
    }

    /// Grants standard error output (`Write-Err`) and `Flush` routing into
    /// `writer` (bounded per write by `MAX_EXEC_OUTPUT_BYTES`).
    #[cfg(feature = "std")]
    pub fn with_stderr(mut self, writer: &'a mut dyn io::Write) -> Self {
        self.stderr_registered = true;
        self.streams_mut().stderr_writer = Some(writer);
        self
    }

    /// Grants bounded standard input reading (`Read-Line`, `Read-Stdin`,
    /// `Read-Stdin-Bytes`), capped at [`SANDBOX_MAX_READ_BYTES`] bytes per read.
    #[cfg(feature = "std")]
    pub fn with_stdin(self, reader: &'a mut dyn io::BufRead) -> Self {
        self.with_stdin_max_bytes(reader, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_stdin`], with an explicit per-read byte cap.
    #[cfg(feature = "std")]
    pub fn with_stdin_max_bytes(
        mut self,
        reader: &'a mut dyn io::BufRead,
        max_bytes: usize,
    ) -> Self {
        self.stdin_registered = true;
        let s = self.streams_mut();
        s.stdin_reader = Some(reader);
        s.stdin_max_bytes = max_bytes;
        self
    }

    /// Explicitly marks `Exit` as an allowed top-level effect when
    /// `with_strict_effects(true)` is enabled.
    pub fn with_exit(mut self) -> Self {
        self.exit_registered = true;
        self
    }

    /// Grants the script argument vector (`Os-Args`, backing `std.os.args` and
    /// `std.cli.parse-env-args`). Works in both `std` and `#![no_std]` hosts.
    pub fn with_args<I, S>(self, args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let argv: Vec<String> = args.into_iter().map(Into::into).collect();
        self.on_builtin_effect::<OsArgs, Vec<String>, _>(
            crate::common::effect::OS_ARGS_EFFECT_ID,
            move |OsArgs(())| Ok(argv.clone()),
        )
    }

    /// Grants deterministic `Is-Tty` responses (`:stdin`, `:stdout`, `:stderr`)
    /// for offline CLI/TUI testing (works in both `std` and `#![no_std]`).
    pub fn with_is_tty(self, stdin: bool, stdout: bool, stderr: bool) -> Self {
        self.on_builtin_effect::<IsTty, bool, _>(
            crate::common::effect::IS_TTY_EFFECT_ID,
            move |IsTty(stream)| match stream {
                Data::Keyword(ref k) if k.as_str() == "stdin" => Ok(stdin),
                Data::Keyword(ref k) if k.as_str() == "stdout" => Ok(stdout),
                Data::Keyword(ref k) if k.as_str() == "stderr" => Ok(stderr),
                other => Err(format!(
                    "Is-Tty expects `:stdin`, `:stdout`, or `:stderr`, found `{}`",
                    other.format_preview(64)
                )),
            },
        )
    }

    /// Grants live TTY detection (`Is-Tty`) using `std::io::IsTerminal`.
    #[cfg(feature = "std")]
    pub fn with_real_tty(self) -> Self {
        self.on_builtin_effect::<IsTty, bool, _>(
            crate::common::effect::IS_TTY_EFFECT_ID,
            |IsTty(stream)| match stream {
                Data::Keyword(ref k) => host_os::is_stream_tty(k.as_str()),
                other => Err(format!(
                    "Is-Tty expects `:stdin`, `:stdout`, or `:stderr`, found `{}`",
                    other.format_preview(64)
                )),
            },
        )
    }

    /// Grants capability-gated bounded wall-clock sleep (`Clock-Sleep`), capped
    /// at 60,000 ms (60 seconds) per call.
    #[cfg(feature = "std")]
    pub fn with_clock_sleep(self) -> Self {
        self.with_clock_sleep_max_ms(60_000)
    }

    /// Like [`Host::with_clock_sleep`], with an explicit per-call maximum sleep
    /// duration in milliseconds.
    #[cfg(feature = "std")]
    pub fn with_clock_sleep_max_ms(self, max_ms: u64) -> Self {
        self.on_builtin_effect::<ClockSleep, (), _>(
            crate::common::effect::CLOCK_SLEEP_EFFECT_ID,
            move |ClockSleep(ms)| {
                if ms <= 0 {
                    return Ok(());
                }
                let req = ms as u64;
                if req > max_ms {
                    return Err(format!(
                        "Clock-Sleep duration {} ms exceeds host maximum of {} ms",
                        req, max_ms
                    ));
                }
                std::thread::sleep(std::time::Duration::from_millis(req));
                Ok(())
            },
        )
    }

    /// Grants process ID inspection (`Os-Pid`, backing `std.os.pid`).
    #[cfg(feature = "std")]
    pub fn with_os_pid(self) -> Self {
        self.on_builtin_effect::<OsPid, i64, _>(
            crate::common::effect::OS_PID_EFFECT_ID,
            |OsPid(())| Ok(std::process::id() as i64),
        )
    }

    /// Grants current working directory queries (`Os-Cwd`, backing `std.os.cwd`).
    #[cfg(feature = "std")]
    pub fn with_os_cwd(self) -> Self {
        self.on_builtin_effect::<OsCwd, Result<String, String>, _>(
            crate::common::effect::OS_CWD_EFFECT_ID,
            |OsCwd(())| {
                Ok(std::env::current_dir()
                    .map(|p| p.to_string_lossy().into_owned())
                    .map_err(|e| format!("Os-Cwd error: {}", e)))
            },
        )
    }

    /// Grants `PATH` executable lookups (`Os-Which`, backing `std.os.which`).
    #[cfg(feature = "std")]
    pub fn with_os_which(self) -> Self {
        self.on_builtin_effect::<OsWhich, Option<String>, _>(
            crate::common::effect::OS_WHICH_EFFECT_ID,
            |OsWhich(prog)| Ok(host_os::os_which(&prog)),
        )
    }

    /// Grants terminal/TUI capabilities (`Term-*`, backing `std.term`) using an
    /// explicit [`TermDriver`] backend (such as [`MockTermDriver`](crate::MockTermDriver)
    /// for headless deterministic testing or [`PosixTermDriver`] for real TTYs).
    #[cfg(feature = "std")]
    pub fn with_term_driver(mut self, driver: Box<dyn TermDriver + 'a>) -> Self {
        self.term_registered = true;
        self.streams_mut().term_driver = Some(driver);
        self
    }

    /// Grants live POSIX terminal/TUI capabilities (`Term-*`, backing `std.term`)
    /// via the zero-dependency safe-Rust [`PosixTermDriver`].
    #[cfg(feature = "std")]
    pub fn with_posix_term(self) -> Self {
        self.with_term_driver(Box::new(PosixTermDriver::new()))
    }

    /// Grants a deterministic seedable `Random` host capability (`effect Random`;
    /// calling `Random ()` yields repeatable non-negative `Int`s via SplitMix64).
    ///
    /// Security note: SplitMix64 is deterministic and **not** cryptographically
    /// secure. Never use `Random` backed by `with_seed` for session tokens,
    /// nonces, secret keys, or security-sensitive identifiers.
    pub fn with_seed(self, seed: u64) -> Self {
        let mut state = seed;
        self.on_effect::<Random, i64, _>(move |Random(())| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            Ok((z & (i64::MAX as u64)) as i64)
        })
    }

    /// Grants capability-gated wall-clock (`Clock-Now`) and monotonic elapsed
    /// (`Clock-Monotonic`) time effects backed by `std::time` (milliseconds).
    /// Never enabled by default on `Host::new()` or `Host::sandbox()`.
    #[cfg(feature = "std")]
    pub fn with_clock(self) -> Self {
        use std::time::{Instant, SystemTime, UNIX_EPOCH};

        let start = Instant::now();
        self.on_effect::<ClockNow, i64, _>(move |ClockNow(())| {
            let ms = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_millis().min(i64::MAX as u128) as i64)
                .unwrap_or(0);
            Ok(ms)
        })
        .on_effect::<ClockMonotonic, i64, _>(move |ClockMonotonic(())| {
            let ms = start.elapsed().as_millis().min(i64::MAX as u128) as i64;
            Ok(ms)
        })
    }

    /// Grants deterministic, replayable `Clock-Now` and `Clock-Monotonic`
    /// capabilities returning fixed millisecond timestamps (works in `#![no_std]`).
    pub fn with_fixed_clock(self, epoch_ms: i64, mono_ms: i64) -> Self {
        self.on_effect::<ClockNow, i64, _>(move |ClockNow(())| Ok(epoch_ms))
            .on_effect::<ClockMonotonic, i64, _>(move |ClockMonotonic(())| Ok(mono_ms))
    }

    /// Grants sandboxed, read-only `Read-Env` lookups backed strictly by the
    /// explicit `env` allowlist map (returns `Some value` or `None` to scripts;
    /// never reads ambient process environment variables).
    pub fn with_env_map(self, env: BTreeMap<String, String>) -> Self {
        self.on_effect::<ReadEnv, Option<String>, _>(move |ReadEnv(key)| {
            Ok(env.get(&key).cloned())
        })
    }

    /// Grants sandboxed, read-only `Read-File`, `Read-Bytes`, and `Fs-Lstat`
    /// access jailed strictly within `root_dir`, enforcing
    /// [`SANDBOX_MAX_READ_BYTES`] and rejecting symlinks escaping `root_dir`,
    /// directories, FIFOs, sockets, and device nodes.
    #[cfg(feature = "std")]
    pub fn with_read_root(self, root_dir: impl AsRef<Path>) -> Self {
        self.with_read_root_max_bytes(root_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_read_root`], with an explicit maximum readable file
    /// size in bytes. Grants `Read-File` (`String`), `Read-Bytes` (raw
    /// non-UTF-8 `Bytes`), and `Fs-Lstat` (symlink-safe metadata).
    #[cfg(feature = "std")]
    pub fn with_read_root_max_bytes(
        self,
        root_dir: impl AsRef<Path>,
        max_bytes: usize,
    ) -> Self {
        let root_str: PathBuf = root_dir.as_ref().to_path_buf();
        let pinned_root = host_os::pin_root_dev_ino(&root_str);
        let root_bytes: PathBuf = root_str.clone();
        let root_lstat: PathBuf = root_str.clone();
        self.on_effect::<ReadFile, Result<String, String>, _>(move |ReadFile(rel)| {
            match host_os::read_jailed_bytes_pinned(&root_str, pinned_root, &rel, max_bytes) {
                Ok(buf) => match String::from_utf8(buf) {
                    Ok(contents) => Ok(Ok(contents)),
                    Err(err) => Ok(Err(format!("Invalid UTF-8 in '{}': {}", rel, err))),
                },
                Err(msg) => Ok(Err(msg)),
            }
        })
        .on_builtin_effect::<ReadBytes, Result<crate::common::data::Bytes, String>, _>(
            crate::common::effect::READ_BYTES_EFFECT_ID,
            move |ReadBytes(rel)| {
                match host_os::read_jailed_bytes_pinned(&root_bytes, pinned_root, &rel, max_bytes) {
                    Ok(buf) => Ok(Ok(crate::common::data::Bytes(buf))),
                    Err(msg) => Ok(Err(msg)),
                }
            },
        )
        .on_builtin_effect::<FsLstat, Result<FsStat, String>, _>(
            crate::common::effect::FS_LSTAT_EFFECT_ID,
            move |FsLstat(rel)| Ok(host_os::lstat_jailed_pinned(&root_lstat, pinned_root, &rel)),
        )
    }

    /// Registers the jailed `Dir-Cap` effect handlers (`Dir-Read-File`,
    /// `Dir-Read-Bytes`, `Dir-Write-Bytes`, `Dir-Lstat`, `Dir-List`,
    /// `Dir-Mkdir`, `Dir-Chmod`, `Dir-Remove`). Called automatically by
    /// [`Host::with_ro_dir`], [`Host::with_rw_dir`], and [`Host::with_mktemp_dir`].
    #[cfg(feature = "std")]
    pub fn with_dir_cap_handlers(self) -> Self {
        use crate::common::effect as eff_ids;
        self.on_builtin_effect::<DirReadFile, Result<String, String>, _>(
            eff_ids::DIR_READ_FILE_EFFECT_ID,
            |DirReadFile { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match host_os::read_jailed_bytes_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    cap.max_read_bytes,
                ) {
                    Ok(buf) => match String::from_utf8(buf) {
                        Ok(s) => Ok(Ok(s)),
                        Err(err) => Ok(Err(format!("Invalid UTF-8 in '{}': {}", path, err))),
                    },
                    Err(e) => Ok(Err(e)),
                }
            },
        )
        .on_builtin_effect::<DirReadBytes, Result<crate::common::data::Bytes, String>, _>(
            eff_ids::DIR_READ_BYTES_EFFECT_ID,
            |DirReadBytes { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match host_os::read_jailed_bytes_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                    cap.max_read_bytes,
                ) {
                    Ok(buf) => Ok(Ok(crate::common::data::Bytes(buf))),
                    Err(e) => Ok(Err(e)),
                }
            },
        )
        .on_builtin_effect::<DirWriteBytes, Result<(), String>, _>(
            eff_ids::DIR_WRITE_BYTES_EFFECT_ID,
            |DirWriteBytes {
                 dir,
                 path,
                 data,
                 mode,
             }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::write_jailed_bytes(
                    cap,
                    &path,
                    data.0.as_slice(),
                    mode,
                ))
            },
        )
        .on_builtin_effect::<DirLstat, Result<FsStat, String>, _>(
            eff_ids::DIR_LSTAT_EFFECT_ID,
            |DirLstat { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::lstat_jailed_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirList, Result<Vec<String>, String>, _>(
            eff_ids::DIR_LIST_EFFECT_ID,
            |DirList { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::list_jailed_dir_pinned(
                    &cap.root,
                    cap.root_dev_ino,
                    &path,
                ))
            },
        )
        .on_builtin_effect::<DirMkdir, Result<(), String>, _>(
            eff_ids::DIR_MKDIR_EFFECT_ID,
            |DirMkdir { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::mkdir_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirChmod, Result<(), String>, _>(
            eff_ids::DIR_CHMOD_EFFECT_ID,
            |DirChmod { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::chmod_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirRemove, Result<(), String>, _>(
            eff_ids::DIR_REMOVE_EFFECT_ID,
            |DirRemove { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::remove_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirPathQuery, Result<String, String>, _>(
            eff_ids::DIR_PATH_QUERY_EFFECT_ID,
            |DirPathQuery(dir)| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                match fs::canonicalize(&cap.root) {
                    Ok(p) => Ok(Ok(p.to_string_lossy().into_owned())),
                    Err(_) => Ok(Ok(cap.root.to_string_lossy().into_owned())),
                }
            },
        )
        .on_builtin_effect::<DirMkdirAll, Result<(), String>, _>(
            eff_ids::DIR_MKDIR_ALL_EFFECT_ID,
            |DirMkdirAll { dir, path, mode }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::mkdir_all_jailed(cap, &path, mode))
            },
        )
        .on_builtin_effect::<DirRemoveAll, Result<(), String>, _>(
            eff_ids::DIR_REMOVE_ALL_EFFECT_ID,
            |DirRemoveAll { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::remove_all_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirSymlink, Result<(), String>, _>(
            eff_ids::DIR_SYMLINK_EFFECT_ID,
            |DirSymlink {
                 dir,
                 target,
                 link_path,
             }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::symlink_jailed(cap, &target, &link_path))
            },
        )
        .on_builtin_effect::<DirReadlink, Result<String, String>, _>(
            eff_ids::DIR_READLINK_EFFECT_ID,
            |DirReadlink { dir, path }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::readlink_jailed(cap, &path))
            },
        )
        .on_builtin_effect::<DirRename, Result<(), String>, _>(
            eff_ids::DIR_RENAME_EFFECT_ID,
            |DirRename { dir, from, to }| {
                let cap = match host_os::downcast_dir_cap(&dir) {
                    Ok(c) => c,
                    Err(e) => return Ok(Err(e)),
                };
                Ok(host_os::rename_jailed(cap, &from, &to))
            },
        )
    }

    /// Binds a jailed read-only directory capability (`Dir-Cap`) as lexical
    /// global `name` and enables `Dir-*` effects (all mutating operations fail
    /// closed on read-only handles).
    #[cfg(feature = "std")]
    pub fn with_ro_dir(self, name: impl Into<String>, root_dir: impl AsRef<Path>) -> Self {
        self.with_ro_dir_max_bytes(name, root_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_ro_dir`], with an explicit per-file read byte limit.
    #[cfg(feature = "std")]
    pub fn with_ro_dir_max_bytes(
        self,
        name: impl Into<String>,
        root_dir: impl AsRef<Path>,
        max_read_bytes: usize,
    ) -> Self {
        let cap = JailedDirCap::read_only(root_dir.as_ref().to_path_buf(), max_read_bytes);
        self.with_user_data(name, cap).with_dir_cap_handlers()
    }

    /// Binds a jailed read-write directory capability (`Dir-Cap`) as lexical
    /// global `name` and enables `Dir-*` effects.
    #[cfg(feature = "std")]
    pub fn with_rw_dir(self, name: impl Into<String>, root_dir: impl AsRef<Path>) -> Self {
        self.with_rw_dir_max_bytes(
            name,
            root_dir,
            SANDBOX_MAX_READ_BYTES,
            SANDBOX_MAX_READ_BYTES,
        )
    }

    /// Like [`Host::with_rw_dir`], with explicit per-file read and write byte limits.
    #[cfg(feature = "std")]
    pub fn with_rw_dir_max_bytes(
        self,
        name: impl Into<String>,
        root_dir: impl AsRef<Path>,
        max_read_bytes: usize,
        max_write_bytes: usize,
    ) -> Self {
        let cap = JailedDirCap::read_write(
            root_dir.as_ref().to_path_buf(),
            max_read_bytes,
            max_write_bytes,
        );
        self.with_user_data(name, cap).with_dir_cap_handlers()
    }

    /// Grants OS CSPRNG bytes (`effect Csprng-Bytes`, `Int -> Result Bytes String`),
    /// backed by verified character device `/dev/urandom` on Unix and bounded
    /// to 64 KiB per call. Strictly separate from deterministic SplitMix64 `Random`.
    #[cfg(feature = "std")]
    pub fn with_csprng(self) -> Self {
        self.on_builtin_effect::<CsprngBytes, Result<crate::common::data::Bytes, String>, _>(
            crate::common::effect::CSPRNG_BYTES_EFFECT_ID,
            |CsprngBytes(n)| Ok(host_os::read_os_csprng_bytes(n)),
        )
    }

    /// Grants fork-free process identity queries (`Os-Uid` returning
    /// `{ uid, euid }` and `Os-Umask` returning octal umask bits).
    #[cfg(feature = "std")]
    pub fn with_os_uid(self) -> Self {
        self.on_builtin_effect::<OsUid, Result<OsUidInfo, String>, _>(
            crate::common::effect::OS_UID_EFFECT_ID,
            |OsUid(())| Ok(host_os::current_os_uid()),
        )
        .on_builtin_effect::<OsUmask, Result<i64, String>, _>(
            crate::common::effect::OS_UMASK_EFFECT_ID,
            |OsUmask(())| Ok(host_os::current_os_umask()),
        )
    }

    /// Grants deterministic fixed `Os-Uid` and `Os-Umask` values for testing
    /// non-root refusal logic offline.
    pub fn with_fixed_uid(self, uid: i64, euid: i64, umask: i64) -> Self {
        self.on_builtin_effect::<OsUid, Result<OsUidInfo, String>, _>(
            crate::common::effect::OS_UID_EFFECT_ID,
            move |OsUid(())| Ok(Ok(OsUidInfo { uid, euid })),
        )
        .on_builtin_effect::<OsUmask, Result<i64, String>, _>(
            crate::common::effect::OS_UMASK_EFFECT_ID,
            move |OsUmask(())| Ok(Ok(umask)),
        )
    }

    /// Grants atomic `0o700` temporary directory creation (`Fs-Mktemp-Dir`)
    /// strictly confined under `base_dir`, returning `{ path, dir }` with a
    /// live jailed read-write `Dir-Cap` handle. Capped at 64 created temp dirs
    /// per [`Host`] to prevent disk/inode exhaustion.
    #[cfg(feature = "std")]
    pub fn with_mktemp_dir(self, base_dir: impl AsRef<Path>) -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        const MAX_MKTEMP_DIRS_PER_HOST: usize = 64;
        let base = base_dir.as_ref().to_path_buf();
        let created = Arc::new(AtomicUsize::new(0));
        self.on_builtin_effect::<FsMktempDir, Result<MktempDirResult, String>, _>(
            crate::common::effect::FS_MKTEMP_DIR_EFFECT_ID,
            move |FsMktempDir(prefix)| {
                let prev = created.fetch_add(1, Ordering::AcqRel);
                if prev >= MAX_MKTEMP_DIRS_PER_HOST {
                    created.fetch_sub(1, Ordering::AcqRel);
                    return Ok(Err(format!(
                        "Fs-Mktemp-Dir limit ({}) exceeded on this host",
                        MAX_MKTEMP_DIRS_PER_HOST
                    )));
                }
                let res = host_os::create_mktemp_dir(
                    &base,
                    &prefix,
                    SANDBOX_MAX_READ_BYTES,
                    SANDBOX_MAX_READ_BYTES,
                );
                if res.is_err() {
                    created.fetch_sub(1, Ordering::AcqRel);
                }
                Ok(res)
            },
        )
        .with_dir_cap_handlers()
    }

    /// Explicitly forbids `Exec-Shell` (`qx`/`qqx`), failing closed even if
    /// another builder previously enabled shell execution.
    #[cfg(feature = "std")]
    pub fn with_forbid_shell(self) -> Self {
        self.on_effect::<ExecShell, String, _>(|_| {
            Err("Exec-Shell is explicitly forbidden by host policy".to_string())
        })
    }

    /// Explicitly forbids all TCP network effects (`Tcp-Open`, `Tcp-Write`,
    /// `Tcp-Try-Read`, `Tcp-Close`), failing closed even if another builder
    /// previously enabled TCP access.
    #[cfg(feature = "std")]
    pub fn with_forbid_net(self) -> Self {
        self.on_effect::<TcpOpen, Result<crate::common::data::UserDataHandle, String>, _>(|_| {
            Err("Network access (Tcp-Open) is explicitly forbidden by host policy".to_string())
        })
        .on_effect::<TcpWrite, Result<i64, String>, _>(|_| {
            Err("Network access (Tcp-Write) is explicitly forbidden by host policy".to_string())
        })
        .on_effect::<TcpTryRead, Data, _>(|_| {
            Err("Network access (Tcp-Try-Read) is explicitly forbidden by host policy".to_string())
        })
        .on_effect::<TcpClose, (), _>(|_| {
            Err("Network access (Tcp-Close) is explicitly forbidden by host policy".to_string())
        })
    }

    /// Grants capability-gated non-blocking TCP socket effects (`Tcp-Open`,
    /// `Tcp-Write`, `Tcp-Try-Read`, `Tcp-Close`) restricted strictly to hosts
    /// in `allowed_hosts` (e.g. `["127.0.0.1", "localhost"]`).
    ///
    /// Each open socket is wrapped in an opaque [`UserDataHandle`] owned by the
    /// guest fiber rather than stored in a `Host`-scoped table. Dropping the
    /// fiber (including on `Budget` exhaustion when untrusted `defer` blocks
    /// are skipped) immediately closes the OS `TcpStream` via Rust RAII and
    /// releases its slot toward the concurrent socket cap.
    ///
    /// Sockets are opened with `set_nonblocking(true)` so `Tcp-Try-Read`
    /// returns `Tcp-Would-Block ()` immediately without blocking the fiber,
    /// enabling cooperative multiplexing inside `std.concurrency.scope` with
    /// zero `unsafe` code and zero external dependencies.
    ///
    /// # Cross-Process Replay Disclaimer
    ///
    /// `Tcp-Open` returns a process-local [`UserDataHandle`]. In-process
    /// record/replay via [`Host::eval_source_recorded`] + [`Host::replay_source`]
    /// works cleanly, but traces holding raw `UserDataHandle` socket objects
    /// cannot be serialized across separate OS processes.
    #[cfg(feature = "std")]
    pub fn with_tcp_allowlist<I, S>(self, allowed_hosts: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.with_tcp_policy(
            allowed_hosts
                .into_iter()
                .map(|h| (h.into().trim().to_ascii_lowercase(), None))
                .collect(),
        )
    }

    /// Like [`Host::with_tcp_allowlist`], restricting outbound TCP connections
    /// to explicit `(host, port)` allowlist pairs.
    #[cfg(feature = "std")]
    pub fn with_tcp_host_port_allowlist<I, S>(self, allowed_endpoints: I) -> Self
    where
        I: IntoIterator<Item = (S, u16)>,
        S: Into<String>,
    {
        self.with_tcp_policy(
            allowed_endpoints
                .into_iter()
                .map(|(h, p)| (h.into().trim().to_ascii_lowercase(), Some(p)))
                .collect(),
        )
    }

    #[cfg(feature = "std")]
    fn with_tcp_policy(self, allowed_rules: Vec<(String, Option<u16>)>) -> Self {
        use crate::common::data::UserDataHandle;
        use std::{
            io::{Read, Write},
            net::{TcpStream, ToSocketAddrs},
            sync::{
                atomic::{AtomicBool, AtomicUsize, Ordering},
                mpsc, Mutex,
            },
            time::Duration,
        };

        const MAX_SOCKETS: usize = 64;
        const DNS_TIMEOUT: Duration = Duration::from_secs(2);
        const CONNECT_TIMEOUT: Duration = Duration::from_millis(500);
        const MAX_READ_CHUNK: usize = 65_536;

        struct ManagedTcpSocket {
            stream: Mutex<Option<TcpStream>>,
            active_sockets: Arc<AtomicUsize>,
            slot_held: AtomicBool,
        }

        impl ManagedTcpSocket {
            fn close_now(&self) {
                {
                    let mut guard = self.stream.lock().unwrap_or_else(|e| e.into_inner());
                    let _ = guard.take();
                }
                if self.slot_held.swap(false, Ordering::AcqRel) {
                    self.active_sockets.fetch_sub(1, Ordering::AcqRel);
                }
            }
        }

        impl Drop for ManagedTcpSocket {
            fn drop(&mut self) {
                self.close_now();
            }
        }

        struct SlotReservation {
            active_sockets: Arc<AtomicUsize>,
            armed: bool,
        }

        impl SlotReservation {
            fn try_acquire(active_sockets: &Arc<AtomicUsize>) -> Option<Self> {
                let mut cur = active_sockets.load(Ordering::Acquire);
                loop {
                    if cur >= MAX_SOCKETS {
                        return None;
                    }
                    match active_sockets.compare_exchange_weak(
                        cur,
                        cur + 1,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            return Some(SlotReservation {
                                active_sockets: Arc::clone(active_sockets),
                                armed: true,
                            });
                        }
                        Err(actual) => cur = actual,
                    }
                }
            }

            fn into_socket(mut self, stream: TcpStream) -> ManagedTcpSocket {
                self.armed = false;
                ManagedTcpSocket {
                    stream: Mutex::new(Some(stream)),
                    active_sockets: Arc::clone(&self.active_sockets),
                    slot_held: AtomicBool::new(true),
                }
            }
        }

        impl Drop for SlotReservation {
            fn drop(&mut self) {
                if self.armed {
                    self.active_sockets.fetch_sub(1, Ordering::AcqRel);
                }
            }
        }

        let rules: Arc<Vec<(String, Option<u16>)>> = Arc::new(allowed_rules);
        let active_sockets: Arc<AtomicUsize> = Arc::new(AtomicUsize::new(0));

        let allow_open = Arc::clone(&rules);
        let active_open = Arc::clone(&active_sockets);

        let mut host = self
            .on_effect::<TcpOpen, Result<UserDataHandle, String>, _>(
            move |TcpOpen { host, port }| {
                if !(1..=65535).contains(&port) {
                    return Ok(Err(format!("Invalid TCP port {}", port)));
                }
                let port_u16 = port as u16;
                let norm = host.trim().to_ascii_lowercase();
                let permitted = allow_open.iter().any(|(h, p_opt)| {
                    *h == norm && p_opt.is_none_or(|allowed_p| allowed_p == port_u16)
                });
                if !permitted {
                    return Ok(Err(format!(
                        "TCP access denied: '{}:{}' is not in allowlist",
                        host, port
                    )));
                }
                // Reserve a concurrent-socket slot atomically before DNS/connect
                // so no mutex is held across blocking network I/O and failed
                // connects release their slot automatically via RAII.
                let Some(slot) = SlotReservation::try_acquire(&active_open) else {
                    return Ok(Err(format!(
                        "TCP socket limit ({}) exceeded",
                        MAX_SOCKETS
                    )));
                };
                // Resolve DNS with a strict wall-clock timeout so a stalled
                // resolver cannot hang the host indefinitely.
                let norm_for_dns = norm.clone();
                let (dns_tx, dns_rx) = mpsc::channel();
                std::thread::spawn(move || {
                    let res = (norm_for_dns.as_str(), port_u16)
                        .to_socket_addrs()
                        .map(|it| it.collect::<Vec<std::net::SocketAddr>>());
                    let _ = dns_tx.send(res);
                });
                let addrs: Vec<std::net::SocketAddr> = match dns_rx.recv_timeout(DNS_TIMEOUT) {
                    Ok(Ok(v)) => v,
                    Ok(Err(_)) => return Ok(Err(format!("Could not resolve '{}:{}'", host, port))),
                    Err(_) => {
                        return Ok(Err(format!(
                            "DNS resolution timed out for '{}:{}'",
                            host, port
                        )))
                    }
                };
                if addrs.is_empty() {
                    return Ok(Err(format!("Could not resolve '{}:{}'", host, port)));
                }
                for candidate in &addrs {
                    if !tcp_resolved_ip_permitted(&norm, candidate.ip()) {
                        return Ok(Err(format!(
                            "TCP access denied: host '{}' resolved to restricted non-global IP '{}'",
                            host,
                            candidate.ip()
                        )));
                    }
                }
                let addr = addrs[0];
                let stream = match TcpStream::connect_timeout(&addr, CONNECT_TIMEOUT) {
                    Ok(s) => s,
                    Err(err) => return Ok(Err(format!("TCP connect failed: {}", err))),
                };
                if let Err(err) = stream.set_nonblocking(true) {
                    return Ok(Err(format!("Failed to set non-blocking mode: {}", err)));
                }
                let handle = UserDataHandle::new(slot.into_socket(stream));
                Ok(Ok(handle))
            },
        )
        .on_effect::<TcpWrite, Result<i64, String>, _>(move |TcpWrite { handle, data }| {
            let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() else {
                return Ok(Err(String::from("Invalid TCP handle")));
            };
            let mut guard = sock.stream.lock().unwrap_or_else(|e| e.into_inner());
            let Some(stream) = guard.as_mut() else {
                return Ok(Err(String::from("TCP handle is already closed")));
            };
            match stream.write(data.as_bytes()) {
                Ok(n) => Ok(Ok(n as i64)),
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => Ok(Ok(0)),
                Err(err) => Ok(Err(format!("TCP write error: {}", err))),
            }
        })
        .on_effect::<TcpTryRead, Data, _>(move |TcpTryRead { handle, max_bytes }| {
            let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() else {
                return Ok(Data::label(
                    "Tcp-Err",
                    Data::string(String::from("Invalid TCP handle")),
                ));
            };
            let mut guard = sock.stream.lock().unwrap_or_else(|e| e.into_inner());
            let Some(stream) = guard.as_mut() else {
                return Ok(Data::label(
                    "Tcp-Err",
                    Data::string(String::from("TCP handle is already closed")),
                ));
            };
            let cap = (max_bytes.clamp(1, MAX_READ_CHUNK as i64)) as usize;
            let mut buf = vec![0u8; cap];
            match stream.read(&mut buf) {
                Ok(0) => Ok(Data::label("Tcp-Eof", Data::Unit)),
                Ok(n) => {
                    buf.truncate(n);
                    let text = String::from_utf8_lossy(&buf).into_owned();
                    Ok(Data::label("Tcp-Data", Data::string(text)))
                }
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                    Ok(Data::label("Tcp-Would-Block", Data::Unit))
                }
                Err(err) => Ok(Data::label(
                    "Tcp-Err",
                    Data::string(format!("TCP read error: {}", err)),
                )),
            }
        })
        .on_effect::<TcpClose, (), _>(move |TcpClose(handle)| {
            if let Some(sock) = handle.downcast_ref::<ManagedTcpSocket>() {
                sock.close_now();
            }
            Ok(())
        });
        host.effect_sigs.insert(
            String::from(TcpTryRead::NAME),
            (TcpTryRead::ty(), Ty::Named(String::from("Tcp-Read"), Vec::new())),
        );
        host
    }

    /// Sets a wall-clock timeout applied to subprocesses spawned by
    /// [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    #[cfg(feature = "std")]
    pub fn with_exec_timeout(self, timeout: std::time::Duration) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.timeout = Some(timeout);
        drop(guard);
        self
    }

    /// Clears the subprocess environment (`Command::env_clear`) and forwards
    /// only the explicitly allowlisted environment variable names from the host
    /// process when running [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    #[cfg(feature = "std")]
    pub fn with_exec_env_allowlist<I, S>(self, allowed_keys: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let keys: BTreeSet<String> = allowed_keys.into_iter().map(Into::into).collect();
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::AllowKeys(keys);
        drop(guard);
        self
    }

    /// Clears the subprocess environment (`Command::env_clear`) and supplies an
    /// explicit synthetic key/value environment map to subprocesses spawned by
    /// [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    #[cfg(feature = "std")]
    pub fn with_exec_env_map(self, env: BTreeMap<String, String>) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::ExplicitMap(env);
        drop(guard);
        self
    }

    /// Explicitly opts into inheriting the full ambient host environment for
    /// subprocesses spawned by [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    /// By default, subprocess environments are cleared (`ExecEnvPolicy::Clear`).
    #[cfg(feature = "std")]
    pub fn with_exec_env_inherit(self) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::Inherit;
        drop(guard);
        self
    }

    /// Confines `Exec-Proc` working directory (`cwd`) requests to directories
    /// strictly within `allowed_roots`. Passing an empty iterator forbids all
    /// explicit `cwd` overrides.
    #[cfg(feature = "std")]
    pub fn with_exec_cwd_roots<I, P>(self, allowed_roots: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: Into<PathBuf>,
    {
        let roots: Vec<PathBuf> = allowed_roots.into_iter().map(Into::into).collect();
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.allowed_cwd_roots = Some(roots);
        drop(guard);
        self
    }

    /// Grants subprocess shell (`Exec-Shell`, backing `qx{...}` / `qqx{...}`),
    /// structured argv (`Exec`), and shell-free `Exec-Proc` execution
    /// capabilities on `std` hosts. Never enabled by default on `Host::new()`
    /// or `Host::sandbox()`.
    #[cfg(feature = "std")]
    pub fn with_shell(self) -> Self {
        use std::process::Command;

        let pol_shell = Arc::clone(&self.exec_policy);
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
        let pol_inter = Arc::clone(&self.exec_policy);

        self.on_effect::<ExecShell, String, _>(move |ExecShell(cmd)| {
            let policy = pol_shell.lock().unwrap_or_else(|e| e.into_inner()).clone();
            let mut c = Command::new("/bin/sh");
            c.arg("-c").arg(&cmd);
            apply_exec_env(&mut c, &policy.env, true);
            crate::kernel::run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec-Shell `{}`", cmd),
                SANDBOX_MAX_READ_BYTES,
                policy.timeout,
            )
        })
        .on_effect::<Exec, String, _>(move |Exec(argv)| {
            let Some((prog, args)) = argv.split_first() else {
                return Err("Exec expects a non-empty argv list `[program, ...]`".to_string());
            };
            let policy = pol_exec.lock().unwrap_or_else(|e| e.into_inner()).clone();
            let mut c = Command::new(resolve_exec_program(prog));
            c.args(args);
            apply_exec_env(&mut c, &policy.env, false);
            crate::kernel::run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec `{}`", prog),
                SANDBOX_MAX_READ_BYTES,
                policy.timeout,
            )
        })
        .on_builtin_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(
            crate::common::effect::EXEC_PROC_EFFECT_ID,
            move |req| {
                let policy = pol_proc.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_proc_with_policy(req, None, &policy))
            },
        )
        .on_builtin_effect::<ExecInteractive, Result<i64, ProcError>, _>(
            crate::common::effect::EXEC_INTERACTIVE_EFFECT_ID,
            move |req| {
                let policy = pol_inter.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_interactive_with_policy(req, None, &policy))
            },
        )
    }

    /// Grants structured shell-free subprocess execution (`Exec`,
    /// `Exec-Proc`, and `Exec-Interactive`) strictly restricted to executable
    /// names in `allowed_programs` (zero `/bin/sh -c`; `Exec-Shell` remains
    /// forbidden).
    ///
    /// For `Exec`, `Exec-Proc`, and `Exec-Interactive`, environments are
    /// cleared (`env_clear`) by default so ambient host secrets are never
    /// inherited accidentally.
    #[cfg(feature = "std")]
    pub fn with_exec_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        use std::process::Command;

        let allow: BTreeSet<String> = allowed_programs.into_iter().map(Into::into).collect();
        let allow_proc = allow.clone();
        let allow_inter = allow.clone();
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
        let pol_inter = Arc::clone(&self.exec_policy);
        self.on_effect::<Exec, String, _>(move |Exec(argv)| {
            let Some((prog, args)) = argv.split_first() else {
                return Err("Exec expects a non-empty argv list `[program, ...]`".to_string());
            };
            if !allow.contains(prog) {
                return Err(format!(
                    "Exec access denied: program '{}' is not in allowlist",
                    prog
                ));
            }
            let policy = pol_exec.lock().unwrap_or_else(|e| e.into_inner()).clone();
            let mut c = Command::new(resolve_exec_program(prog));
            c.args(args);
            apply_exec_env(&mut c, &policy.env, false);
            crate::kernel::run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec `{}`", prog),
                SANDBOX_MAX_READ_BYTES,
                policy.timeout,
            )
        })
        .on_builtin_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(
            crate::common::effect::EXEC_PROC_EFFECT_ID,
            move |req| {
                let policy = pol_proc.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_proc_with_policy(req, Some(&allow_proc), &policy))
            },
        )
        .on_builtin_effect::<ExecInteractive, Result<i64, ProcError>, _>(
            crate::common::effect::EXEC_INTERACTIVE_EFFECT_ID,
            move |req| {
                let policy = pol_inter.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_interactive_with_policy(req, Some(&allow_inter), &policy))
            },
        )
    }

    /// Alias for [`Host::with_exec_allowlist`] highlighting structured
    /// shell-free `Exec-Proc` capability granting with `Exec-Shell` forbidden.
    #[cfg(feature = "std")]
    pub fn with_exec_proc_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.with_exec_allowlist(allowed_programs).with_forbid_shell()
    }

    /// Registers a typed O(1)-dispatched handler for an algebraic effect `E`
    /// derived via `#[derive(Effect)]`, automatically serializing the Rust
    /// return value `R` back into KikkoScript via [`Inject`] and recording its
    /// static `(E::ty(), R::ty())` signature for unhandled-effect verification.
    pub fn on_effect<E, R, F>(mut self, mut handler: F) -> Self
    where
        E: EffectType,
        R: Inject,
        F: FnMut(E) -> Result<R, String> + 'a,
    {
        self.effect_sigs
            .insert(String::from(E::NAME), (E::ty(), R::ty()));
        self.named_effect_handlers.insert(
            E::NAME,
            Box::new(move |effect| {
                let payload = effect.matches::<E>()?;
                Some(handler(payload).map(|ret| ResumeSignal::Value(R::serialize(ret))))
            }),
        );
        self
    }

    /// Registers a typed handler gated strictly on an authenticated built-in
    /// reserved [`EffectId`] (`Source::is_builtin_std`), preventing user-declared
    /// effects with colliding names from triggering privileged `std.*` host
    /// capabilities.
    fn on_builtin_effect<E, R, F>(mut self, expected_id: EffectId, mut handler: F) -> Self
    where
        E: EffectType,
        R: Inject,
        F: FnMut(E) -> Result<R, String> + 'a,
    {
        self.named_effect_handlers.insert(
            E::NAME,
            Box::new(move |effect| {
                let payload = effect.matches_builtin::<E>(expected_id)?;
                Some(handler(payload).map(|ret| ResumeSignal::Value(R::serialize(ret))))
            }),
        );
        self
    }

    /// Registers a typed O(1)-dispatched effect handler returning a full
    /// [`ResumeSignal`] (allowing the handler to invoke active restarts as well
    /// as return values).
    pub fn on_effect_signal<E, F>(mut self, mut handler: F) -> Self
    where
        E: EffectType,
        F: FnMut(E) -> Result<ResumeSignal, String> + 'a,
    {
        self.named_effect_handlers.insert(
            E::NAME,
            Box::new(move |effect| {
                let payload = effect.matches::<E>()?;
                Some(handler(payload))
            }),
        );
        self
    }

    /// Registers a Rust-side condition policy for serious conditions (`raise`).
    ///
    /// Return `Some(Ok(ResumeSignal::InvokeRestart(name, val)))` to invoke an
    /// active restart, `Some(Ok(ResumeSignal::Value(val)))` to resume directly,
    /// `Some(Err(msg))` to fail with a custom error, or `None` to decline to
    /// the next registered condition policy.
    pub fn on_condition<F>(mut self, handler: F) -> Self
    where
        F: FnMut(&RaisedEffect) -> Option<Result<ResumeSignal, String>> + 'a,
    {
        self.condition_handlers.push(Box::new(handler));
        self
    }

    /// Registers a Rust-side handler for advisory warnings (`warn`).
    /// When omitted, unhandled warnings automatically resume with `()`.
    pub fn on_warning<F>(mut self, handler: F) -> Self
    where
        F: FnMut(&RaisedEffect) -> Result<ResumeSignal, String> + 'a,
    {
        self.warning_handler = Some(Box::new(handler));
        self
    }

    fn global_names(&self) -> Vec<String> {
        self.globals.keys().cloned().collect()
    }

    fn globals_arg(&self) -> Option<Data> {
        match self.globals.len() {
            0 => None,
            1 => self.globals.values().next().cloned(),
            _ => Some(Data::Tuple(self.globals.values().cloned().collect())),
        }
    }

    fn build_fiber(&self, closure: Closure, pass_globals: bool) -> Result<Fiber, HostError> {
        if let Err(msg) = closure.lambda.verify_detailed() {
            return Err(HostError::Runtime(Trace::error("Bytecode", &msg, vec![])));
        }
        let mut fiber = if pass_globals {
            if let Some(arg) = self.globals_arg() {
                // Top-level compiled wrapper evaluates to `Data::Closure(fn)`
                // taking `globals_arg`; evaluate those 2 constant/closure ops
                // under the same sandbox guardrails before invoking the wrapper.
                let span = closure.lambda.index_span(0);
                let mut boot = Fiber::init(closure).with_max_frames(self.max_frames);
                if let Some(budget) = self.step_budget {
                    boot = boot.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.memory_budget {
                    boot = boot.with_memory_budget(mem_budget);
                }
                let wrapper_fn = match boot.eval()? {
                    Data::Closure(c) => *c,
                    Data::Lambda(l) if l.captures.is_empty() => Closure::wrap(l),
                    other => {
                        return Err(HostError::TypeMismatch {
                            expected: "Compiled global-wrapper Closure",
                            actual: other,
                        })
                    }
                };
                Fiber::init_call(wrapper_fn, arg, span)
            } else {
                Fiber::init(closure)
            }
        } else {
            Fiber::init(closure)
        };
        fiber = fiber.with_max_frames(self.max_frames);
        if let Some(budget) = self.step_budget {
            fiber = fiber.with_step_budget(budget);
        }
        if let Some(mem_budget) = self.memory_budget {
            fiber = fiber.with_memory_budget(mem_budget);
        }
        Ok(fiber)
    }

    /// Compiles a single [`Source`] into immutable, shareable [`HostBytecode`]
    /// according to this host's prelude, type-checking, and registered global
    /// bindings (carrying the global-names fingerprint). Cache and execute it
    /// repeatedly via [`Host::run_bytecode`].
    pub fn compile_bytecode(&self, source: Arc<Source>) -> Result<HostBytecode, HostError> {
        let names = self.global_names();
        let (ast, symbols) = build_source_ast_with_full_options(
            Arc::clone(&source),
            self.use_prelude,
            self.allow_macros,
            &names,
        )?;
        let lambda = if self.typecheck {
            let (lam, inferred) = compile_ast_checked_with_globals_and_effects(
                ast,
                symbols,
                &self.global_tys,
                &self.effect_sigs,
            )?;
            self.verify_strict_effects(&inferred, &source)?;
            lam
        } else {
            compile_ast(ast, symbols)?
        };
        Ok(HostBytecode {
            lambda,
            expected_globals: names,
        })
    }

    /// Statically type-checks a [`Source`] against this host's prelude,
    /// registered global types, and strict-effect policy without executing it.
    pub fn check_source(
        &self,
        source: Arc<Source>,
    ) -> Result<crate::common::ty::InferredType, HostError> {
        let names = self.global_names();
        let (ast, symbols) = build_source_ast_with_full_options(
            Arc::clone(&source),
            self.use_prelude,
            self.allow_macros,
            &names,
        )?;
        let (_, inferred) = compile_ast_checked_with_globals_and_effects(
            ast,
            symbols,
            &self.global_tys,
            &self.effect_sigs,
        )?;
        self.verify_strict_effects(&inferred, &source)?;
        Ok(inferred)
    }

    /// Statically type-checks an inline KikkoScript snippet against this host's
    /// registered global types and strict-effect policy without executing it.
    pub fn check_str(&self, code: &str) -> Result<crate::common::ty::InferredType, HostError> {
        self.check_source(Source::source(code))
    }

    /// Compiles a single [`Source`] according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_source(&self, source: Arc<Source>) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_bytecode(source)?.lambda))
    }

    /// Compiles a multi-file [`Module`] tree into immutable, shareable
    /// [`HostBytecode`] according to this host's prelude, type-checking, and
    /// registered global bindings.
    pub fn compile_module_bytecode(&self, module: &Module) -> Result<HostBytecode, HostError> {
        let names = self.global_names();
        let (ast, symbols) =
            build_module_ast_with_full_options(module, self.use_prelude, self.allow_macros, &names)?;
        let lambda = if self.typecheck {
            let (lam, inferred) = compile_ast_checked_with_globals_and_effects(
                ast,
                symbols,
                &self.global_tys,
                &self.effect_sigs,
            )?;
            self.verify_strict_effects(&inferred, module.source())?;
            lam
        } else {
            compile_ast(ast, symbols)?
        };
        Ok(HostBytecode {
            lambda,
            expected_globals: names,
        })
    }

    /// Compiles a multi-file [`Module`] tree according to this host's prelude,
    /// type-checking, and registered global bindings.
    pub fn compile_module(&self, module: &Module) -> Result<Closure, HostError> {
        Ok(Closure::wrap(self.compile_module_bytecode(module)?.lambda))
    }

    /// Executes pre-compiled immutable [`HostBytecode`] directly inside a fresh
    /// sandboxed [`Fiber`], verifying the host's registered global bindings
    /// match the globals the bytecode was compiled against.
    pub fn run_bytecode(&mut self, bytecode: HostBytecode) -> Result<Data, HostError> {
        let actual = self.global_names();
        if bytecode.expected_globals != actual {
            return Err(HostError::GlobalMismatch {
                expected: bytecode.expected_globals,
                actual,
            });
        }
        self.run_closure(Closure::wrap(bytecode.lambda))
    }

    /// Executes a pre-compiled [`Closure`] inside a fresh [`Fiber`] configured
    /// with this host's guardrails and registered handlers.
    pub fn run_closure(&mut self, closure: Closure) -> Result<Data, HostError> {
        let fiber = self.build_fiber(closure, true)?;
        self.run_fiber_inner(fiber, None)
    }

    /// Executes a pre-compiled [`Closure`] while recording every yielded
    /// effect, condition, warning, and host [`ResumeSignal`] into an
    /// [`EffectTrace`] for deterministic offline replay.
    pub fn run_closure_recorded(
        &mut self,
        closure: Closure,
    ) -> Result<(Data, EffectTrace), HostError> {
        let mut trace = EffectTrace::default();
        let fiber = self.build_fiber(closure, true)?;
        let val = self.run_fiber_inner(fiber, Some(&mut trace))?;
        Ok((val, trace))
    }

    /// Invokes a KikkoScript function value (`Closure`, `HostFn`, `Builtin`, or
    /// bare `Label`) previously returned by a script with `arg`, reusing
    /// all host effects, condition hooks, and sandbox guardrails without
    /// recompiling the script.
    pub fn call_fn(&mut self, func: &Data, arg: Data) -> Result<Data, HostError> {
        match func {
            Data::Closure(c) => {
                if let Err(msg) = c.lambda.verify_callable_detailed(c.captures.len()) {
                    return Err(HostError::Runtime(Trace::error("Bytecode", &msg, vec![])));
                }
                let span = c.lambda.index_span(0);
                let mut fiber = Fiber::init_call((**c).clone(), arg, span)
                    .with_max_frames(self.max_frames);
                if let Some(budget) = self.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Lambda(l) if l.captures.is_empty() => {
                if let Err(msg) = l.verify_callable_detailed(0) {
                    return Err(HostError::Runtime(Trace::error("Bytecode", &msg, vec![])));
                }
                let span = l.index_span(0);
                let mut fiber = Fiber::init_call(Closure::wrap(Arc::clone(l)), arg, span)
                    .with_max_frames(self.max_frames);
                if let Some(budget) = self.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Builtin(_)
            | Data::PartialBuiltin(_)
            | Data::Keyword(_)
            | Data::Set(_)
            | Data::HostFn(_) => {
                let span = Span::point(&Source::source("<host>"), 0);
                let mut fiber = Fiber::init_call_value(func.clone(), arg, span)
                    .with_max_frames(self.max_frames);
                if let Some(budget) = self.step_budget {
                    fiber = fiber.with_step_budget(budget);
                }
                if let Some(mem_budget) = self.memory_budget {
                    fiber = fiber.with_memory_budget(mem_budget);
                }
                self.run_fiber_inner(fiber, None)
            }
            Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {
                if self.step_budget == Some(0) {
                    return Err(HostError::Runtime(Trace::error(
                        "Budget",
                        "Fiber exceeded its configured instruction step budget",
                        vec![],
                    )));
                }
                if let Some(limit) = self.memory_budget {
                    let cost = core::mem::size_of::<(String, Data)>().saturating_add(lbl.0.len());
                    if cost > limit {
                        return Err(HostError::Runtime(Trace::error(
                            "Resource",
                            "Memory budget exceeded constructing label",
                            vec![],
                        )));
                    }
                }
                Ok(Data::label(lbl.0.clone(), arg))
            }
            other => Err(HostError::TypeMismatch {
                expected: "Function (Closure, HostFn, Builtin, or bare Label)",
                actual: other.clone(),
            }),
        }
    }

    /// Typed convenience wrapper over [`Host::call_fn`] that serializes `arg`
    /// and deserializes the return value into `R: Inject`.
    pub fn call_fn_as<A: Inject, R: Inject>(
        &mut self,
        func: &Data,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_fn(func, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }

    /// Looks up exported function `method_name` on a KikkoScript module/record
    /// value and invokes it with `arg`.
    pub fn call_method(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: Data,
    ) -> Result<Data, HostError> {
        let func = match exports {
            Data::Record(rec) => rec.get(method_name).cloned().ok_or_else(|| {
                HostError::Runtime(Trace::error(
                    "Field",
                    &format!("Exported record has no function `{}`", method_name),
                    vec![],
                ))
            })?,
            other => {
                return Err(HostError::TypeMismatch {
                    expected: "Record (module exports)",
                    actual: other.clone(),
                })
            }
        };
        self.call_fn(&func, arg)
    }

    /// Typed convenience wrapper over [`Host::call_method`].
    pub fn call_method_as<A: Inject, R: Inject>(
        &mut self,
        exports: &Data,
        method_name: &str,
        arg: A,
    ) -> Result<R, HostError> {
        let data = self.call_method(exports, method_name, A::serialize(arg))?;
        deserialize_as::<R>(data)
    }

    /// Grants optional host-backed data parallelism (`Par-Map`, backing
    /// `std.par.{ par-map, par-filter, par-flat-map }`).
    ///
    /// Sealed by default in [`Host::sandbox`] and [`Host::new`]. Every callback
    /// invoked via `Par-Map` is checked both statically (Design 3 pure arrow
    /// `a -> b`) and dynamically (rejecting any closure capturing a shared
    /// outer `mut` cell). Worker threads are capped by
    /// [`Host::with_max_parallel_threads`] (defaulting to
    /// `std::thread::available_parallelism()`), preserve exact input order, and
    /// enforce this host's `max_frames`, `step_budget`, and `memory_budget` on
    /// every item.
    #[cfg(feature = "std")]
    pub fn with_par(mut self) -> Self {
        let policy = Arc::clone(&self.par_policy);
        // Gate strictly on `PAR_MAP_EFFECT_ID` so user-declared `effect Par-Map`
        // can never hijack `Host::with_par()` or violate static return-type soundness.
        self.named_effect_handlers.insert(
            ParMap::NAME,
            Box::new(move |effect| {
                if effect.id() != crate::common::effect::PAR_MAP_EFFECT_ID {
                    return None;
                }
                let ParMap((func, items)) = effect.matches::<ParMap>()?;
                let snap = policy
                    .lock()
                    .map(|g| g.clone())
                    .unwrap_or_else(|e| e.into_inner().clone());
                let max_threads = snap.max_threads.unwrap_or_else(|| {
                    std::thread::available_parallelism()
                        .map(|n| n.get())
                        .unwrap_or(1)
                });
                let eff_steps = snap.active_step_budget.unwrap_or(snap.step_budget);
                let eff_mem = snap.active_memory_budget.unwrap_or(snap.memory_budget);
                let (res, used_steps, used_bytes) = run_par_call_with_usage::<Data, Data>(
                    &func,
                    items,
                    max_threads,
                    snap.max_frames,
                    eff_steps,
                    eff_mem,
                );
                if let Ok(mut guard) = policy.lock() {
                    guard.consumed_steps = guard.consumed_steps.saturating_add(used_steps);
                    guard.consumed_bytes = guard.consumed_bytes.saturating_add(used_bytes);
                    guard.failure_kind = match &res {
                        Err(HostError::Runtime(trace)) if trace.kind() == "Budget" => {
                            Some("Budget")
                        }
                        Err(HostError::Runtime(trace)) if trace.kind() == "Resource" => {
                            Some("Resource")
                        }
                        _ => None,
                    };
                }
                Some(match res {
                    Ok(out) => Ok(ResumeSignal::Value(Vec::<Data>::serialize(out))),
                    Err(HostError::Runtime(trace)) => Err(trace.to_string()),
                    Err(e) => Err(e.to_string()),
                })
            }),
        );
        self
    }

    /// True multi-core CPU fan-out (`std` only): invokes a pure KikkoScript
    /// callable (`Closure`, `HostFn`, `Builtin`, or bare `Label`) over
    /// `inputs` using a bounded worker pool capped at
    /// [`Host::with_max_parallel_threads`] (defaulting to
    /// `std::thread::available_parallelism()`) inside `std::thread::scope` and
    /// independent `Send` [`Fiber`]s, preserving exact input order and
    /// enforcing this host's `max_frames`, `step_budget`, and `memory_budget`
    /// on every item.
    #[cfg(feature = "std")]
    pub fn par_call<A: Inject + Send, R: Inject + Send>(
        &self,
        func: &Data,
        inputs: Vec<A>,
    ) -> Result<Vec<R>, HostError> {
        let max_threads = self.max_parallel_threads.unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
        });
        self.par_call_with_threads(func, inputs, max_threads)
    }

    /// Like [`Host::par_call`], with an explicit per-call upper bound on the
    /// number of OS worker threads spawned (`max_threads` is clamped to `>= 1`).
    #[cfg(feature = "std")]
    pub fn par_call_with_threads<A: Inject + Send, R: Inject + Send>(
        &self,
        func: &Data,
        inputs: Vec<A>,
        max_threads: usize,
    ) -> Result<Vec<R>, HostError> {
        run_par_call_impl(
            func,
            inputs,
            max_threads,
            self.max_frames,
            self.step_budget,
            self.memory_budget,
        )
    }

    #[cfg(feature = "std")]
    #[inline(never)]
    fn dispatch_builtin_stream_and_term(
        &mut self,
        effect: &mut RaisedEffect,
    ) -> Option<Result<ResumeSignal, String>> {
        use crate::common::effect as eff_ids;
        use std::io::Read as _;

        let streams = self.streams.as_deref_mut()?;

        // Flush flushes every registered output stream atomically.
        if effect.matches_builtin::<Flush>(eff_ids::FLUSH_EFFECT_ID).is_some()
            && (streams.stdout_writer.is_some() || streams.stderr_writer.is_some())
        {
            if let Some(out) = streams.stdout_writer.as_deref_mut() {
                if let Err(e) = out.flush() {
                    return Some(Err(format!("Flush stdout error: {}", e)));
                }
            }
            if let Some(err) = streams.stderr_writer.as_deref_mut() {
                if let Err(e) = err.flush() {
                    return Some(Err(format!("Flush stderr error: {}", e)));
                }
            }
            return Some(Ok(ResumeSignal::Value(Data::Unit)));
        }

        // Write-Err routes bounded payloads to stderr.
        if let Some(err_writer) = streams.stderr_writer.as_deref_mut() {
            if let Some(WriteErr(data)) =
                effect.matches_builtin::<WriteErr>(eff_ids::WRITE_ERR_EFFECT_ID)
            {
                let res = match data.format_bounded(crate::kernel::MAX_EXEC_OUTPUT_BYTES) {
                    Ok(rendered) => err_writer
                        .write_all(rendered.as_bytes())
                        .map(|()| ResumeSignal::Value(Data::Unit))
                        .map_err(|e| format!("Write-Err IO error: {}", e)),
                    Err(()) => Err(format!(
                        "Write-Err output exceeded maximum limit of {} bytes",
                        crate::kernel::MAX_EXEC_OUTPUT_BYTES
                    )),
                };
                return Some(res);
            }
        }

        // Standard kernel IO (`Write`, `Show`, `Choice`).
        if let Some(out_writer) = streams.stdout_writer.as_deref_mut() {
            if !effect.is_warning() {
                if let Some(res) = kernel::handle_io(effect, out_writer) {
                    return Some(res.map(ResumeSignal::Value));
                }
            }
        }

        // Bounded stdin capabilities (`Read-Line`, `Read-Stdin`, `Read-Stdin-Bytes`).
        if let Some(reader) = streams.stdin_reader.as_deref_mut() {
            let max_bytes = streams.stdin_max_bytes;
            if effect
                .matches_builtin::<ReadLine>(eff_ids::READ_LINE_EFFECT_ID)
                .is_some()
            {
                let res = read_bounded_line(reader, max_bytes)
                    .map(|opt| ResumeSignal::Value(Option::<String>::serialize(opt)));
                return Some(res);
            }
            if effect
                .matches_builtin::<ReadStdin>(eff_ids::READ_STDIN_EFFECT_ID)
                .is_some()
            {
                let mut buf = Vec::new();
                let limit = max_bytes as u64;
                let res = match reader.take(limit.saturating_add(1)).read_to_end(&mut buf) {
                    Ok(_) if buf.len() as u64 > limit => Ok(Err(format!(
                        "Read-Stdin exceeded maximum limit of {} bytes",
                        max_bytes
                    ))),
                    Ok(_) => match String::from_utf8(buf) {
                        Ok(text) => Ok(Ok(text)),
                        Err(e) => Ok(Err(format!("Read-Stdin invalid UTF-8: {}", e))),
                    },
                    Err(e) => Ok(Err(format!("Read-Stdin IO error: {}", e))),
                };
                return Some(
                    res.map(|r| ResumeSignal::Value(Result::<String, String>::serialize(r))),
                );
            }
            if effect
                .matches_builtin::<ReadStdinBytes>(eff_ids::READ_STDIN_BYTES_EFFECT_ID)
                .is_some()
            {
                let mut buf = Vec::new();
                let limit = max_bytes as u64;
                let res = match reader.take(limit.saturating_add(1)).read_to_end(&mut buf) {
                    Ok(_) if buf.len() as u64 > limit => Ok(Err(format!(
                        "Read-Stdin-Bytes exceeded maximum limit of {} bytes",
                        max_bytes
                    ))),
                    Ok(_) => Ok(Ok(crate::common::data::Bytes(buf))),
                    Err(e) => Ok(Err(format!("Read-Stdin-Bytes IO error: {}", e))),
                };
                return Some(res.map(|r| {
                    ResumeSignal::Value(Result::<crate::common::data::Bytes, String>::serialize(r))
                }));
            }
        }

        // Terminal driver effects (`Term-*`).
        if let Some(driver) = streams.term_driver.as_deref_mut() {
            if effect
                .matches_builtin::<TermEnterRaw>(eff_ids::TERM_ENTER_RAW_EFFECT_ID)
                .is_some()
            {
                return Some(driver.enter_raw().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermExitRaw>(eff_ids::TERM_EXIT_RAW_EFFECT_ID)
                .is_some()
            {
                return Some(driver.exit_raw().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermEnterAlt>(eff_ids::TERM_ENTER_ALT_EFFECT_ID)
                .is_some()
            {
                return Some(driver.enter_alt().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermExitAlt>(eff_ids::TERM_EXIT_ALT_EFFECT_ID)
                .is_some()
            {
                return Some(driver.exit_alt().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermHideCursor>(eff_ids::TERM_HIDE_CURSOR_EFFECT_ID)
                .is_some()
            {
                return Some(driver.hide_cursor().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermShowCursor>(eff_ids::TERM_SHOW_CURSOR_EFFECT_ID)
                .is_some()
            {
                return Some(driver.show_cursor().map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if effect
                .matches_builtin::<TermSize>(eff_ids::TERM_SIZE_EFFECT_ID)
                .is_some()
            {
                return Some(
                    driver
                        .size()
                        .map(|sz| ResumeSignal::Value(<(i64, i64)>::serialize(sz))),
                );
            }
            if let Some(TermWrite(frame)) =
                effect.matches_builtin::<TermWrite>(eff_ids::TERM_WRITE_EFFECT_ID)
            {
                return Some(driver.write(&frame).map(|()| ResumeSignal::Value(Data::Unit)));
            }
            if let Some(TermReadEvent(timeout_ms)) =
                effect.matches_builtin::<TermReadEvent>(eff_ids::TERM_READ_EVENT_EFFECT_ID)
            {
                return Some(
                    driver
                        .read_event(timeout_ms)
                        .map(|ev| ResumeSignal::Value(TermEvent::serialize(ev))),
                );
            }
        }

        None
    }

    #[inline(never)]
    fn dispatch_sync_effect(
        &mut self,
        effect: &mut RaisedEffect,
        auto_resume_warnings: bool,
    ) -> Option<Result<ResumeSignal, String>> {
        if effect.is_warning() {
            if let Some(handler) = self.warning_handler.as_mut() {
                Some(handler(effect))
            } else if auto_resume_warnings {
                Some(Ok(ResumeSignal::Value(Data::Unit)))
            } else {
                None
            }
        } else if effect.is_condition() {
            for handler in self.condition_handlers.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        } else {
            if let Some(handler) = self.named_effect_handlers.get_mut(effect.name()) {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            #[cfg(feature = "std")]
            if let Some(res) = self.dispatch_builtin_stream_and_term(effect) {
                return Some(res);
            }
            for handler in self.fallback_effect_handlers.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        }
    }

    #[inline(never)]
    fn run_fiber_inner(
        &mut self,
        mut fiber: Fiber,
        mut record: Option<&mut EffectTrace>,
    ) -> Result<Data, HostError> {
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    let meta = record.as_ref().map(|_| {
                        (
                            effect.name().to_string(),
                            effect.is_condition(),
                            effect.is_warning(),
                            effect
                                .data()
                                .map(freeze_replay_data)
                                .unwrap_or(Data::Unit),
                        )
                    });

                    #[cfg(feature = "std")]
                    let is_par_map = effect.id() == crate::common::effect::PAR_MAP_EFFECT_ID;
                    #[cfg(feature = "std")]
                    if is_par_map {
                        if let Ok(mut p) = self.par_policy.lock() {
                            p.active_step_budget = Some(fiber.remaining_step_budget());
                            p.active_memory_budget = Some(fiber.remaining_memory_budget());
                            p.consumed_steps = 0;
                            p.consumed_bytes = 0;
                            p.failure_kind = None;
                        }
                    }

                    let outcome = self.dispatch_sync_effect(&mut effect, true);

                    #[cfg(feature = "std")]
                    let par_failure_kind: Option<&'static str> = if is_par_map {
                        let (used_steps, used_bytes, kind) =
                            if let Ok(mut p) = self.par_policy.lock() {
                                p.active_step_budget = None;
                                p.active_memory_budget = None;
                                let s = core::mem::take(&mut p.consumed_steps);
                                let b = core::mem::take(&mut p.consumed_bytes);
                                let k = p.failure_kind.take();
                                (s, b, k)
                            } else {
                                (0, 0, None)
                            };
                        fiber.debit_parent_budgets(used_steps, used_bytes);
                        kind
                    } else {
                        None
                    };
                    #[cfg(not(feature = "std"))]
                    let par_failure_kind: Option<&'static str> = None;

                    if outcome.is_none()
                        && (effect.id() == crate::common::effect::EXIT_EFFECT_ID
                            || effect.name() == "Exit")
                    {
                        if let Some(Exit(raw_code)) = effect.matches::<Exit>() {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                spans,
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }

                    if let (
                        Some(trace),
                        Some((name, is_condition, is_warning, payload)),
                        Some(Ok(sig)),
                    ) = (record.as_deref_mut(), meta, outcome.as_ref())
                    {
                        trace.events.push(EffectEvent {
                            name,
                            is_condition,
                            is_warning,
                            payload,
                            response: sig.clone(),
                        });
                    }

                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let spans = vec![fiber
                                .closure
                                .lambda
                                .index_span(fiber.ip.saturating_sub(1))];
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let trace = Trace::error(kind, &msg, spans);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let spans = vec![fiber
                                    .closure
                                    .lambda
                                    .index_span(fiber.ip.saturating_sub(1))];
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let trace = Trace::error(kind, &effect.format_unhandled(), spans);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Runtime-agnostic async driver: steps a pre-compiled [`Closure`] using
    /// synchronous handlers first and delegating any remaining effects to
    /// `async_handler` (`std::future::Future`, works on Tokio, async-std, smol,
    /// or any custom executor with zero runtime crate dependencies).
    pub async fn run_closure_async<F, Fut>(
        &mut self,
        closure: Closure,
        mut async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let mut fiber = self.build_fiber(closure, true)?;
        let mut pending_exit: Option<i32> = None;
        let mut step = fiber.resume_signal(None)?;
        loop {
            match step {
                Step::Done(val) => {
                    if let Some(code) = pending_exit {
                        return Err(HostError::Exit(code));
                    }
                    return Ok(val);
                }
                Step::Effect(mut effect) => {
                    #[cfg(feature = "std")]
                    let is_par_map = effect.id() == crate::common::effect::PAR_MAP_EFFECT_ID;
                    #[cfg(feature = "std")]
                    if is_par_map {
                        if let Ok(mut p) = self.par_policy.lock() {
                            p.active_step_budget = Some(fiber.remaining_step_budget());
                            p.active_memory_budget = Some(fiber.remaining_memory_budget());
                            p.consumed_steps = 0;
                            p.consumed_bytes = 0;
                            p.failure_kind = None;
                        }
                    }

                    let sync_outcome = self.dispatch_sync_effect(&mut effect, false);

                    #[cfg(feature = "std")]
                    let par_failure_kind: Option<&'static str> = if is_par_map {
                        let (used_steps, used_bytes, kind) =
                            if let Ok(mut p) = self.par_policy.lock() {
                                p.active_step_budget = None;
                                p.active_memory_budget = None;
                                let s = core::mem::take(&mut p.consumed_steps);
                                let b = core::mem::take(&mut p.consumed_bytes);
                                let k = p.failure_kind.take();
                                (s, b, k)
                            } else {
                                (0, 0, None)
                            };
                        fiber.debit_parent_budgets(used_steps, used_bytes);
                        kind
                    } else {
                        None
                    };
                    #[cfg(not(feature = "std"))]
                    let par_failure_kind: Option<&'static str> = None;

                    let outcome = match sync_outcome {
                        Some(res) => Some(res),
                        None => async_handler(effect.clone()).await,
                    };
                    if outcome.is_none()
                        && (effect.id() == crate::common::effect::EXIT_EFFECT_ID
                            || effect.name() == "Exit")
                    {
                        if let Some(Exit(raw_code)) = effect.matches::<Exit>() {
                            pending_exit.get_or_insert_with(|| normalize_exit_code(raw_code));
                            step = fiber.exit_with_defers(Data::Unit)?;
                            continue;
                        } else {
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(
                                "Effect",
                                "Exit expects an Int exit code",
                                vec![span],
                            );
                            step = fiber.abort_with_defers(trace)?;
                            continue;
                        }
                    }
                    match outcome {
                        Some(Ok(signal)) => {
                            step = fiber.resume_signal(Some(signal))?;
                        }
                        Some(Err(msg)) => {
                            let kind = if let Some(par_kind) = par_failure_kind {
                                par_kind
                            } else if effect.is_warning() {
                                "Warning"
                            } else if effect.is_condition() {
                                "Condition"
                            } else {
                                "Effect"
                            };
                            let span = fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                            let trace = Trace::error(kind, &msg, vec![span]);
                            step = fiber.abort_with_defers(trace)?;
                        }
                        None => {
                            if effect.is_warning() {
                                step = fiber.resume_signal(Some(ResumeSignal::Value(Data::Unit)))?;
                            } else {
                                let kind = if effect.is_condition() {
                                    "Condition"
                                } else {
                                    "Effect"
                                };
                                let span =
                                    fiber.closure.lambda.index_span(fiber.ip.saturating_sub(1));
                                let trace =
                                    Trace::error(kind, &effect.format_unhandled(), vec![span]);
                                step = fiber.abort_with_defers(trace)?;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Compiles and asynchronously evaluates a [`Source`] on any Rust async
    /// runtime.
    pub async fn eval_source_async<F, Fut>(
        &mut self,
        source: Arc<Source>,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let closure = self.compile_source(source)?;
        self.run_closure_async(closure, async_handler).await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet.
    pub async fn eval_str_async<F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<Data, HostError>
    where
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        self.eval_source_async(Source::source(code), async_handler)
            .await
    }

    /// Compiles and asynchronously evaluates an inline KikkoScript snippet,
    /// deserializing its result into `T: Inject`.
    pub async fn eval_str_async_as<T, F, Fut>(
        &mut self,
        code: &str,
        async_handler: F,
    ) -> Result<T, HostError>
    where
        T: Inject,
        F: FnMut(RaisedEffect) -> Fut,
        Fut: Future<Output = Option<Result<ResumeSignal, String>>>,
    {
        let data = self.eval_str_async(code, async_handler).await?;
        deserialize_as::<T>(data)
    }

    /// Deterministically replays a pre-compiled [`Closure`] against a recorded
    /// [`EffectTrace`] with zero real host capabilities, returning
    /// [`HostError::ReplayDivergence`] if the script yields a different effect
    /// name, kind, payload, or count than recorded.
    pub fn replay_closure(
        &self,
        closure: Closure,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let mut fiber = self.build_fiber(closure, true)?;
        let mut cursor = 0usize;
        let mut divergence: Option<String> = None;

        let res = fiber.eval_with_signal_handler(|effect| {
            let actual_name = effect.name().to_string();
            let actual_payload = effect.data().cloned().unwrap_or(Data::Unit);
            let Some(expected) = trace.events.get(cursor) else {
                let msg = format!(
                    "Script yielded unexpected extra effect `{}` ({}) at event #{} (trace ended after {} event(s))",
                    actual_name,
                    actual_payload.format_preview(256),
                    cursor,
                    trace.events.len()
                );
                divergence.get_or_insert_with(|| msg.clone());
                return Some(Err(msg));
            };
            if expected.name != actual_name
                || expected.is_condition != effect.is_condition()
                || expected.is_warning != effect.is_warning()
                || !replay_data_eq(&expected.payload, &actual_payload)
            {
                let msg = format!(
                    "Replay diverged at event #{}: expected `{}` ({}), observed `{}` ({})",
                    cursor,
                    expected.name,
                    expected.payload.format_preview(256),
                    actual_name,
                    actual_payload.format_preview(256)
                );
                divergence.get_or_insert_with(|| msg.clone());
                return Some(Err(msg));
            }
            cursor += 1;
            Some(Ok(expected.response.clone()))
        });

        if let Some(msg) = divergence {
            return Err(HostError::ReplayDivergence(msg));
        }
        let val = res?;
        if cursor != trace.events.len() {
            return Err(HostError::ReplayDivergence(format!(
                "Script completed after {} effect(s), leaving {} unconsumed event(s) in trace",
                cursor,
                trace.events.len() - cursor
            )));
        }
        Ok(val)
    }

    /// Compiles and executes a [`Source`], returning both the resulting [`Data`]
    /// and its recorded [`EffectTrace`].
    pub fn eval_source_recorded(
        &mut self,
        source: Arc<Source>,
    ) -> Result<(Data, EffectTrace), HostError> {
        let closure = self.compile_source(source)?;
        self.run_closure_recorded(closure)
    }

    /// Compiles and executes an inline KikkoScript snippet while recording its
    /// [`EffectTrace`].
    pub fn eval_str_recorded(&mut self, code: &str) -> Result<(Data, EffectTrace), HostError> {
        self.eval_source_recorded(Source::source(code))
    }

    /// Compiles and deterministically replays a [`Source`] against a recorded
    /// [`EffectTrace`] with zero real host capabilities.
    ///
    /// # Replay Caveats
    ///
    /// - Functions registered via [`Host::with_fn`] / [`Host::with_raw_fn`]
    ///   execute outside `EffectTrace` and must be pure to preserve replay
    ///   determinism.
    /// - Traces containing opaque [`UserDataHandle`](crate::UserDataHandle)
    ///   values replay cleanly within the same process, but cannot be
    ///   serialized across separate OS processes.
    pub fn replay_source(
        &self,
        source: Arc<Source>,
        trace: &EffectTrace,
    ) -> Result<Data, HostError> {
        let closure = self.compile_source(source)?;
        self.replay_closure(closure, trace)
    }

    /// Compiles and deterministically replays an inline KikkoScript snippet
    /// against a recorded [`EffectTrace`].
    pub fn replay_str(&self, code: &str, trace: &EffectTrace) -> Result<Data, HostError> {
        self.replay_source(Source::source(code), trace)
    }

    /// Compiles and executes a [`Source`], returning raw KikkoScript [`Data`].
    pub fn eval_source(&mut self, source: Arc<Source>) -> Result<Data, HostError> {
        let closure = self.compile_source(source)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a [`Source`], deserializing the return value into
    /// a typed Rust value `T: Inject`.
    pub fn eval_source_as<T: Inject>(&mut self, source: Arc<Source>) -> Result<T, HostError> {
        let data = self.eval_source(source)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an inline KikkoScript snippet.
    pub fn eval_str(&mut self, code: &str) -> Result<Data, HostError> {
        self.eval_source(Source::source(code))
    }

    /// Compiles and executes an inline KikkoScript snippet, deserializing its
    /// return value into `T: Inject`.
    pub fn eval_str_as<T: Inject>(&mut self, code: &str) -> Result<T, HostError> {
        let data = self.eval_str(code)?;
        deserialize_as::<T>(data)
    }

    /// Loads, compiles, and executes a single `.kk` file from disk.
    #[cfg(feature = "std")]
    pub fn eval_file(&mut self, path: impl AsRef<Path>) -> Result<Data, HostError> {
        let source = Source::path(&path.as_ref().to_path_buf())?;
        self.eval_source(source)
    }

    /// Loads, compiles, and executes a single `.kk` file, deserializing its
    /// return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_file_as<T: Inject>(&mut self, path: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_file(path)?;
        deserialize_as::<T>(data)
    }

    /// Compiles and executes an in-memory or disk-loaded multi-file [`Module`].
    pub fn eval_module(&mut self, module: &Module) -> Result<Data, HostError> {
        let closure = self.compile_module(module)?;
        self.run_closure(closure)
    }

    /// Compiles and executes a multi-file [`Module`], deserializing its return
    /// value into `T: Inject`.
    pub fn eval_module_as<T: Inject>(&mut self, module: &Module) -> Result<T, HostError> {
        let data = self.eval_module(module)?;
        deserialize_as::<T>(data)
    }

    /// Loads a `.kk` module directory (`main.kk` + sibling `.kk` files),
    /// compiles it, and executes it under this host's sandbox.
    #[cfg(feature = "std")]
    pub fn eval_module_dir(&mut self, dir: impl AsRef<Path>) -> Result<Data, HostError> {
        let module = Module::new_from_dir(dir.as_ref())
            .map_err(|msg| HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, msg)))?;
        self.eval_module(&module)
    }

    /// Loads, compiles, and executes a `.kk` module directory, deserializing
    /// its return value into `T: Inject`.
    #[cfg(feature = "std")]
    pub fn eval_module_dir_as<T: Inject>(&mut self, dir: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_module_dir(dir)?;
        deserialize_as::<T>(data)
    }
}

fn normalize_exit_code(code: i64) -> i32 {
    if code == 0 {
        0
    } else if (1..=255).contains(&code) {
        code as i32
    } else {
        1
    }
}

#[cfg(feature = "std")]
fn read_bounded_line(
    reader: &mut dyn io::BufRead,
    max_bytes: usize,
) -> Result<Option<String>, String> {
    let mut buf = Vec::new();
    loop {
        let available = match reader.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("Read-Line IO error: {}", e)),
        };
        if available.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(nl) = available.iter().position(|&b| b == b'\n') {
            if buf.len().saturating_add(nl) > max_bytes {
                return Err(format!(
                    "Read-Line exceeded maximum limit of {} bytes",
                    max_bytes
                ));
            }
            buf.extend_from_slice(&available[..nl]);
            reader.consume(nl + 1);
            break;
        }
        let len = available.len();
        if buf.len().saturating_add(len) > max_bytes {
            return Err(format!(
                "Read-Line exceeded maximum limit of {} bytes",
                max_bytes
            ));
        }
        buf.extend_from_slice(available);
        reader.consume(len);
    }
    if buf.last() == Some(&b'\r') {
        buf.pop();
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| format!("Read-Line invalid UTF-8: {}", e))
}

fn deserialize_as<T: Inject>(data: Data) -> Result<T, HostError> {
    let preview = data.clone();
    T::deserialize(data).ok_or(HostError::TypeMismatch {
        expected: type_name::<T>(),
        actual: preview,
    })
}

/// Returns `true` when `ip` belongs to a loopback, private, link-local (cloud
/// metadata), CGNAT, unspecified, multicast, broadcast, documentation,
/// benchmarking, reserved, or IPv4-mapped non-global range.
#[cfg(feature = "std")]
fn is_non_global_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => {
            let o = v4.octets();
            v4.is_private()
                || v4.is_loopback()
                || v4.is_link_local()
                || v4.is_broadcast()
                || v4.is_documentation()
                || v4.is_unspecified()
                || v4.is_multicast()
                || o[0] == 0
                || (o[0] == 100 && (o[1] & 0xc0) == 64)
                || (o[0] == 192 && o[1] == 0 && o[2] == 0)
                || (o[0] == 198 && (o[1] == 18 || o[1] == 19))
                || o[0] >= 240
        }
        std::net::IpAddr::V6(v6) => {
            if let Some(v4) = v6.to_ipv4_mapped() {
                return is_non_global_ip(std::net::IpAddr::V4(v4));
            }
            let seg = v6.segments();
            // Deprecated IPv4-compatible `::a.b.c.d`, SIIT `::ffff:0:a.b.c.d`,
            // NAT64 (`64:ff9b::/96` & `64:ff9b:1::/48`), 6to4 (`2002::/16`),
            // Teredo (`2001::/32`), Discard-Only (`100::/64`), and Benchmarking (`2001:2::/48`).
            if seg[0..6] == [0; 6]
                || (seg[0..4] == [0; 4] && seg[4] == 0xffff && seg[5] == 0)
                || (seg[0] == 0x0064 && seg[1] == 0xff9b)
                || seg[0] == 0x2002
                || (seg[0] == 0x2001 && seg[1] == 0x0000)
                || (seg[0] == 0x0100 && seg[1] == 0 && seg[2] == 0 && seg[3] == 0)
                || (seg[0] == 0x2001 && seg[1] == 0x0002 && seg[2] == 0)
            {
                return true;
            }
            v6.is_loopback()
                || v6.is_unspecified()
                || v6.is_multicast()
                || (seg[0] & 0xfe00) == 0xfc00
                || (seg[0] & 0xffc0) == 0xfe80
                || (seg[0] & 0xffc0) == 0xfec0
                || (seg[0] == 0x2001 && seg[1] == 0x0db8)
        }
    }
}

/// Fast check whether a `Data` value transitively contains any `Data::Closure`
/// holding an `Upvalue::Strong` cell (used by `freeze_replay_data` so pure
/// payloads incur zero deep-copy overhead during trace recording).
fn data_has_strong_upvalue(root: &Data) -> bool {
    use crate::common::closure::Upvalue;
    let mut visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut stack: Vec<&Data> = vec![root];
    let mut visits = 0usize;
    while let Some(d) = stack.pop() {
        if let Some(id) = d.heap_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        visits += 1;
        if visits > 100_000 {
            return false;
        }
        match d {
            Data::Closure(c) => {
                if c.captures
                    .iter()
                    .any(|u| matches!(u, Upvalue::Strong(_)))
                {
                    return true;
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Record(r) => {
                for (_, v) in r.iter() {
                    if !is_primitive_scalar(v) {
                        stack.push(v);
                    }
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    if !is_primitive_scalar(k) {
                        stack.push(k);
                    }
                    if !is_primitive_scalar(v) {
                        stack.push(v);
                    }
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            Data::Label(l) => {
                if !is_primitive_scalar(&l.1) {
                    stack.push(&l.1);
                }
            }
            Data::PartialBuiltin(pb) => {
                for x in &pb.0.args {
                    if !is_primitive_scalar(x) {
                        stack.push(x);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

#[inline]
fn is_primitive_scalar(d: &Data) -> bool {
    matches!(
        d,
        Data::Integer(_)
            | Data::Float(_)
            | Data::Boolean(_)
            | Data::Unit
            | Data::String(_)
            | Data::Keyword(_)
            | Data::Bytes(_)
            | Data::Rat(_)
            | Data::FloatArray(_)
            | Data::Builtin(_)
            | Data::Regex(_)
            | Data::Effect(_)
            | Data::Kind(_)
            | Data::RestartChecker(_)
            | Data::UserData(_)
    )
}

/// Snapshots any `Data::Closure` `Upvalue::Strong` cells inside an effect
/// payload when recording an [`EffectTrace`] so later `mut` mutations in the
/// script never corrupt previously recorded `EffectEvent.payload` snapshots.
fn freeze_replay_data(root: &Data) -> Data {
    if !data_has_strong_upvalue(root) {
        return root.clone();
    }
    use crate::common::{
        closure::Upvalue,
        sync::lock_unpoisoned,
    };
    fn freeze_inner(
        d: &Data,
        cells: &mut HashMap<usize, Arc<crate::common::closure::UpvalueCell>>,
        depth: usize,
    ) -> Data {
        if depth > 64 || is_primitive_scalar(d) {
            return d.clone();
        }
        match d {
            Data::Closure(c) => {
                let mut new_caps = Vec::with_capacity(c.captures.len());
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            let ptr = Arc::as_ptr(cell) as usize;
                            if let Some(existing) = cells.get(&ptr) {
                                new_caps.push(Upvalue::Strong(Arc::clone(existing)));
                            } else {
                                let frozen_cell = crate::common::closure::UpvalueCell::new(None);
                                cells.insert(ptr, Arc::clone(&frozen_cell));
                                let current = lock_unpoisoned(&cell.slot).clone();
                                let snapped = current
                                    .map(|inner| freeze_inner(&inner, cells, depth + 1));
                                *lock_unpoisoned(&frozen_cell.slot) = snapped;
                                new_caps.push(Upvalue::Strong(frozen_cell));
                            }
                        }
                        other => new_caps.push(other.clone()),
                    }
                }
                Data::Closure(Box::new(Closure {
                    lambda: Arc::clone(&c.lambda),
                    captures: new_caps,
                    rec_groups: c.rec_groups.clone(),
                }))
            }
            Data::List(xs) => Data::list(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            Data::Tuple(xs) => Data::tuple(
                xs.iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            Data::Record(r) => Data::record(
                r.iter()
                    .map(|(k, v)| (k.clone(), freeze_inner(v, cells, depth + 1)))
                    .collect(),
            ),
            Data::Label(l) => {
                Data::label(l.0.clone(), freeze_inner(&l.1, cells, depth + 1))
            }
            Data::PartialBuiltin(pb) => Data::partial_builtin(
                pb.0.builtin,
                pb.0.args
                    .iter()
                    .map(|x| freeze_inner(x, cells, depth + 1))
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut cells = HashMap::new();
    freeze_inner(root, &mut cells, 0)
}

/// Structural equality helper for [`EffectTrace`] replay that compares
/// `Data::Closure` payloads by bytecode (`Lambda`) and dereferenced upvalue
/// contents (and `Data::Effect` values by name / reserved id) instead of raw
/// heap `Arc::as_ptr` addresses or fresh generative `EffectId`s.
fn replay_data_eq(left: &Data, right: &Data) -> bool {
    use crate::common::{closure::Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 500_000;
    let mut visited_cells: HashSet<(usize, usize)> = HashSet::new();
    let mut visited_heaps: HashSet<((u8, usize, usize), (u8, usize, usize))> = HashSet::new();
    let mut stack: Vec<(Data, Data)> = vec![(left.clone(), right.clone())];
    let mut visits = 0usize;

    while let Some((a, b)) = stack.pop() {
        if let (Some(ida), Some(idb)) = (a.heap_identity(), b.heap_identity()) {
            if ida == idb || !visited_heaps.insert((ida, idb)) {
                continue;
            }
        }
        visits += 1;
        if visits > MAX_VISITS {
            return false;
        }
        match (a, b) {
            (Data::Effect(ea), Data::Effect(eb)) => {
                // Generative user EffectIds (>= 100) differ across runs; match
                // reserved ids strictly and generative effects by effect name.
                if ea.0 .0 < 100 || eb.0 .0 < 100 {
                    if ea.0 != eb.0 || ea.1 != eb.1 {
                        return false;
                    }
                } else if ea.1 != eb.1 {
                    return false;
                }
            }
            (Data::Closure(ca), Data::Closure(cb)) => {
                if ca.lambda != cb.lambda || ca.captures.len() != cb.captures.len() {
                    return false;
                }
                for (ua, ub) in ca.captures.iter().zip(cb.captures.iter()) {
                    match (ua, ub) {
                        (Upvalue::Strong(xa), Upvalue::Strong(xb)) => {
                            let pa = Arc::as_ptr(xa) as usize;
                            let pb = Arc::as_ptr(xb) as usize;
                            if pa == pb || !visited_cells.insert((pa, pb)) {
                                continue;
                            }
                            let va = lock_unpoisoned(&xa.slot).clone();
                            let vb = lock_unpoisoned(&xb.slot).clone();
                            match (va, vb) {
                                (Some(da), Some(db)) => stack.push((da, db)),
                                (None, None) => {}
                                _ => return false,
                            }
                        }
                        (
                            Upvalue::WeakGroup {
                                group: ga,
                                slot: sa,
                                ..
                            },
                            Upvalue::WeakGroup {
                                group: gb,
                                slot: sb,
                                ..
                            },
                        ) => {
                            if sa != sb {
                                return false;
                            }
                            match (ga.upgrade(), gb.upgrade()) {
                                (Some(a_grp), Some(b_grp)) => {
                                    let pa = Arc::as_ptr(&a_grp) as usize ^ (*sa << 1);
                                    let pb = Arc::as_ptr(&b_grp) as usize ^ (*sb << 1);
                                    if pa == pb || !visited_cells.insert((pa, pb)) {
                                        continue;
                                    }
                                    let va = lock_unpoisoned(&a_grp.slots)
                                        .get(*sa)
                                        .and_then(|o| o.clone());
                                    let vb = lock_unpoisoned(&b_grp.slots)
                                        .get(*sb)
                                        .and_then(|o| o.clone());
                                    match (va, vb) {
                                        (Some(da), Some(db)) => stack.push((da, db)),
                                        (None, None) => {}
                                        _ => return false,
                                    }
                                }
                                (None, None) => {}
                                _ => return false,
                            }
                        }
                        _ => return false,
                    }
                }
            }
            (Data::List(la), Data::List(lb)) => {
                if la.len() != lb.len() {
                    return false;
                }
                for (xa, xb) in la.iter().zip(lb.iter()) {
                    if is_primitive_scalar(xa) && is_primitive_scalar(xb) {
                        if !matches!((xa, xb), (Data::Effect(_), Data::Effect(_))) && xa != xb {
                            return false;
                        }
                        if let (Data::Effect(ea), Data::Effect(eb)) = (xa, xb) {
                            if ea.1 != eb.1 || ((ea.0 .0 < 100 || eb.0 .0 < 100) && ea.0 != eb.0) {
                                return false;
                            }
                        }
                    } else {
                        stack.push((xa.clone(), xb.clone()));
                    }
                }
            }
            (Data::Tuple(ta), Data::Tuple(tb)) => {
                if ta.len() != tb.len() {
                    return false;
                }
                for (xa, xb) in ta.iter().zip(tb.iter()) {
                    if is_primitive_scalar(xa) && is_primitive_scalar(xb)
                        && !matches!(xa, Data::Effect(_))
                    {
                        if xa != xb {
                            return false;
                        }
                    } else {
                        stack.push((xa.clone(), xb.clone()));
                    }
                }
            }
            (Data::Record(ra), Data::Record(rb)) => {
                if ra.len() != rb.len() {
                    return false;
                }
                for ((ka, va), (kb, vb)) in ra.iter().zip(rb.iter()) {
                    if ka != kb {
                        return false;
                    }
                    stack.push((va.clone(), vb.clone()));
                }
            }
            (Data::Map(ma), Data::Map(mb)) => {
                if ma.len() != mb.len() {
                    return false;
                }
                let positional_ok = ma
                    .iter()
                    .zip(mb.iter())
                    .all(|((ka, va), (kb, vb))| replay_data_eq(ka, kb) && replay_data_eq(va, vb));
                if !positional_ok {
                    // Fallback for maps whose keys include `Closure`s whose
                    // `Upvalue::cmp` heap-address order changed between runs.
                    if ma.len() > 256 {
                        return false;
                    }
                    let mut matched = vec![false; mb.len()];
                    for (ka, va) in ma.iter() {
                        let mut found = false;
                        for (idx, (kb, vb)) in mb.iter().enumerate() {
                            if !matched[idx] && replay_data_eq(ka, kb) && replay_data_eq(va, vb) {
                                matched[idx] = true;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            return false;
                        }
                    }
                }
            }
            (Data::Set(sa), Data::Set(sb)) => {
                if sa.len() != sb.len() {
                    return false;
                }
                let positional_ok = sa
                    .iter()
                    .zip(sb.iter())
                    .all(|(xa, xb)| replay_data_eq(xa, xb));
                if !positional_ok {
                    if sa.len() > 256 {
                        return false;
                    }
                    let mut matched = vec![false; sb.len()];
                    for xa in sa.iter() {
                        let mut found = false;
                        for (idx, xb) in sb.iter().enumerate() {
                            if !matched[idx] && replay_data_eq(xa, xb) {
                                matched[idx] = true;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            return false;
                        }
                    }
                }
            }
            (Data::Label(la), Data::Label(lb)) => {
                if la.0 != lb.0 {
                    return false;
                }
                stack.push((la.1.clone(), lb.1.clone()));
            }
            (Data::PartialBuiltin(pa), Data::PartialBuiltin(pb)) => {
                if pa.0.builtin != pb.0.builtin || pa.0.args.len() != pb.0.args.len() {
                    return false;
                }
                for (xa, xb) in pa.0.args.iter().zip(pb.0.args.iter()) {
                    stack.push((xa.clone(), xb.clone()));
                }
            }
            (Data::HostFn(ha), Data::HostFn(hb)) => {
                if ha.name() != hb.name() || ha.is_pure() != hb.is_pure() {
                    return false;
                }
            }
            (x, y) => {
                if x != y {
                    return false;
                }
            }
        }
    }
    true
}

/// Returns `true` if `func` or any item in `items` transitively references a
/// `Closure` executing `Opcode::SaveCap` against a captured outer `mut` cell,
/// or any live continuation/handler handle (`Continuation`/`Decliner`/`RestartInvoker`).
/// Deduplicates compound heap nodes by `heap_identity` and skips primitive
/// scalars inline so large pure inputs (e.g. 100,000+ integers) and shared DAGs
/// pass cleanly while pathological graphs still fail closed.
#[cfg(feature = "std")]
fn data_has_shared_mut_or_continuation(func: &Data, items: &[Data]) -> bool {
    use crate::common::{closure::Upvalue, sync::lock_unpoisoned};

    const MAX_VISITS: usize = 250_000;
    let mut visited_heaps: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut visited_cells: HashSet<usize> = HashSet::new();
    let mut visited_groups: HashSet<(usize, usize)> = HashSet::new();
    let mut visits = 0usize;

    enum WorkItem<'a> {
        Borrowed(&'a Data),
        Owned(Data),
    }

    let mut work: Vec<WorkItem<'_>> = Vec::new();
    if !is_primitive_scalar(func) {
        work.push(WorkItem::Borrowed(func));
    }
    for it in items {
        if !is_primitive_scalar(it) {
            work.push(WorkItem::Borrowed(it));
        }
    }

    while let Some(wi) = work.pop() {
        let item: &Data = match &wi {
            WorkItem::Borrowed(d) => d,
            WorkItem::Owned(d) => d,
        };
        if is_primitive_scalar(item) {
            continue;
        }
        if let Some(id) = item.heap_identity() {
            if !visited_heaps.insert(id) {
                continue;
            }
        }
        visits += 1;
        if visits > MAX_VISITS {
            return true;
        }
        match item {
            Data::Continuation(_) | Data::Decliner(_) | Data::RestartInvoker(_) => {
                return true;
            }
            Data::HostFn(hf) => {
                if !hf.is_pure() {
                    return true;
                }
            }
            Data::Lambda(l) => {
                for constant in &l.constants {
                    if !is_primitive_scalar(constant) {
                        work.push(WorkItem::Owned(constant.clone()));
                    }
                }
            }
            Data::Closure(c) => {
                if c.lambda.mutated_captures().into_iter().any(|m| m) {
                    return true;
                }
                for constant in &c.lambda.constants {
                    if !is_primitive_scalar(constant) {
                        work.push(WorkItem::Owned(constant.clone()));
                    }
                }
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            let ptr = Arc::as_ptr(cell) as usize;
                            if visited_cells.insert(ptr) {
                                if let Some(val) = lock_unpoisoned(&cell.slot).clone() {
                                    if !is_primitive_scalar(&val) {
                                        work.push(WorkItem::Owned(val));
                                    }
                                }
                            }
                        }
                        Upvalue::WeakGroup { group, slot, .. } => {
                            if let Some(strong) = group.upgrade() {
                                let ptr = Arc::as_ptr(&strong) as usize;
                                if visited_groups.insert((ptr, *slot)) {
                                    let val_opt = lock_unpoisoned(&strong.slots)
                                        .get(*slot)
                                        .and_then(|o| o.clone());
                                    if let Some(val) = val_opt {
                                        if !is_primitive_scalar(&val) {
                                            work.push(WorkItem::Owned(val));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    let ptr = Arc::as_ptr(grp) as usize;
                    let slot_vals: Vec<(usize, Data)> = lock_unpoisoned(&grp.slots)
                        .iter()
                        .enumerate()
                        .filter_map(|(i, o)| o.clone().map(|v| (i, v)))
                        .collect();
                    for (slot_idx, val) in slot_vals {
                        if visited_groups.insert((ptr, slot_idx)) && !is_primitive_scalar(&val) {
                            work.push(WorkItem::Owned(val));
                        }
                    }
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        work.push(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    if !is_primitive_scalar(x) {
                        work.push(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Record(rec) => {
                for (_, v) in rec.iter() {
                    if !is_primitive_scalar(v) {
                        work.push(WorkItem::Owned(v.clone()));
                    }
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    if !is_primitive_scalar(k) {
                        work.push(WorkItem::Owned(k.clone()));
                    }
                    if !is_primitive_scalar(v) {
                        work.push(WorkItem::Owned(v.clone()));
                    }
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    if !is_primitive_scalar(x) {
                        work.push(WorkItem::Owned(x.clone()));
                    }
                }
            }
            Data::Label(lbl) => {
                if !is_primitive_scalar(&lbl.1) {
                    work.push(WorkItem::Owned(lbl.1.clone()));
                }
            }
            Data::PartialBuiltin(pb) => {
                for arg in &pb.0.args {
                    if !is_primitive_scalar(arg) {
                        work.push(WorkItem::Owned(arg.clone()));
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Estimates heap footprint of a parallel worker return value against a shared
/// atomic memory budget before retaining it in output vectors, deduplicating
/// shared DAG subgraphs via `heap_identity`.
#[cfg(feature = "std")]
fn charge_shared_data_bytes(
    val: &Data,
    shared_mem: &std::sync::atomic::AtomicUsize,
) -> Result<(), HostError> {
    use crate::common::{
        closure::{Upvalue, UpvalueCell},
        sync::lock_unpoisoned,
    };
    use std::sync::atomic::Ordering;
    enum Work<'a> {
        Borrowed(&'a Data),
        Owned(Data),
    }
    let mut visited: HashSet<(u8, usize, usize)> = HashSet::new();
    let mut visited_cells: HashSet<u64> = HashSet::new();
    let mut visited_groups: HashSet<u64> = HashSet::new();
    let mut bytes = 0usize;
    let mut visits = 0usize;
    let mut stack: Vec<Work<'_>> = vec![Work::Borrowed(val)];
    while let Some(item) = stack.pop() {
        let d: &Data = match &item {
            Work::Borrowed(x) => x,
            Work::Owned(x) => x,
        };
        bytes = bytes.saturating_add(core::mem::size_of::<Data>());
        if let Some(id) = d.heap_identity() {
            if !visited.insert(id) {
                continue;
            }
        }
        visits += 1;
        if visits > 250_000 {
            return Err(HostError::Runtime(Trace::error(
                "Resource",
                "Parallel output exceeded value node budget",
                vec![],
            )));
        }
        match d {
            Data::String(s) => bytes = bytes.saturating_add(s.len()),
            Data::Keyword(k) => bytes = bytes.saturating_add(k.len()),
            Data::Bytes(b) => bytes = bytes.saturating_add(b.len()),
            Data::FloatArray(f) => bytes = bytes.saturating_add(f.len().saturating_mul(8)),
            Data::Regex(rx) => bytes = bytes.saturating_add(rx.source.len()),
            Data::Kind(k) => bytes = bytes.saturating_add(k.len()),
            Data::Rat(_) => {
                bytes = bytes.saturating_add(core::mem::size_of::<crate::common::rat::Rat>())
            }
            Data::UserData(_) | Data::HostFn(_) => bytes = bytes.saturating_add(64),
            Data::Closure(c) => {
                bytes = bytes.saturating_add(
                    core::mem::size_of::<Closure>().saturating_add(
                        c.captures
                            .len()
                            .saturating_mul(core::mem::size_of::<Upvalue>()),
                    ),
                );
                for up in &c.captures {
                    match up {
                        Upvalue::Strong(cell) => {
                            if visited_cells.insert(cell.id()) {
                                bytes = bytes.saturating_add(core::mem::size_of::<UpvalueCell>());
                                if let Some(v) = lock_unpoisoned(&cell.slot).clone() {
                                    stack.push(Work::Owned(v));
                                }
                            }
                        }
                        Upvalue::WeakGroup { group, .. } => {
                            if let Some(strong) = group.upgrade() {
                                if visited_groups.insert(strong.id()) {
                                    let vals: Vec<Data> = lock_unpoisoned(&strong.slots)
                                        .iter()
                                        .filter_map(|o| o.clone())
                                        .collect();
                                    for v in vals {
                                        stack.push(Work::Owned(v));
                                    }
                                }
                            }
                        }
                    }
                }
                for grp in &c.rec_groups {
                    if visited_groups.insert(grp.id()) {
                        let vals: Vec<Data> = lock_unpoisoned(&grp.slots)
                            .iter()
                            .filter_map(|o| o.clone())
                            .collect();
                        for v in vals {
                            stack.push(Work::Owned(v));
                        }
                    }
                }
            }
            Data::PartialBuiltin(pb) => {
                for arg in &pb.0.args {
                    stack.push(Work::Owned(arg.clone()));
                }
            }
            Data::List(xs) => {
                for x in xs.iter() {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            Data::Tuple(xs) => {
                for x in xs.iter() {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            Data::Record(r) => {
                for (k, v) in r.iter() {
                    bytes = bytes.saturating_add(k.len());
                    stack.push(Work::Owned(v.clone()));
                }
            }
            Data::Map(m) => {
                for (k, v) in m.iter() {
                    stack.push(Work::Owned(k.clone()));
                    stack.push(Work::Owned(v.clone()));
                }
            }
            Data::Set(s) => {
                for x in s.iter() {
                    stack.push(Work::Owned(x.clone()));
                }
            }
            Data::Label(l) => {
                bytes = bytes.saturating_add(l.0.len());
                stack.push(Work::Owned(l.1.clone()));
            }
            _ => {}
        }
    }
    if bytes == 0 {
        return Ok(());
    }
    let mut cur = shared_mem.load(Ordering::Acquire);
    loop {
        if bytes > cur {
            return Err(HostError::Runtime(Trace::error(
                "Resource",
                &format!(
                    "Parallel memory budget exceeded ({} bytes requested, {} bytes remaining)",
                    bytes, cur
                ),
                vec![],
            )));
        }
        match shared_mem.compare_exchange_weak(
            cur,
            cur - bytes,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => return Ok(()),
            Err(actual) => cur = actual,
        }
    }
}

/// Validates that a resolved `SocketAddr` IP is permitted for `requested_host`:
/// literal IPs must match the allowlisted literal; `"localhost"` may resolve
/// only to loopback; domain names may resolve only to globally routable IPs
/// (blocking DNS-rebinding SSRF to loopback, RFC1918, and cloud metadata IPs).
#[cfg(feature = "std")]
pub(crate) fn tcp_resolved_ip_permitted(requested_host: &str, ip: std::net::IpAddr) -> bool {
    let bare = requested_host
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .unwrap_or(requested_host);
    if let Ok(lit) = bare.parse::<std::net::IpAddr>() {
        return lit == ip;
    }
    if bare == "localhost" {
        return ip.is_loopback();
    }
    !is_non_global_ip(ip)
}

/// Bounded multi-core worker implementation shared by [`Host::par_call`],
/// [`Host::par_call_with_threads`], and [`Host::with_par`] (`std.par`).
#[cfg(feature = "std")]
fn run_par_call_impl<A: Inject + Send, R: Inject + Send>(
    func: &Data,
    inputs: Vec<A>,
    max_threads: usize,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
) -> Result<Vec<R>, HostError> {
    let (res, _, _) =
        run_par_call_with_usage(func, inputs, max_threads, max_frames, step_budget, memory_budget);
    res
}

#[cfg(feature = "std")]
fn run_par_call_with_usage<A: Inject + Send, R: Inject + Send>(
    func: &Data,
    inputs: Vec<A>,
    max_threads: usize,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
) -> (Result<Vec<R>, HostError>, usize, usize) {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    if inputs.is_empty() {
        return (Ok(Vec::new()), 0, 0);
    }
    match func {
        Data::Closure(c) => {
            if let Err(msg) = c.lambda.verify_callable_detailed(c.captures.len()) {
                return (Err(HostError::Runtime(Trace::error("Bytecode", &msg, vec![]))), 0, 0);
            }
        }
        Data::Lambda(l) => {
            if !l.captures.is_empty() {
                return (
                    Err(HostError::Runtime(Trace::error(
                        "Bytecode",
                        "Expected zero-capture Lambda",
                        vec![],
                    ))),
                    0,
                    0,
                );
            }
            if let Err(msg) = l.verify_callable_detailed(0) {
                return (Err(HostError::Runtime(Trace::error("Bytecode", &msg, vec![]))), 0, 0);
            }
        }
        Data::HostFn(_)
        | Data::Builtin(_)
        | Data::PartialBuiltin(_)
        | Data::Keyword(_)
        | Data::Set(_) => {}
        Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {}
        other => {
            return (
                Err(HostError::TypeMismatch {
                    expected: "Function (Closure, HostFn, Builtin, or bare Label)",
                    actual: other.clone(),
                }),
                0,
                0,
            );
        }
    }

    let serialized: Vec<Data> = inputs.into_iter().map(A::serialize).collect();
    if data_has_shared_mut_or_continuation(func, &serialized) {
        return (
            Err(HostError::Runtime(Trace::error(
                "Concurrency",
                "Cannot execute a closure or input that mutates a captured outer `mut` variable or captures a live continuation in parallel (use call-local `mut` or pure functions instead)",
                vec![],
            ))),
            0,
            0,
        );
    }

    let shared_steps = step_budget.map(|b| Arc::new(AtomicUsize::new(b)));
    let shared_mem = memory_budget.map(|b| Arc::new(AtomicUsize::new(b)));
    let cancel = Arc::new(AtomicBool::new(false));

    let debit_one_step = |s_steps: Option<&Arc<AtomicUsize>>, cancel_flag: &Arc<AtomicBool>, what: &str| -> Result<(), HostError> {
        if let Some(ss) = s_steps {
            let mut cur = ss.load(Ordering::Acquire);
            loop {
                if cur == 0 {
                    cancel_flag.store(true, Ordering::Release);
                    return Err(HostError::Runtime(Trace::error(
                        "Budget",
                        &format!("Parallel {} exceeded shared instruction step budget", what),
                        vec![],
                    )));
                }
                match ss.compare_exchange_weak(cur, cur - 1, Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => return Ok(()),
                    Err(actual) => cur = actual,
                }
            }
        }
        Ok(())
    };

    let run_chunk = |func_clone: &Data,
                     chunk: Vec<Data>,
                     s_steps: Option<&Arc<AtomicUsize>>,
                     s_mem: Option<&Arc<AtomicUsize>>,
                     cancel_flag: &Arc<AtomicBool>,
                     worker_count: usize|
     -> Result<Vec<R>, HostError> {
        let mut local_out = Vec::with_capacity(chunk.len());
        for arg in chunk {
            if cancel_flag.load(Ordering::Acquire) {
                return Err(HostError::Runtime(Trace::error(
                    "Parallel",
                    "Parallel worker cancelled after sibling worker error",
                    vec![],
                )));
            }
            let raw = match func_clone {
                Data::Closure(c) => {
                    let span = c.lambda.index_span(0);
                    let mut fiber = Fiber::init_call((**c).clone(), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::Lambda(l) if l.captures.is_empty() => {
                    let span = l.index_span(0);
                    let mut fiber = Fiber::init_call(Closure::wrap(Arc::clone(l)), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::Builtin(_) | Data::PartialBuiltin(_) | Data::Keyword(_) | Data::Set(_) => {
                    let span = Span::point(&Source::source("<host>"), 0);
                    let mut fiber = Fiber::init_call_value(func_clone.clone(), arg, span)
                        .with_max_frames(max_frames);
                    if let Some(sm) = s_mem {
                        fiber = fiber.with_shared_memory_budget(Arc::clone(sm));
                    }
                    match fiber.eval_shared_budget(
                        s_steps.cloned(),
                        Arc::clone(cancel_flag),
                        worker_count,
                    ) {
                        Ok(v) => v,
                        Err(t) => {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(HostError::Runtime(t));
                        }
                    }
                }
                Data::HostFn(hf) => {
                    debit_one_step(s_steps, cancel_flag, "HostFn")?;
                    let res = hf.invoke(arg).map_err(|msg| {
                        cancel_flag.store(true, Ordering::Release);
                        HostError::Runtime(Trace::error(
                            "HostFn",
                            &msg,
                            vec![Span::point(&Source::source("<host>"), 0)],
                        ))
                    })?;
                    if let Some(sm) = s_mem {
                        if let Err(e) = charge_shared_data_bytes(&res, sm) {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(e);
                        }
                    }
                    res
                }
                Data::Label(lbl) if matches!(lbl.1, Data::Unit) => {
                    debit_one_step(s_steps, cancel_flag, "Label")?;
                    let res = Data::label(lbl.0.clone(), arg);
                    if let Some(sm) = s_mem {
                        if let Err(e) = charge_shared_data_bytes(&res, sm) {
                            cancel_flag.store(true, Ordering::Release);
                            return Err(e);
                        }
                    }
                    res
                }
                _ => unreachable!(),
            };
            local_out.push(deserialize_as::<R>(raw)?);
        }
        Ok(local_out)
    };

    // Cap OS worker count to <= 256 and execute inline when workers == 1 (zero spawn cost).
    let workers = max_threads.clamp(1, 256).min(serialized.len());
    // MED-1: Charge an explicit step penalty per spawned OS worker thread so
    // repeated tiny `Par-Map` loops cannot amplify OS thread-creation CPU cost.
    const THREAD_SPAWN_STEP_PENALTY: usize = 256;
    let res: Result<Vec<R>, HostError> = if workers == 1 {
        run_chunk(
            func,
            serialized,
            shared_steps.as_ref(),
            shared_mem.as_ref(),
            &cancel,
            1,
        )
    } else {
        let spawn_cost = workers.saturating_mul(THREAD_SPAWN_STEP_PENALTY);
        let spawn_budget_ok = if let Some(ref ss) = shared_steps {
            let mut cur = ss.load(Ordering::Acquire);
            loop {
                if cur < spawn_cost {
                    break false;
                }
                match ss.compare_exchange_weak(
                    cur,
                    cur - spawn_cost,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => break true,
                    Err(actual) => cur = actual,
                }
            }
        } else {
            true
        };
        if !spawn_budget_ok {
            Err(HostError::Runtime(Trace::error(
                "Budget",
                "Parallel thread-spawn step budget exceeded",
                vec![],
            )))
        } else {
            let chunk_size = serialized.len().div_ceil(workers);
            let mut chunks: Vec<Vec<Data>> = Vec::with_capacity(workers);
            let mut iter = serialized.into_iter();
            while chunks.len() < workers {
                let chunk: Vec<Data> = iter.by_ref().take(chunk_size).collect();
                if chunk.is_empty() {
                    break;
                }
                chunks.push(chunk);
            }
            let actual_workers = chunks.len().max(1);

            enum ChunkTask<'s, R> {
                Spawned(std::thread::ScopedJoinHandle<'s, Result<Vec<R>, HostError>>),
                Inline(Result<Vec<R>, HostError>),
            }

            std::thread::scope(|s| {
                let mut tasks: Vec<ChunkTask<'_, R>> = Vec::with_capacity(chunks.len());
                for chunk in chunks {
                    let func_clone = func.clone();
                    let s_steps = shared_steps.clone();
                    let s_mem = shared_mem.clone();
                    let cancel_flag = Arc::clone(&cancel);
                    let builder = std::thread::Builder::new();
                    // Move `chunk` only if thread creation succeeds; on OS thread
                    // limit (EAGAIN/ENOMEM), run inline instead of panicking host.
                    let fallback_box = Arc::new(std::sync::Mutex::new(Some(chunk)));
                    let worker_box = Arc::clone(&fallback_box);
                    let func_for_thread = func_clone.clone();
                    let s_steps_t = s_steps.clone();
                    let s_mem_t = s_mem.clone();
                    let cancel_t = Arc::clone(&cancel_flag);
                    match builder.spawn_scoped(s, move || {
                        // HIGH-5: Catch any worker panic inside the thread so
                        // `std::thread::scope` never re-panics or double-panics
                        // the host process when multiple workers fail.
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let my_chunk = worker_box
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .take()
                                .unwrap_or_default();
                            run_chunk(
                                &func_for_thread,
                                my_chunk,
                                s_steps_t.as_ref(),
                                s_mem_t.as_ref(),
                                &cancel_t,
                                actual_workers,
                            )
                        })) {
                            Ok(res) => res,
                            Err(_) => {
                                cancel_t.store(true, Ordering::Release);
                                Err(HostError::Runtime(Trace::error(
                                    "Parallel",
                                    "Worker thread panicked during parallel worker execution",
                                    vec![],
                                )))
                            }
                        }
                    }) {
                        Ok(handle) => tasks.push(ChunkTask::Spawned(handle)),
                        Err(_) => {
                            let my_chunk = fallback_box
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .take()
                                .unwrap_or_default();
                            tasks.push(ChunkTask::Inline(run_chunk(
                                &func_clone,
                                my_chunk,
                                s_steps.as_ref(),
                                s_mem.as_ref(),
                                &cancel_flag,
                                actual_workers,
                            )));
                        }
                    }
                }
                let mut out = Vec::new();
                let mut first_err: Option<HostError> = None;
                // HIGH-5: Always join EVERY spawned worker before returning
                // so no unjoined panicked handle can trigger a scope abort.
                for task in tasks {
                    let part = match task {
                        ChunkTask::Spawned(h) => match h.join() {
                            Ok(r) => r,
                            Err(_) => {
                                cancel.store(true, Ordering::Release);
                                Err(HostError::Runtime(Trace::error(
                                    "Parallel",
                                    "Worker thread panicked during parallel worker execution",
                                    vec![],
                                )))
                            }
                        },
                        ChunkTask::Inline(r) => r,
                    };
                    match part {
                        Ok(v) if first_err.is_none() => out.extend(v),
                        Ok(_) => {}
                        Err(e) => {
                            // Prefer Budget/Resource errors over secondary sibling cancellation errors.
                            let is_cancel = matches!(
                                &e,
                                HostError::Runtime(t) if t.kind() == "Parallel" && t.to_string().contains("cancelled")
                            );
                            if first_err.is_none()
                                || (!is_cancel
                                    && matches!(&first_err, Some(HostError::Runtime(t)) if t.kind() == "Parallel"))
                            {
                                first_err = Some(e);
                            }
                        }
                    }
                }
                if let Some(err) = first_err {
                    return Err(err);
                }
                Ok(out)
            })
        }
    };

    // Always report consumed steps & bytes (on BOTH Ok and Err) so failing
    // `Par-Map` invocations inside `defer` chains cannot amplify budgets.
    let consumed_steps = match (step_budget, shared_steps.as_ref()) {
        (Some(init), Some(rem)) => init.saturating_sub(rem.load(Ordering::Acquire)),
        _ => 0,
    };
    let consumed_bytes = match (memory_budget, shared_mem.as_ref()) {
        (Some(init), Some(rem)) => init.saturating_sub(rem.load(Ordering::Acquire)),
        _ => 0,
    };
    (res, consumed_steps, consumed_bytes)
}

#[cfg(all(test, feature = "std"))]
mod tcp_ssrf_tests {
    use super::*;
    use std::net::IpAddr;

    #[test]
    fn tcp_resolved_ip_blocks_dns_rebinding_ssrf_and_permits_explicit_literals() {
        let parse = |s: &str| s.parse::<IpAddr>().unwrap();
        // Domain names must never connect to loopback, RFC1918, IMDS, CGNAT, ULA, or mapped IPv4.
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("169.254.169.254")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("10.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("172.16.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("192.168.1.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("100.64.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("0.0.0.0")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("fe80::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("fc00::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:169.254.169.254")));
        // MED-3: IPv6 tunnel / translation / discard / benchmark / SIIT prefixes blocked.
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2002:7f00:0001::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2001:0000::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("64:ff9b::7f00:1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("64:ff9b:1::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("100::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("2001:2::1")));
        assert!(!tcp_resolved_ip_permitted("evil.example", parse("::ffff:0:127.0.0.1")));
        // Global IPs are permitted for allowlisted domains.
        assert!(tcp_resolved_ip_permitted("api.example", parse("93.184.216.34")));
        assert!(tcp_resolved_ip_permitted("api.example", parse("2606:2800:220:1::1")));
        // Explicit literal IPs and localhost are permitted only for their exact targets.
        assert!(tcp_resolved_ip_permitted("127.0.0.1", parse("127.0.0.1")));
        assert!(!tcp_resolved_ip_permitted("127.0.0.1", parse("169.254.169.254")));
        assert!(tcp_resolved_ip_permitted("localhost", parse("127.0.0.1")));
        assert!(tcp_resolved_ip_permitted("localhost", parse("::1")));
        assert!(!tcp_resolved_ip_permitted("localhost", parse("169.254.169.254")));
    }
}
