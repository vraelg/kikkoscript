//! Ergonomic, capability-based Rust embedding & sandboxing API for KikkoScript.
//!
//! [`Host`] provides a 100%-safe-Rust, zero-ambient-IO execution host designed
//! for embedding KikkoScript inside Rust applications (such as Kikko and NixOS
//! tooling):
//!
//! - **Static type & effect verification on by default** (can be toggled via
//!   [`Host::with_typecheck`]).
//! - **Capability-based effects**: Scripts cannot perform IO, read environment
//!   variables, or touch files unless the host explicitly registers typed
//!   `#[derive(Effect)]` handlers ([`Host::on_effect`], [`Host::with_io`],
//!   [`Host::with_env_map`], [`Host::with_read_root`]).
//! - **First-class Lisp-grade condition & restart hooks**: Register Rust-side
//!   policies via [`Host::on_condition`] and [`Host::on_warning`] that can
//!   inspect active restarts and resume with [`ResumeSignal::InvokeRestart`] or
//!   [`ResumeSignal::Value`].
//! - **Deterministic resource sandboxing**: [`Host::sandbox`] caps both VM
//!   instruction steps (`step_budget`) and call-stack depth (`max_frames`).

use std::{
    any::type_name,
    collections::BTreeMap,
    error::Error,
    fmt, fs, io,
    path::{Path, PathBuf},
    sync::Arc,
};

use crate::{
    common::{
        closure::Closure,
        data::Data,
        effect::Effect as RaisedEffect,
        inject::Inject,
        module::Module,
        source::Source,
        EffectType,
    },
    compile, compile_checked, compile_module, compile_module_checked, compile_module_with_prelude,
    compile_module_with_prelude_checked, compile_with_prelude, compile_with_prelude_checked,
    compiler::syntax::Syntax,
    kernel::{self, ReadEnv, ReadFile},
    vm::{
        fiber::{Fiber, ResumeSignal, DEFAULT_MAX_FRAMES},
        trace::Trace,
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
    Io(io::Error),
    /// Script returned a value that did not deserialize into the requested Rust
    /// [`Inject`] type.
    TypeMismatch {
        expected: &'static str,
        actual: Data,
    },
}

impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostError::Syntax(err) => write!(f, "{}", err),
            HostError::Runtime(trace) => write!(f, "{}", trace),
            HostError::Io(err) => write!(f, "Host IO error: {}", err),
            HostError::TypeMismatch { expected, actual } => write!(
                f,
                "Host type mismatch: expected Rust `{}` but script evaluated to `{}`",
                expected, actual
            ),
        }
    }
}

impl Error for HostError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            HostError::Syntax(err) => Some(err),
            HostError::Runtime(trace) => Some(trace),
            HostError::Io(err) => Some(err),
            HostError::TypeMismatch { .. } => None,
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

/// Capability-based KikkoScript embedding host and sandbox.
pub struct Host<'a> {
    use_prelude: bool,
    typecheck: bool,
    max_frames: usize,
    step_budget: Option<usize>,
    memory_budget: Option<usize>,
    effect_handlers: Vec<EffectHandler<'a>>,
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
            use_prelude: true,
            typecheck: true,
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            effect_handlers: Vec::new(),
            condition_handlers: Vec::new(),
            warning_handler: None,
        }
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

    /// Sets the maximum non-tail call-frame depth for executed fibers.
    pub fn with_max_frames(mut self, max_frames: usize) -> Self {
        self.max_frames = max_frames;
        self
    }

    /// Sets a deterministic VM instruction step budget per script invocation.
    pub fn with_step_budget(mut self, step_budget: usize) -> Self {
        self.step_budget = Some(step_budget);
        self
    }

    /// Sets a cumulative heap allocation budget (in bytes) per script invocation.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.memory_budget = Some(bytes);
        self
    }

    /// Grants the standard kernel IO effects (`Write`, `Show`, `Choice`),
    /// routing `Write` payloads into `writer`.
    pub fn with_io(mut self, writer: &'a mut dyn io::Write) -> Self {
        self.effect_handlers.push(Box::new(move |effect| {
            // Leave warnings to `warning_handler` so host warning hooks work
            // even when `with_io` is installed.
            if effect.is_warning() {
                return None;
            }
            kernel::handle_io(effect, writer)
                .map(|res| res.map(ResumeSignal::Value))
        }));
        self
    }

    /// Grants sandboxed, read-only `Read-Env` lookups backed strictly by the
    /// explicit `env` allowlist map (returns `Some value` or `None` to scripts;
    /// never reads ambient process environment variables).
    pub fn with_env_map(self, env: BTreeMap<String, String>) -> Self {
        self.on_effect::<ReadEnv, Option<String>, _>(move |ReadEnv(key)| {
            Ok(env.get(&key).cloned())
        })
    }

    /// Grants sandboxed, read-only `Read-File` access jailed strictly within
    /// `root_dir`, enforcing [`SANDBOX_MAX_READ_BYTES`] and rejecting symlinks
    /// escaping `root_dir`, directories, FIFOs, sockets, and device nodes.
    pub fn with_read_root(self, root_dir: impl AsRef<Path>) -> Self {
        self.with_read_root_max_bytes(root_dir, SANDBOX_MAX_READ_BYTES)
    }

    /// Like [`Host::with_read_root`], with an explicit maximum readable file
    /// size in bytes.
    pub fn with_read_root_max_bytes(
        self,
        root_dir: impl AsRef<Path>,
        max_bytes: usize,
    ) -> Self {
        use std::io::Read;
        let root: PathBuf = root_dir.as_ref().to_path_buf();
        self.on_effect::<ReadFile, Result<String, String>, _>(move |ReadFile(rel)| {
            let rel_path = Path::new(&rel);
            if rel_path.is_absolute() {
                return Ok(Err(format!(
                    "Access denied: absolute path '{}' is not permitted in sandbox",
                    rel
                )));
            }
            let canonical_root = match fs::canonicalize(&root) {
                Ok(p) => p,
                Err(err) => return Ok(Err(format!("Invalid sandbox root: {}", err))),
            };
            let candidate = canonical_root.join(rel_path);
            let canonical_target = match fs::canonicalize(&candidate) {
                Ok(p) => p,
                Err(err) => return Ok(Err(format!("Unable to open '{}': {}", rel, err))),
            };
            if !canonical_target.starts_with(&canonical_root) {
                return Ok(Err(format!(
                    "Access denied: '{}' escapes sandbox root",
                    rel
                )));
            }
            let file = match fs::File::open(&canonical_target) {
                Ok(f) => f,
                Err(err) => return Ok(Err(format!("Unable to open '{}': {}", rel, err))),
            };
            let meta = match file.metadata() {
                Ok(m) => m,
                Err(err) => return Ok(Err(format!("Unable to inspect '{}': {}", rel, err))),
            };
            if !meta.is_file() {
                return Ok(Err(format!(
                    "Access denied: '{}' is not a regular file",
                    rel
                )));
            }
            if meta.len() > max_bytes as u64 {
                return Ok(Err(format!(
                    "Access denied: '{}' exceeds sandbox read limit ({} > {} bytes)",
                    rel,
                    meta.len(),
                    max_bytes
                )));
            }
            let mut buf = Vec::with_capacity(meta.len().min(max_bytes as u64) as usize);
            let mut limited = file.take((max_bytes as u64).saturating_add(1));
            if let Err(err) = limited.read_to_end(&mut buf) {
                return Ok(Err(format!("Unable to read '{}': {}", rel, err)));
            }
            if buf.len() > max_bytes {
                return Ok(Err(format!(
                    "Access denied: '{}' exceeds sandbox read limit ({} bytes)",
                    rel, max_bytes
                )));
            }
            match String::from_utf8(buf) {
                Ok(contents) => Ok(Ok(contents)),
                Err(err) => Ok(Err(format!("Invalid UTF-8 in '{}': {}", rel, err))),
            }
        })
    }

    /// Registers a typed handler for an algebraic effect `E` derived via
    /// `#[derive(Effect)]`, automatically serializing the Rust return value `R`
    /// back into KikkoScript via [`Inject`].
    pub fn on_effect<E, R, F>(mut self, mut handler: F) -> Self
    where
        E: EffectType,
        R: Inject,
        F: FnMut(E) -> Result<R, String> + 'a,
    {
        self.effect_handlers.push(Box::new(move |effect| {
            let payload = effect.matches::<E>()?;
            Some(handler(payload).map(|ret| ResumeSignal::Value(R::serialize(ret))))
        }));
        self
    }

    /// Registers a typed effect handler returning a full [`ResumeSignal`]
    /// (allowing the handler to invoke active restarts as well as return values).
    pub fn on_effect_signal<E, F>(mut self, mut handler: F) -> Self
    where
        E: EffectType,
        F: FnMut(E) -> Result<ResumeSignal, String> + 'a,
    {
        self.effect_handlers.push(Box::new(move |effect| {
            let payload = effect.matches::<E>()?;
            Some(handler(payload))
        }));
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

    /// Compiles a single [`Source`] according to this host's prelude and
    /// type-checking settings.
    pub fn compile_source(&self, source: Arc<Source>) -> Result<Closure, HostError> {
        let closure = match (self.use_prelude, self.typecheck) {
            (true, true) => compile_with_prelude_checked(source)?.0,
            (true, false) => compile_with_prelude(source)?,
            (false, true) => compile_checked(source)?.0,
            (false, false) => compile(source)?,
        };
        Ok(closure)
    }

    /// Compiles a multi-file [`Module`] tree according to this host's prelude
    /// and type-checking settings.
    pub fn compile_module(&self, module: &Module) -> Result<Closure, HostError> {
        let closure = match (self.use_prelude, self.typecheck) {
            (true, true) => compile_module_with_prelude_checked(module)?.0,
            (true, false) => compile_module_with_prelude(module)?,
            (false, true) => compile_module_checked(module)?.0,
            (false, false) => compile_module(module)?,
        };
        Ok(closure)
    }

    /// Executes a pre-compiled [`Closure`] inside a fresh [`Fiber`] configured
    /// with this host's guardrails and registered handlers.
    pub fn run_closure(&mut self, closure: Closure) -> Result<Data, HostError> {
        let mut fiber = Fiber::init(closure).with_max_frames(self.max_frames);
        if let Some(budget) = self.step_budget {
            fiber = fiber.with_step_budget(budget);
        }
        if let Some(mem_budget) = self.memory_budget {
            fiber = fiber.with_memory_budget(mem_budget);
        }

        let effect_handlers = &mut self.effect_handlers;
        let condition_handlers = &mut self.condition_handlers;
        let warning_handler = &mut self.warning_handler;

        let result = fiber.eval_with_signal_handler(|effect| {
            if effect.is_warning() {
                if let Some(handler) = warning_handler.as_mut() {
                    return Some(handler(effect));
                }
                return Some(Ok(ResumeSignal::Value(Data::Unit)));
            }

            if effect.is_condition() {
                for handler in condition_handlers.iter_mut() {
                    if let Some(res) = handler(effect) {
                        return Some(res);
                    }
                }
                return None;
            }

            for handler in effect_handlers.iter_mut() {
                if let Some(res) = handler(effect) {
                    return Some(res);
                }
            }
            None
        })?;
        Ok(result)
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
    pub fn eval_file(&mut self, path: impl AsRef<Path>) -> Result<Data, HostError> {
        let source = Source::path(&path.as_ref().to_path_buf())?;
        self.eval_source(source)
    }

    /// Loads, compiles, and executes a single `.kk` file, deserializing its
    /// return value into `T: Inject`.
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
    pub fn eval_module_dir(&mut self, dir: impl AsRef<Path>) -> Result<Data, HostError> {
        let module = Module::new_from_dir(dir.as_ref())
            .map_err(|msg| HostError::Io(io::Error::new(io::ErrorKind::InvalidInput, msg)))?;
        self.eval_module(&module)
    }

    /// Loads, compiles, and executes a `.kk` module directory, deserializing
    /// its return value into `T: Inject`.
    pub fn eval_module_dir_as<T: Inject>(&mut self, dir: impl AsRef<Path>) -> Result<T, HostError> {
        let data = self.eval_module_dir(dir)?;
        deserialize_as::<T>(data)
    }
}

fn deserialize_as<T: Inject>(data: Data) -> Result<T, HostError> {
    let preview = data.clone();
    T::deserialize(data).ok_or(HostError::TypeMismatch {
        expected: type_name::<T>(),
        actual: preview,
    })
}
