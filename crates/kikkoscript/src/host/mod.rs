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
//!   `#[derive(Effect)]` handlers ([`Host::on_effect`], [`Host::with_stdout`],
//!   [`Host::with_env_map`], [`Host::with_read_root`]) or drive async effects
//!   via [`Host::eval_str_async`] / [`Host::run_closure_async`] on any executor
//!   (Tokio, async-std, smol, or a custom poll loop) with zero runtime deps.
//! - **First-class Lisp-grade condition & restart hooks**: Register Rust-side
//!   policies via [`Host::on_condition`] and [`Host::on_warning`].
//! - **Deterministic resource sandboxing & record/replay**: [`Host::sandbox`]
//!   caps steps, call frames, and cumulative heap growth; [`EffectTrace`]
//!   records and replays effectful runs offline.


use core::any::Any;

use crate::{
    common::{
        Data,
        effect::{Effect as RaisedEffect, EffectId},
        Inject,
        Source,
        Span,
        Ty, TyVarId,
        EffectType,
    },
    compat::*,
    compiler::syntax::Syntax,
    kernel::{
        ClockMonotonic, ClockNow, IsTty, OsArgs, OsUid, OsUidInfo, OsUmask, Random, ReadAllEnv,
        ReadEnv, ReadPassword, ReadPasswordSecret,
    },
    vm::fiber::{ResumeSignal, DEFAULT_MAX_FRAMES},
};

#[cfg(feature = "std")]
pub use crate::host_os::{
    os_which, validate_temp_base_dir, DEFAULT_MAX_HASH_BYTES, JailedDirCap, MAX_CSPRNG_BYTES,
};

/// Queries the current process real/effective/saved/fs UIDs, returning a typed
/// [`KernelError`](crate::KernelError) on failure.
#[cfg(feature = "std")]
pub fn current_os_all_uids() -> Result<[i64; 4], crate::KernelError> {
    crate::host_os::current_os_all_uids().map_err(crate::KernelError::new)
}

#[cfg(feature = "std")]
mod dir;
#[cfg(feature = "std")]
mod exec;
#[cfg(feature = "std")]
pub use exec::{
    classify_exec_env_key, validate_exec_env_allowlist_key, validate_exec_program_spec,
    ExecEnvKeyTier, MAX_EXEC_BATCH_LEN,
};
#[cfg(feature = "std")]
pub(crate) use exec::resolve_exec_program;
mod module;
#[cfg(feature = "std")]
mod net;
#[cfg(feature = "std")]
mod par;
mod replay;
mod runtime;
#[cfg(feature = "std")]
mod streams;
mod types;

pub use module::{HostModule, IntoHostFn};
pub use types::{
    Edition, EditionError, EffectEvent, EffectTrace, GlobalMismatchError, HostBytecode, HostError,
    TraceRedactionPolicy, TypeMismatchError, SANDBOX_MAX_FRAMES, SANDBOX_MAX_READ_BYTES,
    SANDBOX_MEMORY_BUDGET,
};

#[cfg(feature = "std")]
use exec::ExecPolicy;
use module::{insert_raw_fn, insert_typed_fn};
#[cfg(feature = "std")]
use par::ParPolicy;
#[cfg(feature = "std")]
use streams::HostStreams;
use types::{ConditionHandler, EffectHandler, WarningHandler};

/// Reusable, `Send + Sync` compile-time policy shared across [`Host`] instances.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompileConfig {
    pub edition: Edition,
    pub use_prelude: bool,
    pub typecheck: bool,
    pub strict_effects: bool,
    pub allow_macros: bool,
}

impl Default for CompileConfig {
    fn default() -> Self {
        CompileConfig {
            edition: Edition::default(),
            use_prelude: true,
            typecheck: true,
            strict_effects: false,
            allow_macros: true,
        }
    }
}

/// Reusable, `Send + Sync` sandbox resource limits shared across [`Host`] instances.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SandboxConfig {
    pub max_frames: usize,
    pub step_budget: Option<usize>,
    pub memory_budget: Option<usize>,
    pub max_parallel_threads: Option<usize>,
}

impl Default for SandboxConfig {
    fn default() -> Self {
        SandboxConfig {
            max_frames: DEFAULT_MAX_FRAMES,
            step_budget: None,
            memory_budget: None,
            max_parallel_threads: None,
        }
    }
}

impl SandboxConfig {
    /// Returns the default untrusted-plugin sandbox configuration with the
    /// given instruction step budget, [`SANDBOX_MAX_FRAMES`], and
    /// [`SANDBOX_MEMORY_BUDGET`].
    pub const fn sandbox(step_budget: usize) -> Self {
        SandboxConfig {
            max_frames: SANDBOX_MAX_FRAMES,
            step_budget: Some(step_budget),
            memory_budget: Some(SANDBOX_MEMORY_BUDGET),
            max_parallel_threads: None,
        }
    }
}

/// Bookkeeping flags for built-in host capabilities granted to a [`Host`].
#[derive(Debug, Default, Clone, Copy)]
struct RegisteredCaps {
    io: bool,
    stderr: bool,
    stdin: bool,
    term: bool,
    exit: bool,
    #[cfg(feature = "std")]
    forbid_exec_interactive: bool,
}

/// Registered runtime effect, condition, and warning handler callbacks.
#[derive(Default)]
struct EffectHandlers<'a> {
    named: HashMap<&'static str, EffectHandler<'a>>,
    fallback: Vec<EffectHandler<'a>>,
    conditions: Vec<ConditionHandler<'a>>,
    warning: Option<WarningHandler<'a>>,
}

#[cfg(feature = "std")]
pub(super) struct HashBudgetState {
    pub(super) max_bytes: std::sync::atomic::AtomicUsize,
    pub(super) active_budget_bytes: std::sync::atomic::AtomicUsize,
    pub(super) last_bytes: std::sync::atomic::AtomicU64,
}

#[cfg(feature = "std")]
impl HashBudgetState {
    fn new(max_bytes: usize) -> Self {
        Self {
            max_bytes: std::sync::atomic::AtomicUsize::new(max_bytes),
            active_budget_bytes: std::sync::atomic::AtomicUsize::new(usize::MAX),
            last_bytes: std::sync::atomic::AtomicU64::new(0),
        }
    }
}

/// RAII tracker held on [`Host`] for live `mktemp-dir` temporary directory
/// capabilities so even when an untrusted script exhausts VM budgets and skips
/// `defer`, dropping the [`Host`] still cleans up any remaining temp dirs on
/// disk safely.
#[cfg(feature = "std")]
pub(super) struct TempDirCleanupGuard(
    pub(super) Arc<std::sync::Mutex<Vec<crate::host_os::JailedDirCap>>>,
);

#[cfg(feature = "std")]
impl TempDirCleanupGuard {
    fn new() -> Self {
        Self(Arc::new(std::sync::Mutex::new(Vec::new())))
    }
}

#[cfg(feature = "std")]
impl Drop for TempDirCleanupGuard {
    fn drop(&mut self) {
        let caps = {
            let mut list = self.0.lock().unwrap_or_else(|e| e.into_inner());
            core::mem::take(&mut *list)
        };
        for cap in &caps {
            if !cap.is_revoked() {
                let _ = crate::host_os::remove_temp_jailed(cap);
            }
        }
    }
}

/// Capability-based KikkoScript embedding host and sandbox.
pub struct Host<'a> {
    compile: CompileConfig,
    sandbox: SandboxConfig,
    caps: RegisteredCaps,
    #[cfg(feature = "std")]
    par_policy: Arc<std::sync::Mutex<ParPolicy>>,
    #[cfg(feature = "std")]
    exec_policy: Arc<std::sync::Mutex<ExecPolicy>>,
    #[cfg(feature = "std")]
    dir_caps: Arc<std::sync::Mutex<BTreeMap<String, crate::common::UserDataHandle>>>,
    #[cfg(feature = "std")]
    live_temp_dirs: TempDirCleanupGuard,
    #[cfg(feature = "std")]
    hash_budget: Arc<HashBudgetState>,
    #[cfg(feature = "std")]
    streams: Option<Box<HostStreams<'a>>>,
    /// Native host functions, values, `UserData`, and `HostModule`s bound in
    /// lexical scope for every compiled script (sorted deterministically).
    globals: BTreeMap<String, Data>,
    /// Static KikkoScript types for every registered global binding, enforced
    /// at compile time when `self.compile.typecheck` is enabled.
    global_tys: BTreeMap<String, Ty>,
    /// Static `(arg_ty, ret_ty)` signatures for registered host effect handlers,
    /// enforced at compile time on unhandled user-declared effects escaping to
    /// this host.
    effect_sigs: BTreeMap<String, (Ty, Ty)>,
    handlers: EffectHandlers<'a>,
    /// Optional host-registered custom `.ii` tag registry forwarded into
    /// `std.ii.parse` across all fibers spawned by this host.
    ii_tags: Option<Arc<crate::ii::TagRegistry>>,
    /// Host-owned bounded weak-keyed LRU cache of compiled grammars shared
    /// across all fibers and parallel workers spawned by this host.
    grammar_cache: Arc<crate::common::sync::Lock<crate::vm::fiber::HostGrammarCache>>,
    /// Policy governing redaction of sensitive effects inside recorded
    /// [`EffectTrace`] logs (defaults to [`TraceRedactionPolicy::RedactSensitive`]).
    trace_redaction: TraceRedactionPolicy,
}

impl<'a> core::fmt::Debug for Host<'a> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Host")
            .field("compile", &self.compile)
            .field("sandbox", &self.sandbox)
            .field("caps", &self.caps)
            .field("globals_len", &self.globals.len())
            .field("named_effect_handlers_len", &self.handlers.named.len())
            .finish_non_exhaustive()
    }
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
        let grammar_cache = Arc::new(crate::common::sync::Lock::new(
            crate::vm::fiber::HostGrammarCache::new(),
        ));
        #[cfg(feature = "std")]
        let par_policy = Arc::new(std::sync::Mutex::new(ParPolicy {
            grammar_cache: Some(Arc::clone(&grammar_cache)),
            ..ParPolicy::default()
        }));
        Host {
            compile: CompileConfig::default(),
            sandbox: SandboxConfig::default(),
            caps: RegisteredCaps::default(),
            #[cfg(feature = "std")]
            par_policy,
            #[cfg(feature = "std")]
            exec_policy: Arc::new(std::sync::Mutex::new(ExecPolicy::default())),
            #[cfg(feature = "std")]
            dir_caps: Arc::new(std::sync::Mutex::new(BTreeMap::new())),
            #[cfg(feature = "std")]
            live_temp_dirs: TempDirCleanupGuard::new(),
            #[cfg(feature = "std")]
            hash_budget: Arc::new(HashBudgetState::new(DEFAULT_MAX_HASH_BYTES)),
            #[cfg(feature = "std")]
            streams: None,
            globals: BTreeMap::new(),
            global_tys: BTreeMap::new(),
            effect_sigs: BTreeMap::new(),
            handlers: EffectHandlers::default(),
            ii_tags: None,
            grammar_cache,
            trace_redaction: TraceRedactionPolicy::RedactSensitive,
        }
    }

    /// Configures whether recorded [`EffectTrace`] logs allow capturing
    /// unredacted `Read-Env`, `Read-All-Env`, `Read-Environ`, and `Csprng-Bytes`
    /// responses for deterministic offline replay in test harnesses.
    ///
    /// Even when `allow` is `true`, `Read-Password`, `Read-Password-Secret`, and
    /// any `Data::SecretBytes` value anywhere inside an effect payload or
    /// response are **always** redacted unconditionally and cannot be replayed.
    pub fn with_trace_allow_env_and_csprng(mut self, allow: bool) -> Self {
        self.trace_redaction = if allow {
            TraceRedactionPolicy::AllowEnvAndCsprng
        } else {
            TraceRedactionPolicy::RedactSensitive
        };
        self
    }

    /// Returns this host's current [`TraceRedactionPolicy`].
    pub fn trace_redaction_policy(&self) -> TraceRedactionPolicy {
        self.trace_redaction
    }

    /// Returns the number of live compiled grammars currently cached on this
    /// host after pruning any dropped grammar records.
    pub fn grammar_cache_len(&self) -> usize {
        self.grammar_cache.lock_unpoisoned().len_pruned()
    }

    /// Returns the total estimated compiled footprint (in bytes) of live
    /// grammars currently cached on this host after pruning dropped entries.
    pub fn grammar_cache_bytes(&self) -> usize {
        self.grammar_cache.lock_unpoisoned().bytes_pruned()
    }

    /// Installs a custom `.ii` [`TagRegistry`](crate::ii::TagRegistry) on this
    /// host so scripts invoking `std.ii.parse` resolve host-registered tags.
    pub fn with_ii_tags(mut self, registry: crate::ii::TagRegistry) -> Self {
        let arc = Arc::new(registry);
        self.ii_tags = Some(Arc::clone(&arc));
        #[cfg(feature = "std")]
        {
            self.par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .ii_tags = Some(arc);
        }
        self
    }

    /// Registers a single custom `.ii` tagged literal handler on this host
    /// (builder style).
    pub fn with_ii_tag<F>(
        mut self,
        tag: impl Into<String>,
        handler: F,
    ) -> Result<Self, crate::ii::IIError>
    where
        F: Fn(crate::ii::IIValue) -> Result<crate::ii::IIValue, String> + Send + Sync + 'static,
    {
        self.register_ii_tag(tag, handler)?;
        Ok(self)
    }

    /// Registers a single custom `.ii` tagged literal handler on this host in
    /// place.
    pub fn register_ii_tag<F>(
        &mut self,
        tag: impl Into<String>,
        handler: F,
    ) -> Result<&mut Self, crate::ii::IIError>
    where
        F: Fn(crate::ii::IIValue) -> Result<crate::ii::IIValue, String> + Send + Sync + 'static,
    {
        let mut reg = self
            .ii_tags
            .as_deref()
            .cloned()
            .unwrap_or_else(crate::ii::TagRegistry::new);
        reg.register(tag, handler)?;
        let arc = Arc::new(reg);
        self.ii_tags = Some(Arc::clone(&arc));
        #[cfg(feature = "std")]
        {
            self.par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .ii_tags = Some(arc);
        }
        Ok(self)
    }

    /// Creates a resource-bounded [`Host`] suitable for running untrusted or
    /// plugin scripts, capping VM steps to `step_budget`, call frames to
    /// [`SANDBOX_MAX_FRAMES`], heap growth to [`SANDBOX_MEMORY_BUDGET`], and
    /// `Dir-Sha256-Hex` streaming hash size to [`SANDBOX_MAX_READ_BYTES`].
    pub fn sandbox(step_budget: usize) -> Self {
        let host = Host::new().with_sandbox_config(SandboxConfig::sandbox(step_budget));
        #[cfg(feature = "std")]
        host.hash_budget
            .max_bytes
            .store(SANDBOX_MAX_READ_BYTES, std::sync::atomic::Ordering::Release);
        host
    }

    /// Replaces this host's compile-time policy with a reusable [`CompileConfig`].
    pub fn with_compile_config(mut self, config: CompileConfig) -> Self {
        self.compile = config;
        self
    }

    /// Returns this host's current [`CompileConfig`].
    pub fn compile_config(&self) -> &CompileConfig {
        &self.compile
    }

    /// Replaces this host's sandbox resource budgets with a reusable [`SandboxConfig`].
    pub fn with_sandbox_config(mut self, config: SandboxConfig) -> Self {
        self.sandbox = config;
        #[cfg(feature = "std")]
        {
            let mut p = self.par_policy.lock().unwrap_or_else(|e| e.into_inner());
            p.max_frames = config.max_frames;
            p.step_budget = config.step_budget;
            p.memory_budget = config.memory_budget;
            p.max_threads = config.max_parallel_threads.map(|n| n.max(1));
        }
        self
    }

    /// Returns this host's current [`SandboxConfig`].
    pub fn sandbox_config(&self) -> &SandboxConfig {
        &self.sandbox
    }

    /// Selects the KikkoScript language [`Edition`] used by this host.
    pub fn with_edition(mut self, edition: Edition) -> Self {
        self.compile.edition = edition;
        self
    }

    /// Returns the currently configured KikkoScript [`Edition`].
    pub fn edition(&self) -> Edition {
        self.compile.edition
    }

    /// Enables or disables automatic injection of KikkoScript's standard
    /// prelude (`prelude.kk`). Enabled by default.
    pub fn with_prelude(mut self, enabled: bool) -> Self {
        self.compile.use_prelude = enabled;
        self
    }

    /// Enables or disables static Hindley-Milner + row + effect type checking
    /// prior to bytecode generation. Enabled by default.
    pub fn with_typecheck(mut self, enabled: bool) -> Self {
        self.compile.typecheck = enabled;
        self
    }

    /// When enabled, rejects scripts at compile time if they leave any
    /// algebraic `effect` unhandled at top level that is not registered on this
    /// [`Host`] (via `with_stdout`, `with_clock`, `on_effect`, etc.).
    pub fn with_strict_effects(mut self, enabled: bool) -> Self {
        self.compile.strict_effects = enabled;
        self
    }

    /// Returns the set of algebraic effect names currently registered on this
    /// [`Host`].
    pub fn registered_effect_names(&self) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = self
            .handlers
            .named
            .keys()
            .map(|k| (*k).to_string())
            .collect();
        if self.caps.io {
            out.insert("Show".to_string());
            out.insert("Write".to_string());
            out.insert("Choice".to_string());
            out.insert("Flush".to_string());
        }
        if self.caps.stderr {
            out.insert("Write-Err".to_string());
            out.insert("Flush".to_string());
        }
        if self.caps.stdin {
            out.insert("Read-Line".to_string());
            out.insert("Read-Stdin".to_string());
            out.insert("Read-Stdin-Bytes".to_string());
        }
        if self.caps.term {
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
        if self.caps.exit {
            out.insert("Exit".to_string());
        }
        out
    }

    pub(super) fn verify_strict_effects(
        &self,
        inferred: &crate::common::InferredType,
        source: &Arc<Source>,
    ) -> Result<(), HostError> {
        if !self.compile.strict_effects {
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
        self.compile.allow_macros = enabled;
        self
    }

    /// Sets the maximum non-tail call-frame depth for executed fibers.
    pub fn with_max_frames(mut self, max_frames: usize) -> Self {
        self.sandbox.max_frames = max_frames;
        #[cfg(feature = "std")]
        {
            self.par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .max_frames = max_frames;
        }
        self
    }

    /// Sets a deterministic VM instruction step budget per script invocation.
    pub fn with_step_budget(mut self, step_budget: usize) -> Self {
        self.sandbox.step_budget = Some(step_budget);
        #[cfg(feature = "std")]
        {
            self.par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .step_budget = Some(step_budget);
        }
        self
    }

    /// Sets a cumulative heap allocation budget (in bytes) per script invocation.
    pub fn with_memory_budget(mut self, bytes: usize) -> Self {
        self.sandbox.memory_budget = Some(bytes);
        #[cfg(feature = "std")]
        {
            self.par_policy
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .memory_budget = Some(bytes);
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
    pub fn with_fn<Args, Ret, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: IntoHostFn<Args, Ret>,
    {
        let fn_name = name.into();
        insert_typed_fn(&mut self.globals, &mut self.global_tys, fn_name.clone(), fn_name, true, func);
        self
    }

    /// Like [`Host::with_fn`], explicitly marking the callback as impure so
    /// `std.par` / `Host::par_call` reject invoking it across parallel worker
    /// threads.
    pub fn with_impure_fn<Args, Ret, F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: IntoHostFn<Args, Ret>,
    {
        let fn_name = name.into();
        insert_typed_fn(&mut self.globals, &mut self.global_tys, fn_name.clone(), fn_name, false, func);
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
        insert_raw_fn(&mut self.globals, &mut self.global_tys, fn_name.clone(), fn_name, true, func);
        self
    }

    /// Like [`Host::with_raw_fn`], marking the callback as impure so `std.par`
    /// and `Host::par_call` refuse to invoke it across parallel workers.
    pub fn with_impure_raw_fn<F>(mut self, name: impl Into<String>, func: F) -> Self
    where
        F: Fn(Data) -> Result<Data, String> + Send + Sync + 'static,
    {
        let fn_name = name.into();
        insert_raw_fn(&mut self.globals, &mut self.global_tys, fn_name.clone(), fn_name, false, func);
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


    /// Explicitly enables the authenticated `std.io.exit` (`Exit`) effect
    /// returning `HostError::Exit(code)` (and marks `Exit` as allowed when
    /// `with_strict_effects(true)` is enabled).
    pub fn with_exit(mut self) -> Self {
        self.caps.exit = true;
        self
    }

    /// Grants the script argument vector (`Os-Args`, backing `std.os.args` and
    /// `std.cli.parse-os-args`). Works in both `std` and `#![no_std]` hosts.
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


    /// Grants deterministic, replayable `Clock-Now` and `Clock-Monotonic`
    /// capabilities returning fixed millisecond timestamps (works in `#![no_std]`).
    pub fn with_fixed_clock(self, epoch_ms: i64, mono_ms: i64) -> Self {
        self.on_builtin_effect::<ClockNow, i64, _>(
            crate::common::effect::CLOCK_NOW_EFFECT_ID,
            move |ClockNow(())| Ok(epoch_ms),
        )
        .on_builtin_effect::<ClockMonotonic, i64, _>(
            crate::common::effect::CLOCK_MONOTONIC_EFFECT_ID,
            move |ClockMonotonic(())| Ok(mono_ms),
        )
    }

    /// Grants sandboxed, read-only `Read-Env` lookups and `Read-All-Env` full
    /// map inspection backed strictly by the explicit `env` allowlist map
    /// (never reads ambient process environment variables).
    pub fn with_env_map(self, env: BTreeMap<String, String>) -> Self {
        let env_all = env.clone();
        self.on_builtin_effect::<ReadEnv, Option<String>, _>(
            crate::common::effect::READ_ENV_EFFECT_ID,
            move |ReadEnv(key)| Ok(env.get(&key).cloned()),
        )
        .on_builtin_effect::<ReadAllEnv, BTreeMap<String, String>, _>(
            crate::common::effect::READ_ALL_ENV_EFFECT_ID,
            move |ReadAllEnv(())| Ok(env_all.clone()),
        )
    }


    /// Grants deterministic fixed `Os-Uid` and `Os-Umask` values for testing
    /// non-root refusal logic offline.
    pub fn with_fixed_uid(self, uid: i64, euid: i64, umask: i64) -> Self {
        self.on_builtin_effect::<OsUid, Result<OsUidInfo, String>, _>(
            crate::common::effect::OS_UID_EFFECT_ID,
            move |OsUid(())| {
                Ok(Ok(OsUidInfo {
                    uid,
                    euid,
                    svuid: None,
                    fsuid: None,
                }))
            },
        )
        .on_builtin_effect::<OsUmask, Result<i64, String>, _>(
            crate::common::effect::OS_UMASK_EFFECT_ID,
            move |OsUmask(())| Ok(Ok(umask)),
        )
    }

    /// Registers a custom `Os-Umask` handler returning octal umask bits (for
    /// example `0o022`), enabling portable `std.os.umask` support on non-Linux
    /// Unix hosts and `#![no_std]` embedders without `unsafe`.
    pub fn with_os_umask<F>(self, f: F) -> Self
    where
        F: Fn() -> Result<i64, String> + Send + Sync + 'static,
    {
        self.on_builtin_effect::<OsUmask, Result<i64, String>, _>(
            crate::common::effect::OS_UMASK_EFFECT_ID,
            move |OsUmask(())| Ok(f()),
        )
    }

    /// Registers a custom `Read-Password` handler (`String -> Result[Option[String], String]`),
    /// enabling deterministic offline testing and custom prompt backends in
    /// both `std` and `#![no_std]` hosts.
    pub fn with_read_password<F>(self, f: F) -> Self
    where
        F: Fn(&str) -> Result<Option<String>, String> + Send + Sync + 'static,
    {
        self.on_builtin_effect::<ReadPassword, Result<Option<String>, String>, _>(
            crate::common::effect::READ_PASSWORD_EFFECT_ID,
            move |ReadPassword(prompt)| Ok(f(&prompt)),
        )
    }

    /// Registers a custom `Read-Password-Secret` handler
    /// (`String -> Result[Option[Secret-Bytes], String]`), enabling
    /// deterministic offline testing and custom zeroize-on-drop prompt backends
    /// in both `std` and `#![no_std]` hosts.
    pub fn with_read_password_secret<F>(self, f: F) -> Self
    where
        F: Fn(&str) -> Result<Option<crate::common::SecretBytes>, String> + Send + Sync + 'static,
    {
        self.on_builtin_effect::<ReadPasswordSecret, Result<Option<crate::common::SecretBytes>, String>, _>(
            crate::common::effect::READ_PASSWORD_SECRET_EFFECT_ID,
            move |ReadPasswordSecret(prompt)| Ok(f(&prompt)),
        )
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
        #[cfg(feature = "std")]
        if E::NAME == crate::kernel::ExecInteractive::NAME {
            self.caps.forbid_exec_interactive = false;
        }
        self.effect_sigs
            .insert(String::from(E::NAME), (E::ty(), R::ty()));
        self.handlers.named.insert(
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
    pub(super) fn on_builtin_effect<E, R, F>(mut self, expected_id: EffectId, mut handler: F) -> Self
    where
        E: EffectType,
        R: Inject,
        F: FnMut(E) -> Result<R, String> + 'a,
    {
        self.effect_sigs
            .insert(String::from(E::NAME), (E::ty(), R::ty()));
        self.handlers.named.insert(
            E::NAME,
            Box::new(move |effect| {
                let payload = effect.matches_builtin::<E>(expected_id)?;
                Some(handler(payload).map(|ret| ResumeSignal::Value(R::serialize(ret))))
            }),
        );
        self
    }

    /// Registers a typed O(1)-dispatched effect handler receiving both the
    /// deserialized request `E` and the active restart names (`&[String]`,
    /// ordered innermost-first) currently installed on the suspended fiber,
    /// returning a full [`ResumeSignal`] (`Value`, `InvokeRestart`, or
    /// `RaiseCondition`).
    ///
    /// # Static Typing & `Condition` Effect-Row Semantics
    ///
    /// - **Argument validation**: Registers `(E::ty(), Ty::Var(_))` in this
    ///   host's static effect signature table so passing a mistyped argument to
    ///   `effect E` fails at compile time while keeping the return type
    ///   polymorphic across `Value`, `InvokeRestart`, and `RaiseCondition`.
    /// - **Dynamic `Condition` injection**: Returning
    ///   [`ResumeSignal::RaiseCondition`] injects a serious condition
    ///   dynamically at the suspended `E` call site (visible to enclosing
    ///   in-script `restart` and `on-raise` blocks, then [`Host::on_condition`]).
    ///   It does **not** automatically add `Condition` to `E`'s static
    ///   `can ...` effect row: pure functions (empty effect row) cannot
    ///   trigger `on_effect_signal` or its `RaiseCondition`, while effectful
    ///   callers declaring `can E` delegate condition signaling to the host
    ///   handler of `E`. If you want `Condition` tracked explicitly in
    ///   KikkoScript function signatures (and statically checked return types),
    ///   prefer [`Host::on_effect`] returning `Result<T, Err>` paired with a
    ///   thin `.kk` shim that calls `raise`.
    /// - **Resume value discipline**: When an `on-raise` arm calls `err.resume`
    ///   or [`Host::on_condition`] returns `ResumeSignal::Value(val)`, `val`
    ///   resumes directly into the suspended `E` call site; ensure `val`
    ///   matches the expected type at that call site (or invoke a live typed
    ///   `restart`).
    pub fn on_effect_signal<E, F>(mut self, mut handler: F) -> Self
    where
        E: EffectType,
        F: FnMut(E, &[String]) -> Result<ResumeSignal, String> + 'a,
    {
        #[cfg(feature = "std")]
        if E::NAME == crate::kernel::ExecInteractive::NAME {
            self.caps.forbid_exec_interactive = false;
        }
        self.effect_sigs
            .insert(String::from(E::NAME), (E::ty(), Ty::Var(TyVarId(0))));
        self.handlers.named.insert(
            E::NAME,
            Box::new(move |effect| {
                let payload = effect.matches::<E>()?;
                Some(handler(payload, effect.restarts()))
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
        self.handlers.conditions.push(Box::new(handler));
        self
    }

    /// Registers a Rust-side handler for advisory warnings (`warn`).
    /// When omitted, unhandled warnings automatically resume with `()`.
    pub fn on_warning<F>(mut self, handler: F) -> Self
    where
        F: FnMut(&RaisedEffect) -> Result<ResumeSignal, String> + 'a,
    {
        self.handlers.warning = Some(Box::new(handler));
        self
    }

    pub(super) fn global_names(&self) -> Vec<String> {
        self.globals.keys().cloned().collect()
    }

    pub(super) fn globals_arg(&self) -> Option<Data> {
        match self.globals.len() {
            0 => None,
            1 => self.globals.values().next().cloned(),
            _ => Some(Data::Tuple(self.globals.values().cloned().collect())),
        }
    }

}
