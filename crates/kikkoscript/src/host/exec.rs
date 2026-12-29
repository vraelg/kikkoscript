use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::{
    compat::*,
    kernel::{
        Exec, ExecInteractive, ExecProc, ExecProcBatch, ExecProcBatchOpts, ExecShell, ProcCwd,
        ProcError, ProcOutput,
    },
};

use super::{Host, SANDBOX_MAX_READ_BYTES};

/// Maximum number of subprocess requests permitted in a single `Exec-Proc-Batch`.
pub const MAX_EXEC_BATCH_LEN: usize = 1024;

/// Hard ceiling on cumulative captured stdout + stderr bytes across all items
/// in a single `Exec-Proc-Batch` invocation (64 MiB).
const MAX_BATCH_TOTAL_BYTES: usize = 64 * 1024 * 1024;

/// Hard upper ceiling on concurrent worker threads spawned by a single
/// `Exec-Proc-Batch` invocation regardless of `max-parallel` or host
/// `max_parallel_threads` settings.
const MAX_EXEC_BATCH_WORKERS: usize = 64;

/// Security tier assigned to a subprocess environment variable name by
/// [`classify_exec_env_key`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecEnvKeyTier {
    /// Benign application/locale environment variable permitted in both
    /// allowlists and guest overrides (subject to host [`ExecEnvPolicy`]).
    Allowed,
    /// Operational toolchain/path/proxy environment variable (such as `PATH`,
    /// `HOME`, `CARGO_TARGET_DIR`, `NIX_CONFIG`, `GIT_DIR`, `XDG_*`, `TMPDIR`).
    /// Permitted for read-only host inheritance via [`Host::with_exec_env_allowlist`];
    /// denied by default in guest `Proc-Req.env` / `Interactive-Proc-Req.env`
    /// unless explicitly opted in via [`Host::with_exec_guest_env_allowlist`].
    Operational,
    /// Dynamic-linker, shell-startup, interpreter, or code-injection
    /// environment variable (such as `LD_*`, `DYLD_*`, `BASH_FUNC_*`,
    /// `PYTHON*`, `GIT_SSH*`, `CARGO_BUILD_RUSTC_WRAPPER`, `KK_CACHE_DIR`).
    /// Unconditionally forbidden in BOTH host allowlists and guest overrides.
    HardForbidden,
}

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

#[derive(Debug, Clone, Default)]
enum ExecCwdPolicy {
    /// Unrestricted real non-symlink directories (default when no CWD confinement
    /// is configured).
    #[default]
    Unrestricted,
    /// Rejects explicit `req.cwd = Some(Cwd-Path(...))` overrides while permitting
    /// ambient `req.cwd = None` execution (capability-bearing `Cwd-Dir` is authorized
    /// directly by its active `Dir-Cap`).
    AmbientOnly,
    /// Both `req.cwd = Some(Cwd-Path(...))` and ambient `req.cwd = None` (`current_dir()`)
    /// must resolve inside one of the configured canonical root directories
    /// (empty roots fails closed; capability-bearing `Cwd-Dir` is authorized directly
    /// by its active `Dir-Cap`).
    Roots(Vec<PathBuf>),
}

#[derive(Debug, Clone)]
pub(super) struct ExecPolicy {
    timeout: Option<std::time::Duration>,
    env: ExecEnvPolicy,
    pub(crate) guest_env_allowlist: BTreeSet<String>,
    cwd: ExecCwdPolicy,
    max_output_bytes: usize,
}

impl Default for ExecPolicy {
    fn default() -> Self {
        Self {
            timeout: None,
            env: ExecEnvPolicy::Clear,
            guest_env_allowlist: BTreeSet::new(),
            cwd: ExecCwdPolicy::Unrestricted,
            max_output_bytes: SANDBOX_MAX_READ_BYTES,
        }
    }
}

/// Classifies a subprocess environment variable name into the canonical
/// two-tier KikkoScript exec environment policy shared by `kikkoscript` and
/// `kikkoscript-cli`.
///
/// Rejects empty keys, `=`, NUL bytes, control characters, and whitespace.
/// Tier 1 (`HardForbidden`) is always checked before Tier 2 (`Operational`) so
/// keys such as `CARGO_BUILD_RUSTC_WRAPPER` and `GIT_SSH_COMMAND` remain
/// unconditionally forbidden even though `CARGO_*` and `GIT_*` are operational.
pub fn classify_exec_env_key(key: &str) -> Result<ExecEnvKeyTier, String> {
    if key.is_empty()
        || key.contains('=')
        || key.bytes().any(|b| b == 0)
        || key.chars().any(|c| c.is_control() || c.is_whitespace())
    {
        return Err(format!("Invalid subprocess environment key `{}`", key));
    }
    let upper = key.to_ascii_uppercase();

    // Tier 1: unconditionally forbidden code-execution, arbitrary-file-write,
    // loader, shell, and interpreter injection variables.
    let hard_forbidden = upper.starts_with("LD_")
        || upper.starts_with("DYLD_")
        || upper.starts_with("BASH_FUNC_")
        || upper.starts_with("LUA_")
        || upper.starts_with("JANET_")
        || upper.starts_with("GIT_CONFIG_")
        || upper.starts_with("GIT_SSH")
        || upper.starts_with("GIT_TRACE_")
        || upper.starts_with("GIT_TRACE2")
        || upper.starts_with("SSH_ASKPASS")
        || upper.starts_with("PYTHON")
        || upper.starts_with("PERL5")
        || upper.starts_with("RUBY")
        || (upper.starts_with("CARGO_TARGET_")
            && (upper.ends_with("_RUNNER")
                || upper.ends_with("_LINKER")
                || upper.ends_with("_RUSTFLAGS")))
        || (upper.starts_with("CARGO_")
            && (upper.ends_with("_CREDENTIAL_PROCESS")
                || upper.ends_with("_CREDENTIAL_PROVIDER")
                || upper.ends_with("_CREDENTIAL_PROVIDERS")))
        || upper.starts_with("CARGO_CREDENTIAL_ALIAS_")
        || upper.starts_with("CARGO_ALIAS_")
        || matches!(
            upper.as_str(),
            "BASH_ENV"
                | "ENV"
                | "IFS"
                | "PROMPT_COMMAND"
                | "SHELLOPTS"
                | "BASHOPTS"
                | "PS4"
                | "CDPATH"
                | "GLOBIGNORE"
                | "PAGER"
                | "EDITOR"
                | "VISUAL"
                | "SHELL"
                | "GLIBC_TUNABLES"
                | "GCONV_PATH"
                | "LOCPATH"
                | "HOSTALIASES"
                | "RESOLV_HOST_CONF"
                | "RES_OPTIONS"
                | "OPENSSL_CONF"
                | "OPENSSL_ENGINES"
                | "OPENSSL_MODULES"
                | "RUSTC_WRAPPER"
                | "RUSTC_WORKSPACE_WRAPPER"
                | "RUSTDOC"
                | "RUSTDOCFLAGS"
                | "CARGO_BUILD_RUSTC_WRAPPER"
                | "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER"
                | "CARGO_BUILD_RUSTC"
                | "CARGO_ENCODED_RUSTFLAGS"
                | "CARGO_BUILD_RUSTFLAGS"
                | "CARGO_BUILD_RUSTDOC"
                | "CARGO_BUILD_RUSTDOCFLAGS"
                | "CARGO_ENCODED_RUSTDOCFLAGS"
                | "CARGO_REGISTRY_CREDENTIAL_PROCESS"
                | "CARGO_REGISTRY_CREDENTIAL_PROVIDER"
                | "CARGO_REGISTRY_GLOBAL_CREDENTIAL_PROVIDERS"
                | "CARGO_DOC_BROWSER"
                | "NIX_USER_CONF_FILES"
                | "NIX_CONF_DIR"
                | "NIX_BUILD_HOOK"
                | "NIX_PAGER"
                | "GIT_CONFIG"
                | "GIT_PAGER"
                | "GIT_PROXY_COMMAND"
                | "GIT_EXEC_PATH"
                | "GIT_ASKPASS"
                | "GIT_TEMPLATE_DIR"
                | "GIT_EXTERNAL_DIFF"
                | "GIT_SEQUENCE_EDITOR"
                | "GIT_EDITOR"
                | "GIT_TRACE"
                | "PERLLIB"
                | "NODE_OPTIONS"
                | "NODE_PATH"
                | "NODE_EXTRA_CA_CERTS"
                | "JAVA_TOOL_OPTIONS"
                | "_JAVA_OPTIONS"
                | "MAKEFLAGS"
                | "ZDOTDIR"
                | "VIMINIT"
                | "EXINIT"
                | "LESSOPEN"
                | "LESSCLOSE"
                | "KK_CACHE_DIR"
        );
    if hard_forbidden {
        return Ok(ExecEnvKeyTier::HardForbidden);
    }

    // Tier 2: operational variables permitted for host-inherit allowlists and
    // in guest `Proc-Req.env` ONLY when explicitly opted into guest env allowlist.
    let operational = upper.starts_with("XDG_")
        || upper.starts_with("CARGO_")
        || upper.starts_with("NIX_")
        || upper.starts_with("GIT_")
        || upper.starts_with("SSL_CERT_")
        || matches!(
            upper.as_str(),
            "PATH"
                | "HOME"
                | "TMPDIR"
                | "CARGO"
                | "RUSTC"
                | "RUSTFLAGS"
                | "HTTP_PROXY"
                | "HTTPS_PROXY"
                | "ALL_PROXY"
                | "NO_PROXY"
        );
    if operational {
        return Ok(ExecEnvKeyTier::Operational);
    }

    Ok(ExecEnvKeyTier::Allowed)
}

/// Validates a subprocess environment variable allowlist key for host-inherit
/// and guest-writable allowlists ([`Host::with_exec_env_allowlist`] and
/// [`Host::with_exec_guest_env_allowlist`]): rejects invalid syntax and Tier 1
/// (`HardForbidden`) keys while permitting both `Allowed` and `Operational`
/// keys.
pub fn validate_exec_env_allowlist_key(key: &str) -> Result<(), String> {
    match classify_exec_env_key(key)? {
        ExecEnvKeyTier::HardForbidden => Err(format!(
            "Forbidden subprocess environment key `{}` in subprocess environment allowlist",
            key
        )),
        ExecEnvKeyTier::Allowed | ExecEnvKeyTier::Operational => Ok(()),
    }
}

/// Validates an executable program specification shared by CLI `--allow-exec` /
/// `--allow-exec-interactive` and runtime [`resolve_exec_program`].
///
/// Permits bare executable names (resolved strictly against absolute `PATH`
/// entries; rejecting `.`, `..`, `:`, and multi-component names) and clean
/// absolute paths without `.` or `..` components. Rejects empty strings,
/// NUL/`\n`/`\r` control bytes, trailing separators, trailing `/.` or `\.`,
/// drive-relative specs such as `C:evil.exe`, and all relative paths such as
/// `./tool` or `bin/helper`.
pub fn validate_exec_program_spec(prog: &str) -> Result<(), String> {
    if prog.is_empty() {
        return Err("Executable program name cannot be empty".to_string());
    }
    if prog.bytes().any(|b| b == 0 || b == b'\n' || b == b'\r') {
        return Err(format!(
            "Executable program '{}' contains disallowed control byte",
            prog
        ));
    }
    if prog.contains('/') || prog.contains('\\') {
        let p = Path::new(prog);
        if !p.is_absolute() {
            return Err(format!(
                "Relative executable path '{}' is not permitted (use a bare program name or an absolute path)",
                prog
            ));
        }
        if prog.ends_with('/')
            || prog.ends_with('\\')
            || prog.ends_with("/.")
            || prog.ends_with("\\.")
            || p.file_name().is_none()
        {
            return Err(format!(
                "Executable path '{}' must name a file",
                prog
            ));
        }
        if p.components()
            .any(|c| matches!(c, Component::ParentDir | Component::CurDir))
            || prog
                .split(['/', '\\'])
                .any(|seg| seg == "." || seg == "..")
        {
            return Err(format!(
                "Executable path '{}' must not contain `.` or `..` components",
                prog
            ));
        }
        Ok(())
    } else {
        if prog.contains(':') {
            return Err(format!("Invalid bare executable name '{}'", prog));
        }
        let mut comps = Path::new(prog).components();
        match (comps.next(), comps.next()) {
            (Some(Component::Normal(s)), None) if s == prog => Ok(()),
            _ => Err(format!("Invalid bare executable name '{}'", prog)),
        }
    }
}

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
                if validate_exec_env_allowlist_key(key).is_ok() {
                    if let Some(val) = std::env::var_os(key) {
                        cmd.env(key, val);
                    }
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

/// Resolves a validated executable program specification: bare names resolve
/// strictly against absolute host `PATH` directories prior to
/// `Command::env_clear()` (failing closed with zero libc `execvp` fallback);
/// clean absolute paths pass through directly; relative paths and `..` fail
/// closed via [`validate_exec_program_spec`].
pub(crate) fn resolve_exec_program(prog: &str) -> Result<PathBuf, ProcError> {
    validate_exec_program_spec(prog).map_err(ProcError::Denied)?;
    if !prog.contains('/') && !prog.contains('\\') {
        crate::host_os::os_which(prog)
            .map(PathBuf::from)
            .ok_or_else(|| {
                ProcError::SpawnFailed(format!(
                    "Unable to resolve executable '{}' in absolute host PATH",
                    prog
                ))
            })
    } else {
        Ok(PathBuf::from(prog))
    }
}

fn build_exec_command(
    op: &str,
    argv: &[String],
    cwd: Option<&ProcCwd>,
    env: Option<&BTreeMap<String, String>>,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<(String, std::process::Command), ProcError> {
    use std::process::Command;

    let Some((prog, args)) = argv.split_first() else {
        return Err(ProcError::Denied(format!(
            "{} expects a non-empty argv list `[program, ...]`",
            op
        )));
    };
    if argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
        return Err(ProcError::Denied(format!("{} argv contains NUL byte", op)));
    }
    if let Some(allow) = allowlist {
        if !allow.contains(prog) {
            return Err(ProcError::Denied(format!(
                "{} access denied: program '{}' is not in allowlist",
                op, prog
            )));
        }
    }
    let resolved = resolve_exec_program(prog)?;
    let mut c = Command::new(resolved);
    c.args(args);
    match cwd {
        Some(ProcCwd::Dir(handle, rel)) => {
            let canon_cwd =
                crate::host_os::resolve_dir_cap_cwd(handle, rel).map_err(ProcError::Denied)?;
            c.current_dir(&canon_cwd);
        }
        Some(ProcCwd::Path(cwd_str)) => match &policy.cwd {
            ExecCwdPolicy::Unrestricted => {
                let canon_cwd = crate::kernel::validate_exec_cwd(cwd_str, op, None)?;
                c.current_dir(&canon_cwd);
            }
            ExecCwdPolicy::AmbientOnly => {
                return Err(ProcError::Denied(format!(
                    "{} explicit cwd overrides are forbidden by host policy",
                    op
                )));
            }
            ExecCwdPolicy::Roots(roots) => {
                let canon_cwd =
                    crate::kernel::validate_exec_cwd(cwd_str, op, Some(roots.as_slice()))?;
                c.current_dir(&canon_cwd);
            }
        },
        None => match &policy.cwd {
            ExecCwdPolicy::Unrestricted | ExecCwdPolicy::AmbientOnly => {}
            ExecCwdPolicy::Roots(roots) => {
                let canon_ambient =
                    crate::kernel::validate_ambient_exec_cwd(op, roots.as_slice())?;
                c.current_dir(&canon_ambient);
            }
        },
    }
    if let Some(explicit_env) = env {
        match &policy.env {
            ExecEnvPolicy::Clear if policy.guest_env_allowlist.is_empty() => {
                return Err(ProcError::Denied(format!(
                    "{} script env overrides require host `with_exec_env_allowlist` or `with_exec_guest_env_allowlist` (default policy is `Clear`)",
                    op
                )));
            }
            ExecEnvPolicy::ExplicitMap(_) => {
                return Err(ProcError::Denied(format!(
                    "{} script env overrides are forbidden when host locks an explicit env map",
                    op
                )));
            }
            ExecEnvPolicy::Clear | ExecEnvPolicy::AllowKeys(_) | ExecEnvPolicy::Inherit => {}
        }
        crate::kernel::validate_exec_env_entries(explicit_env, &policy.guest_env_allowlist, op)?;
        match &policy.env {
            ExecEnvPolicy::Clear => {
                for k in explicit_env.keys() {
                    if !policy.guest_env_allowlist.contains(k) {
                        return Err(ProcError::Denied(format!(
                            "{} env key '{}' is not in host guest env allowlist",
                            op, k
                        )));
                    }
                }
            }
            ExecEnvPolicy::AllowKeys(allowed) => {
                for k in explicit_env.keys() {
                    if !allowed.contains(k) && !policy.guest_env_allowlist.contains(k) {
                        return Err(ProcError::Denied(format!(
                            "{} env key '{}' is not in host allowlist",
                            op, k
                        )));
                    }
                }
            }
            ExecEnvPolicy::Inherit => {}
            ExecEnvPolicy::ExplicitMap(_) => unreachable!(),
        }
        // Inherit allowlisted/configured base environment first, then overlay
        // validated explicit guest pairs (so patterns like `LC_ALL=C` alongside
        // host-allowlisted `PATH`/`HOME` work cleanly).
        apply_exec_env(&mut c, &policy.env, false);
        for (k, v) in explicit_env {
            c.env(k, v);
        }
    } else {
        apply_exec_env(&mut c, &policy.env, false);
    }
    Ok((prog.clone(), c))
}

fn exec_proc_with_policy_and_limit(
    req: &ExecProc,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
    max_output_bytes: usize,
    shared_budget: Option<&Arc<AtomicUsize>>,
    cancel_flag: Option<&AtomicBool>,
) -> Result<ProcOutput, ProcError> {
    if cancel_flag.is_some_and(|cf| cf.load(Ordering::Acquire)) {
        return Err(ProcError::Denied(String::from(
            "batch cancelled by fail-fast",
        )));
    }
    let (prog, mut c) = build_exec_command(
        "Exec-Proc",
        &req.argv,
        req.cwd.as_ref(),
        req.env.as_ref(),
        allowlist,
        policy,
    )?;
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
        Some(&req.stdin),
        max_output_bytes,
        effective_timeout,
        shared_budget,
        cancel_flag,
    )
}

fn exec_proc_with_policy(
    req: &ExecProc,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<ProcOutput, ProcError> {
    exec_proc_with_policy_and_limit(req, allowlist, policy, policy.max_output_bytes, None, None)
}

fn batch_item_failed(res: &Result<ProcOutput, ProcError>) -> bool {
    match res {
        Err(_) => true,
        Ok(out) => out.exit_code != 0 || out.signal.is_some(),
    }
}

#[derive(Clone, Copy)]
enum ExecBatchKind {
    Legacy,
    Opts,
}

impl ExecBatchKind {
    fn effect_name(self) -> &'static str {
        match self {
            ExecBatchKind::Legacy => "Exec-Proc-Batch",
            ExecBatchKind::Opts => "Exec-Proc-Batch-Opts",
        }
    }

    fn concurrency_param(self) -> &'static str {
        match self {
            ExecBatchKind::Legacy => "max-parallel",
            ExecBatchKind::Opts => "max-concurrency",
        }
    }
}

#[derive(Clone, Copy)]
struct ExecBatchConfig {
    kind: ExecBatchKind,
    max_parallel: i64,
    fail_fast: bool,
}

fn run_batch_item(
    kind: ExecBatchKind,
    req: &ExecProc,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
    remaining_batch_bytes: &Arc<AtomicUsize>,
    batch_total_cap: usize,
    cancel_flag: Option<&AtomicBool>,
) -> Result<ProcOutput, ProcError> {
    match exec_proc_with_policy_and_limit(
        req,
        allowlist,
        policy,
        policy.max_output_bytes,
        Some(remaining_batch_bytes),
        cancel_flag,
    ) {
        Ok(out) => Ok(out),
        Err(ProcError::OutputLimit(msg)) if msg.contains("shared batch output limit") => {
            Err(ProcError::OutputLimit(format!(
                "{} cumulative output exceeded maximum limit of {} bytes",
                kind.effect_name(),
                batch_total_cap
            )))
        }
        Err(err) => Err(err),
    }
}

fn exec_proc_batch_with_policy_and_cap(
    cfg: ExecBatchConfig,
    reqs: &[ExecProc],
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
    host_max_par: usize,
    batch_total_cap: usize,
) -> Result<Vec<Result<ProcOutput, ProcError>>, String> {
    let ExecBatchConfig {
        kind,
        max_parallel,
        fail_fast,
    } = cfg;
    if max_parallel < 1 {
        return Err(format!(
            "{} requires {} >= 1",
            kind.effect_name(),
            kind.concurrency_param()
        ));
    }
    if reqs.len() > MAX_EXEC_BATCH_LEN {
        return Err(format!(
            "{} request count {} exceeds maximum batch size ({})",
            kind.effect_name(),
            reqs.len(),
            MAX_EXEC_BATCH_LEN
        ));
    }
    if reqs.is_empty() {
        return Ok(Vec::new());
    }
    let requested = usize::try_from(max_parallel).unwrap_or(usize::MAX).max(1);
    let worker_count = requested
        .min(host_max_par.max(1))
        .min(reqs.len())
        .clamp(1, MAX_EXEC_BATCH_WORKERS);
    let remaining_batch_bytes = Arc::new(AtomicUsize::new(batch_total_cap));

    if worker_count == 1 {
        let mut out = Vec::with_capacity(reqs.len());
        let mut cancelled = false;
        for req in reqs {
            if cancelled {
                out.push(Err(ProcError::Denied(String::from(
                    "batch cancelled by fail-fast",
                ))));
                continue;
            }
            let res = run_batch_item(
                kind,
                req,
                allowlist,
                policy,
                &remaining_batch_bytes,
                batch_total_cap,
                None,
            );
            if fail_fast && batch_item_failed(&res) {
                cancelled = true;
            }
            out.push(res);
        }
        return Ok(out);
    }

    let next_idx = AtomicUsize::new(0);
    let cancel_flag = AtomicBool::new(false);
    let slots: Vec<std::sync::Mutex<Option<Result<ProcOutput, ProcError>>>> =
        (0..reqs.len()).map(|_| std::sync::Mutex::new(None)).collect();

    let drain = || loop {
        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
        if idx >= reqs.len() {
            break;
        }
        let res = if fail_fast && cancel_flag.load(Ordering::Acquire) {
            Err(ProcError::Denied(String::from(
                "batch cancelled by fail-fast",
            )))
        } else {
            let item_res = run_batch_item(
                kind,
                &reqs[idx],
                allowlist,
                policy,
                &remaining_batch_bytes,
                batch_total_cap,
                fail_fast.then_some(&cancel_flag),
            );
            if fail_fast && batch_item_failed(&item_res) {
                cancel_flag.store(true, Ordering::Release);
            }
            item_res
        };
        *slots[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(res);
    };

    let worker_panicked = std::thread::scope(|scope| {
        let helper_count = worker_count.saturating_sub(1);
        let mut handles = Vec::with_capacity(helper_count);
        for worker_id in 0..helper_count {
            let spawn_res = std::thread::Builder::new()
                .name(format!("kk-exec-batch-{}", worker_id))
                .spawn_scoped(scope, drain);
            if let Ok(handle) = spawn_res {
                handles.push(handle);
            }
            // If extra OS threads fail to spawn (EAGAIN/ENOMEM), continue
            // without panicking; the caller thread and any spawned helpers
            // drain `next_idx` cleanly.
        }
        // Caller thread also drains `next_idx` alongside spawned workers so
        // concurrency matches `worker_count` and 0 extra threads still completes.
        drain();
        let mut panicked = false;
        for handle in handles {
            if handle.join().is_err() {
                panicked = true;
            }
        }
        panicked
    });

    if worker_panicked {
        return Err(format!(
            "{} worker thread panicked unexpectedly",
            kind.effect_name()
        ));
    }

    Ok(slots
        .into_iter()
        .map(|slot| {
            slot.into_inner()
                .unwrap_or_else(|e| e.into_inner())
                .unwrap_or_else(|| {
                    Err(ProcError::IoError(format!(
                        "{} worker did not produce a result",
                        kind.effect_name()
                    )))
                })
        })
        .collect())
}

fn exec_proc_batch_with_policy(
    kind: ExecBatchKind,
    max_parallel: i64,
    fail_fast: bool,
    reqs: &[ExecProc],
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
    host_max_par: usize,
) -> Result<Vec<Result<ProcOutput, ProcError>>, String> {
    let batch_total_cap = policy
        .max_output_bytes
        .saturating_mul(2)
        .saturating_mul(reqs.len())
        .min(MAX_BATCH_TOTAL_BYTES);
    exec_proc_batch_with_policy_and_cap(
        ExecBatchConfig {
            kind,
            max_parallel,
            fail_fast,
        },
        reqs,
        allowlist,
        policy,
        host_max_par,
        batch_total_cap,
    )
}

fn exec_interactive_with_policy(
    req: ExecInteractive,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<i64, ProcError> {
    use std::process::Stdio;

    let (prog, mut c) = build_exec_command(
        "Exec-Interactive",
        &req.argv,
        req.cwd.as_ref(),
        req.env.as_ref(),
        allowlist,
        policy,
    )?;
    let mut child = c
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|err| {
            ProcError::SpawnFailed(format!("Exec-Interactive `{}` failed to spawn: {}", prog, err))
        })?;
    let status = if let Some((timeout, deadline)) = policy
        .timeout
        .and_then(|t| std::time::Instant::now().checked_add(t).map(|dl| (t, dl)))
    {
        loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) => {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(ProcError::Timeout(format!(
                            "Exec-Interactive `{}` timed out after {} ms",
                            prog,
                            timeout.as_millis()
                        )));
                    }
                    let rem = deadline.saturating_duration_since(now);
                    std::thread::sleep(rem.min(std::time::Duration::from_millis(10)));
                }
                Err(err) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(ProcError::IoError(format!(
                        "Exec-Interactive `{}` wait error: {}",
                        prog, err
                    )));
                }
            }
        }
    } else {
        child.wait().map_err(|err| {
            ProcError::IoError(format!("Exec-Interactive `{}` wait error: {}", prog, err))
        })?
    };
    Ok(status.code().unwrap_or(-1) as i64)
}


impl<'a> Host<'a> {
    /// Explicitly forbids `Exec-Shell`, failing closed with `msg` even if
    /// another builder previously enabled shell execution. Authenticated
    /// strictly against `EXEC_SHELL_EFFECT_ID` so user-declared `effect Exec-Shell`
    /// is never hijacked.
    pub fn forbid_shell_with_message(self, msg: impl Into<String>) -> Self {
        let msg = msg.into();
        self.on_builtin_effect::<ExecShell, String, _>(
            crate::common::effect::EXEC_SHELL_EFFECT_ID,
            move |_| Err(msg.clone()),
        )
    }

    /// Explicitly forbids `Exec-Shell`, failing closed even if
    /// another builder previously enabled shell execution.
    pub fn forbid_shell(self) -> Self {
        self.forbid_shell_with_message("Exec-Shell is explicitly forbidden by host policy")
    }

    /// Explicitly forbids `Exec`, failing closed with `msg` strictly on the
    /// built-in `EXEC_EFFECT_ID` so user-declared `effect Exec` is never hijacked.
    pub fn forbid_exec_with_message(self, msg: impl Into<String>) -> Self {
        let msg = msg.into();
        self.on_builtin_effect::<Exec, String, _>(
            crate::common::effect::EXEC_EFFECT_ID,
            move |_| Err(msg.clone()),
        )
    }

    /// Explicitly forbids `Exec-Proc`, `Exec-Proc-Batch`, and
    /// `Exec-Proc-Batch-Opts`, failing closed with `msg` strictly on their
    /// built-in `EffectId`s.
    pub fn forbid_exec_proc_with_message(self, msg: impl Into<String>) -> Self {
        let msg_single = msg.into();
        let msg_batch = msg_single.clone();
        let msg_batch_opts = msg_single.clone();
        self.on_builtin_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(
            crate::common::effect::EXEC_PROC_EFFECT_ID,
            move |_| Err(msg_single.clone()),
        )
        .on_builtin_effect::<ExecProcBatch, Vec<Result<ProcOutput, ProcError>>, _>(
            crate::common::effect::EXEC_PROC_BATCH_EFFECT_ID,
            move |_| Err(msg_batch.clone()),
        )
        .on_builtin_effect::<ExecProcBatchOpts, Vec<Result<ProcOutput, ProcError>>, _>(
            crate::common::effect::EXEC_PROC_BATCH_OPTS_EFFECT_ID,
            move |_| Err(msg_batch_opts.clone()),
        )
    }

    /// Explicitly forbids `Exec-Interactive`, failing closed with `msg`
    /// strictly on the built-in `EXEC_INTERACTIVE_EFFECT_ID`.
    pub fn forbid_exec_interactive_with_message(mut self, msg: impl Into<String>) -> Self {
        let msg = msg.into();
        self.caps.forbid_exec_interactive = true;
        self.on_builtin_effect::<ExecInteractive, Result<i64, ProcError>, _>(
            crate::common::effect::EXEC_INTERACTIVE_EFFECT_ID,
            move |_| Err(msg.clone()),
        )
    }


    /// Sets a wall-clock timeout applied to subprocesses spawned by
    /// [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    pub fn with_exec_timeout(self, timeout: std::time::Duration) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.timeout = Some(timeout);
        drop(guard);
        self
    }

    /// Clears the subprocess environment (`Command::env_clear`) and forwards
    /// only the explicitly allowlisted environment variable names from the host
    /// process when running [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    /// Any invalid or Tier 1 (`HardForbidden`) keys are silently excluded.
    ///
    /// Note: forwarding Tier 2 (`Operational`) keys from the host environment
    /// is read-only; guest scripts (`Proc-Req.env` / `Interactive-Proc-Req.env`)
    /// cannot override Tier 2 keys unless explicitly opted in via
    /// [`Host::with_exec_guest_env_allowlist`].
    pub fn with_exec_env_allowlist<I, S>(self, allowed_keys: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let keys: BTreeSet<String> = allowed_keys
            .into_iter()
            .map(Into::into)
            .filter(|k| validate_exec_env_allowlist_key(k).is_ok())
            .collect();
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::AllowKeys(keys);
        drop(guard);
        self
    }

    /// Explicitly permits guest scripts (`Proc-Req.env` /
    /// `Interactive-Proc-Req.env`) to set or override the named environment
    /// variable keys, including Tier 2 (`Operational`) keys such as
    /// `CARGO_TARGET_DIR`, `RUSTC`, `RUSTFLAGS`, or `PATH`.
    ///
    /// Every key is validated via [`validate_exec_env_allowlist_key`]; invalid
    /// and Tier 1 (`HardForbidden`) keys are silently skipped and never permitted.
    pub fn with_exec_guest_env_allowlist<I, S>(self, keys: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        for key in keys {
            let k = key.as_ref();
            if validate_exec_env_allowlist_key(k).is_ok() {
                guard.guest_env_allowlist.insert(k.to_string());
            }
        }
        drop(guard);
        self
    }

    /// Clears the subprocess environment (`Command::env_clear`) and supplies an
    /// explicit synthetic key/value environment map to subprocesses spawned by
    /// [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    pub fn with_exec_env_map(self, env: BTreeMap<String, String>) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::ExplicitMap(env);
        drop(guard);
        self
    }

    /// Explicitly opts into inheriting the full ambient host environment for
    /// subprocesses spawned by [`Host::with_shell`] or [`Host::with_exec_allowlist`].
    /// By default, subprocess environments are cleared (`ExecEnvPolicy::Clear`).
    pub fn with_exec_env_inherit(self) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.env = ExecEnvPolicy::Inherit;
        drop(guard);
        self
    }

    /// Sets the maximum captured stdout/stderr byte limit per subprocess
    /// invocation spawned by [`Host::with_shell`] or
    /// [`Host::with_exec_allowlist`] (defaults to [`SANDBOX_MAX_READ_BYTES`]).
    pub fn with_exec_max_output_bytes(self, max_bytes: usize) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.max_output_bytes = crate::host_os::clamp_safe_io_bytes(max_bytes);
        drop(guard);
        self
    }

    /// Confines `Exec-Proc`, `Exec-Interactive`, and `Exec` working directories
    /// (both explicit `req.cwd = Some (Cwd-Path ...)` and ambient `req.cwd = None`) to
    /// directories strictly within `allowed_roots`. Passing an empty iterator
    /// fails closed for path-based and ambient `cwd`; capability-bearing
    /// `Some (Cwd-Dir (cap, rel))` on `Proc-Req` and `Interactive-Proc-Req` is
    /// authorized directly by its active `Dir-Cap`.
    pub fn with_exec_cwd_roots<I, P>(self, allowed_roots: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: Into<PathBuf>,
    {
        let roots: Vec<PathBuf> = allowed_roots.into_iter().map(Into::into).collect();
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.cwd = ExecCwdPolicy::Roots(roots);
        drop(guard);
        self
    }

    /// Rejects explicit `req.cwd = Some (Cwd-Path ...)` overrides in `Exec-Proc` and
    /// `Exec-Interactive` while permitting ambient `req.cwd = None` execution
    /// (useful for CLI runners granting `--allow-exec` without `--ro-dir`/`--rw-dir`).
    /// Capability-bearing `Some (Cwd-Dir (cap, rel))` is authorized directly by its
    /// active `Dir-Cap`.
    pub fn forbid_exec_explicit_cwd(self) -> Self {
        let mut guard = self.exec_policy.lock().unwrap_or_else(|e| e.into_inner());
        guard.cwd = ExecCwdPolicy::AmbientOnly;
        drop(guard);
        self
    }

    /// Grants subprocess shell (`Exec-Shell`),
    /// structured argv (`Exec`), shell-free `Exec-Proc`, and `Exec-Interactive`
    /// capabilities on `std` hosts. Never enabled by default on `Host::new()`
    /// or `Host::sandbox()`.
    pub fn with_shell(mut self) -> Self {
        use std::process::Command;

        self.caps.forbid_exec_interactive = false;
        let pol_shell = Arc::clone(&self.exec_policy);
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
        let pol_batch = Arc::clone(&self.exec_policy);
        let par_batch = Arc::clone(&self.par_policy);
        let pol_batch_opts = Arc::clone(&self.exec_policy);
        let par_batch_opts = Arc::clone(&self.par_policy);
        let pol_inter = Arc::clone(&self.exec_policy);

        self.on_builtin_effect::<ExecShell, String, _>(
            crate::common::effect::EXEC_SHELL_EFFECT_ID,
            move |ExecShell(cmd)| {
                let policy = pol_shell.lock().unwrap_or_else(|e| e.into_inner()).clone();
                let mut c = Command::new("/bin/sh");
                c.arg("-c").arg(&cmd);
                if let ExecCwdPolicy::Roots(ref roots) = policy.cwd {
                    let canon = crate::kernel::validate_ambient_exec_cwd("Exec-Shell", roots)
                        .map_err(ProcError::into_message)?;
                    c.current_dir(&canon);
                }
                apply_exec_env(&mut c, &policy.env, true);
                crate::kernel::run_command_bounded_with_timeout(
                    &mut c,
                    &format!("Exec-Shell `{}`", cmd),
                    policy.max_output_bytes,
                    policy.timeout,
                )
            },
        )
        .on_builtin_effect::<Exec, String, _>(
            crate::common::effect::EXEC_EFFECT_ID,
            move |Exec(argv)| {
                let Some((prog, args)) = argv.split_first() else {
                    return Err("Exec expects a non-empty argv list `[program, ...]`".to_string());
                };
                if argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
                    return Err("Exec argv contains NUL byte".to_string());
                }
                let policy = pol_exec.lock().unwrap_or_else(|e| e.into_inner()).clone();
                let resolved = resolve_exec_program(prog).map_err(ProcError::into_message)?;
                let mut c = Command::new(resolved);
                c.args(args);
                if let ExecCwdPolicy::Roots(ref roots) = policy.cwd {
                    let canon = crate::kernel::validate_ambient_exec_cwd("Exec", roots)
                        .map_err(ProcError::into_message)?;
                    c.current_dir(&canon);
                }
                apply_exec_env(&mut c, &policy.env, false);
                crate::kernel::run_command_bounded_with_timeout(
                    &mut c,
                    &format!("Exec `{}`", prog),
                    policy.max_output_bytes,
                    policy.timeout,
                )
            },
        )
        .on_builtin_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(
            crate::common::effect::EXEC_PROC_EFFECT_ID,
            move |req| {
                let policy = pol_proc.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_proc_with_policy(&req, None, &policy))
            },
        )
        .on_builtin_effect::<ExecProcBatch, Vec<Result<ProcOutput, ProcError>>, _>(
            crate::common::effect::EXEC_PROC_BATCH_EFFECT_ID,
            move |ExecProcBatch((max_par, reqs))| {
                let policy = pol_batch.lock().unwrap_or_else(|e| e.into_inner()).clone();
                let host_max_par = par_batch
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .max_threads
                    .unwrap_or_else(|| {
                        std::thread::available_parallelism()
                            .map(|n| n.get())
                            .unwrap_or(1)
                    });
                exec_proc_batch_with_policy(
                    ExecBatchKind::Legacy,
                    max_par,
                    false,
                    &reqs,
                    None,
                    &policy,
                    host_max_par,
                )
            },
        )
        .on_builtin_effect::<ExecProcBatchOpts, Vec<Result<ProcOutput, ProcError>>, _>(
            crate::common::effect::EXEC_PROC_BATCH_OPTS_EFFECT_ID,
            move |ExecProcBatchOpts((opts, reqs))| {
                let policy = pol_batch_opts
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                let host_max_par = par_batch_opts
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .max_threads
                    .unwrap_or_else(|| {
                        std::thread::available_parallelism()
                            .map(|n| n.get())
                            .unwrap_or(1)
                    });
                exec_proc_batch_with_policy(
                    ExecBatchKind::Opts,
                    opts.max_concurrency,
                    opts.fail_fast,
                    &reqs,
                    None,
                    &policy,
                    host_max_par,
                )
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

    /// Grants structured shell-free subprocess execution (`Exec`, `Exec-Proc`,
    /// and `Exec-Proc-Batch`) strictly restricted to validated executable specs
    /// in `allowed_programs` (zero `/bin/sh -c`; explicitly revokes
    /// `Exec-Shell` via [`Host::forbid_shell`]). Relative executable paths and
    /// invalid specs are excluded and fail closed. `Exec-Interactive` requires
    /// explicit opt-in via [`Host::with_exec_interactive_allowlist`].
    ///
    /// Environments are cleared (`env_clear`) by default and script `env`
    /// overrides require explicit [`Host::with_exec_env_allowlist`].
    pub fn with_exec_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let allow: BTreeSet<String> = allowed_programs
            .into_iter()
            .map(Into::into)
            .filter(|p| validate_exec_program_spec(p).is_ok())
            .collect();
        self.with_exec_allowlist_set(allow)
    }

    fn with_exec_allowlist_set(mut self, allow: BTreeSet<String>) -> Self {
        use std::process::Command;

        // Revoke any unrestricted `Exec-Interactive` handler installed by a
        // prior `with_shell()` so interactive execution always requires
        // explicit opt-in via `with_exec_interactive_allowlist`. Removing the
        // named handler already suppresses terminal suspend when unhandled.
        self.handlers.named.remove("Exec-Interactive");
        self.effect_sigs.remove("Exec-Interactive");
        self.caps.forbid_exec_interactive = false;
        let allow_proc = allow.clone();
        let allow_batch = allow.clone();
        let allow_batch_opts = allow.clone();
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
        let pol_batch = Arc::clone(&self.exec_policy);
        let par_batch = Arc::clone(&self.par_policy);
        let pol_batch_opts = Arc::clone(&self.exec_policy);
        let par_batch_opts = Arc::clone(&self.par_policy);
        self.forbid_shell()
            .on_builtin_effect::<Exec, String, _>(
                crate::common::effect::EXEC_EFFECT_ID,
                move |Exec(argv)| {
                    let Some((prog, args)) = argv.split_first() else {
                        return Err(
                            "Exec expects a non-empty argv list `[program, ...]`".to_string()
                        );
                    };
                    if argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
                        return Err("Exec argv contains NUL byte".to_string());
                    }
                    if !allow.contains(prog) {
                        return Err(format!(
                            "Exec access denied: program '{}' is not in allowlist",
                            prog
                        ));
                    }
                    let policy = pol_exec.lock().unwrap_or_else(|e| e.into_inner()).clone();
                    let resolved = resolve_exec_program(prog).map_err(ProcError::into_message)?;
                    let mut c = Command::new(resolved);
                    c.args(args);
                    if let ExecCwdPolicy::Roots(ref roots) = policy.cwd {
                        let canon = crate::kernel::validate_ambient_exec_cwd("Exec", roots)
                            .map_err(ProcError::into_message)?;
                        c.current_dir(&canon);
                    }
                    apply_exec_env(&mut c, &policy.env, false);
                    crate::kernel::run_command_bounded_with_timeout(
                        &mut c,
                        &format!("Exec `{}`", prog),
                        policy.max_output_bytes,
                        policy.timeout,
                    )
                },
            )
            .on_builtin_effect::<ExecProc, Result<ProcOutput, ProcError>, _>(
                crate::common::effect::EXEC_PROC_EFFECT_ID,
                move |req| {
                    let policy = pol_proc.lock().unwrap_or_else(|e| e.into_inner()).clone();
                    Ok(exec_proc_with_policy(&req, Some(&allow_proc), &policy))
                },
            )
            .on_builtin_effect::<ExecProcBatch, Vec<Result<ProcOutput, ProcError>>, _>(
                crate::common::effect::EXEC_PROC_BATCH_EFFECT_ID,
                move |ExecProcBatch((max_par, reqs))| {
                    let policy = pol_batch.lock().unwrap_or_else(|e| e.into_inner()).clone();
                    let host_max_par = par_batch
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .max_threads
                        .unwrap_or_else(|| {
                            std::thread::available_parallelism()
                                .map(|n| n.get())
                                .unwrap_or(1)
                        });
                    exec_proc_batch_with_policy(
                        ExecBatchKind::Legacy,
                        max_par,
                        false,
                        &reqs,
                        Some(&allow_batch),
                        &policy,
                        host_max_par,
                    )
                },
            )
            .on_builtin_effect::<ExecProcBatchOpts, Vec<Result<ProcOutput, ProcError>>, _>(
                crate::common::effect::EXEC_PROC_BATCH_OPTS_EFFECT_ID,
                move |ExecProcBatchOpts((opts, reqs))| {
                    let policy = pol_batch_opts
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .clone();
                    let host_max_par = par_batch_opts
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .max_threads
                        .unwrap_or_else(|| {
                            std::thread::available_parallelism()
                                .map(|n| n.get())
                                .unwrap_or(1)
                        });
                    exec_proc_batch_with_policy(
                        ExecBatchKind::Opts,
                        opts.max_concurrency,
                        opts.fail_fast,
                        &reqs,
                        Some(&allow_batch_opts),
                        &policy,
                        host_max_par,
                    )
                },
            )
    }

    /// Explicitly grants interactive stdio-inheriting `Exec-Interactive`
    /// execution strictly restricted to validated executable specs in
    /// `allowed_programs`, honoring host `exec_policy` (`timeout`, `env`, and
    /// `allowed_cwd_roots`). Relative executable paths are excluded.
    pub fn with_exec_interactive_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let allow_inter: BTreeSet<String> = allowed_programs
            .into_iter()
            .map(Into::into)
            .filter(|p| validate_exec_program_spec(p).is_ok())
            .collect();
        self.with_exec_interactive_allowlist_set(allow_inter)
    }

    fn with_exec_interactive_allowlist_set(mut self, allow_inter: BTreeSet<String>) -> Self {
        self.caps.forbid_exec_interactive = false;
        let pol_inter = Arc::clone(&self.exec_policy);
        self.on_builtin_effect::<ExecInteractive, Result<i64, ProcError>, _>(
            crate::common::effect::EXEC_INTERACTIVE_EFFECT_ID,
            move |req| {
                let policy = pol_inter.lock().unwrap_or_else(|e| e.into_inner()).clone();
                Ok(exec_interactive_with_policy(req, Some(&allow_inter), &policy))
            },
        )
    }

    /// Alias for [`Host::with_exec_allowlist`] highlighting structured
    /// shell-free `Exec-Proc` capability granting with `Exec-Shell` forbidden.
    pub fn with_exec_proc_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.with_exec_allowlist(allowed_programs)
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wave12d_classify_exec_env_key_two_tier_policy() {
        // Invalid syntax is always rejected.
        for bad in ["", "A=B", "FOO BAR", "FOO\tBAR", "FOO\nBAR", "FOO\0BAR", "\rX"] {
            assert!(
                classify_exec_env_key(bad).is_err(),
                "expected syntax rejection for {:?}",
                bad
            );
            assert!(
                validate_exec_env_allowlist_key(bad).is_err(),
                "expected allowlist syntax rejection for {:?}",
                bad
            );
        }

        // Tier 1 (HardForbidden): blocked in both host-inherit allowlists and guest overrides.
        for tier1 in [
            "LD_PRELOAD",
            "ld_library_path",
            "DYLD_INSERT_LIBRARIES",
            "BASH_FUNC_foo%%",
            "LUA_PATH",
            "LUA_CPATH",
            "JANET_PATH",
            "GIT_CONFIG_PARAMETERS",
            "GIT_CONFIG_COUNT",
            "GIT_SSH",
            "GIT_SSH_COMMAND",
            "GIT_SSH_VARIANT",
            "SSH_ASKPASS",
            "SSH_ASKPASS_REQUIRE",
            "PYTHONSTARTUP",
            "PYTHONPATH",
            "PYTHONHOME",
            "PYTHONUSERBASE",
            "PERL5OPT",
            "PERL5LIB",
            "RUBYOPT",
            "RUBYLIB",
            "RUBYPATH",
            "BASH_ENV",
            "ENV",
            "IFS",
            "PROMPT_COMMAND",
            "SHELLOPTS",
            "BASHOPTS",
            "PS4",
            "CDPATH",
            "GLOBIGNORE",
            "PAGER",
            "pager",
            "EDITOR",
            "VISUAL",
            "SHELL",
            "GLIBC_TUNABLES",
            "GCONV_PATH",
            "LOCPATH",
            "HOSTALIASES",
            "RESOLV_HOST_CONF",
            "RES_OPTIONS",
            "OPENSSL_CONF",
            "OPENSSL_ENGINES",
            "OPENSSL_MODULES",
            "RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "RUSTDOC",
            "RUSTDOCFLAGS",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "cargo_build_rustc_wrapper",
            "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
            "cargo_build_rustc_workspace_wrapper",
            "CARGO_BUILD_RUSTC",
            "cargo_build_rustc",
            "CARGO_ENCODED_RUSTFLAGS",
            "CARGO_BUILD_RUSTFLAGS",
            "CARGO_BUILD_RUSTDOC",
            "CARGO_BUILD_RUSTDOCFLAGS",
            "CARGO_ENCODED_RUSTDOCFLAGS",
            "CARGO_REGISTRY_CREDENTIAL_PROCESS",
            "CARGO_REGISTRY_CREDENTIAL_PROVIDER",
            "CARGO_REGISTRY_GLOBAL_CREDENTIAL_PROVIDERS",
            "CARGO_DOC_BROWSER",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER",
            "cargo_target_x86_64_unknown_linux_gnu_runner",
            "CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER",
            "cargo_target_aarch64_unknown_linux_musl_linker",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "cargo_target_x86_64_unknown_linux_gnu_rustflags",
            "CARGO_REGISTRIES_CRATES_IO_CREDENTIAL_PROCESS",
            "CARGO_REGISTRIES_CRATES_IO_CREDENTIAL_PROVIDER",
            "CARGO_CREDENTIAL_ALIAS_DEFAULT",
            "CARGO_ALIAS_B",
            "NIX_USER_CONF_FILES",
            "nix_user_conf_files",
            "NIX_CONF_DIR",
            "NIX_BUILD_HOOK",
            "NIX_PAGER",
            "GIT_CONFIG",
            "git_config",
            "GIT_PAGER",
            "git_pager",
            "GIT_PROXY_COMMAND",
            "GIT_EXEC_PATH",
            "GIT_ASKPASS",
            "GIT_TEMPLATE_DIR",
            "GIT_EXTERNAL_DIFF",
            "GIT_SEQUENCE_EDITOR",
            "GIT_EDITOR",
            "GIT_TRACE",
            "GIT_TRACE_PACKET",
            "GIT_TRACE2",
            "GIT_TRACE2_PERF",
            "git_trace2_event",
            "PERLLIB",
            "NODE_OPTIONS",
            "NODE_PATH",
            "NODE_EXTRA_CA_CERTS",
            "JAVA_TOOL_OPTIONS",
            "_JAVA_OPTIONS",
            "MAKEFLAGS",
            "ZDOTDIR",
            "VIMINIT",
            "EXINIT",
            "LESSOPEN",
            "LESSCLOSE",
            "KK_CACHE_DIR",
            "kk_cache_dir",
        ] {
            assert_eq!(
                classify_exec_env_key(tier1),
                Ok(ExecEnvKeyTier::HardForbidden),
                "expected HardForbidden for {}",
                tier1
            );
            let err = validate_exec_env_allowlist_key(tier1)
                .expect_err("allowlist must reject Tier 1 key");
            assert!(
                err.contains("in subprocess environment allowlist") && !err.contains("--allow-exec-env"),
                "expected context-neutral allowlist error for {}, got: {}",
                tier1,
                err
            );
        }

        // Tier 2 (Operational): permitted in allowlists, denied in guest env unless explicitly allowlisted.
        for tier2 in [
            "CARGO",
            "cargo",
            "CARGO_TARGET_DIR",
            "CARGO_HOME",
            "RUSTC",
            "RUSTFLAGS",
            "PATH",
            "HOME",
            "XDG_CONFIG_HOME",
            "XDG_CACHE_HOME",
            "NIX_CONFIG",
            "NIX_STORE",
            "GIT_DIR",
            "GIT_WORK_TREE",
            "TMPDIR",
            "SSL_CERT_FILE",
            "SSL_CERT_DIR",
            "HTTP_PROXY",
            "HTTPS_PROXY",
            "ALL_PROXY",
            "NO_PROXY",
        ] {
            assert_eq!(
                classify_exec_env_key(tier2),
                Ok(ExecEnvKeyTier::Operational),
                "expected Operational for {}",
                tier2
            );
            assert!(
                validate_exec_env_allowlist_key(tier2).is_ok(),
                "allowlist must permit Tier 2 key {}",
                tier2
            );
        }

        // Allowed benign keys.
        for ok_key in ["LC_ALL", "LANG", "TERM", "USER", "KIKKO_ENV", "MY_APP_MODE"] {
            assert_eq!(
                classify_exec_env_key(ok_key),
                Ok(ExecEnvKeyTier::Allowed),
                "expected Allowed for {}",
                ok_key
            );
            assert!(validate_exec_env_allowlist_key(ok_key).is_ok());
        }
    }

    #[test]
    fn wave12d_validate_exec_program_spec_rejects_relative_and_invalid_paths() {
        for ok in ["echo", "git", "nix", "/bin/echo", "/usr/bin/env"] {
            assert!(
                validate_exec_program_spec(ok).is_ok(),
                "expected valid program spec {:?}",
                ok
            );
        }
        for bad in [
            "",
            ".",
            "..",
            "C:evil.exe",
            "C:",
            "foo:bar",
            "./tool",
            "../tool",
            "bin/helper",
            r"bin\helper",
            r".\tool",
            "/usr/../bin/sh",
            "/bin/.",
            r"/bin\.",
            "/bin/./echo",
            "/bin/./.",
            "/bin/echo/",
            "/",
            "echo\0bad",
            "echo\nbad",
            "echo\rbad",
        ] {
            assert!(
                validate_exec_program_spec(bad).is_err(),
                "expected invalid program spec {:?}",
                bad
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn wave12d_exec_proc_batch_live_atomic_output_budget_caps_parallel_workers() {
        if !Path::new("/bin/sh").exists() {
            return;
        }
        // Pure POSIX shell script (no PATH needed under `env_clear`) writing
        // 10 KiB to stdout and 10 KiB to stderr (20 KiB per worker).
        let emit_20k = concat!(
            "a='0123456789abcdef';",
            "a=\"$a$a$a$a$a$a$a$a\";",
            "a=\"$a$a$a$a$a$a$a$a\";",
            "i=0;",
            "while [ $i -lt 10 ]; do ",
            "printf '%s' \"$a\"; ",
            "printf '%s' \"$a\" >&2; ",
            "i=$((i + 1)); ",
            "done"
        );
        let reqs: Vec<ExecProc> = (0..6)
            .map(|_| ExecProc {
                argv: vec![
                    "/bin/sh".to_string(),
                    "-c".to_string(),
                    emit_20k.to_string(),
                ],
                cwd: None,
                stdin: crate::kernel::ProcStdin::Bytes(crate::common::Bytes(Vec::new())),
                env: None,
                timeout_ms: Some(10_000),
            })
            .collect();

        let policy = ExecPolicy {
            timeout: Some(std::time::Duration::from_secs(10)),
            env: ExecEnvPolicy::Clear,
            guest_env_allowlist: BTreeSet::new(),
            cwd: ExecCwdPolicy::Unrestricted,
            max_output_bytes: 64 * 1024,
        };
        let batch_cap = 32 * 1024;
        let results = exec_proc_batch_with_policy_and_cap(
            ExecBatchConfig {
                kind: ExecBatchKind::Legacy,
                max_parallel: 6,
                fail_fast: false,
            },
            &reqs,
            None,
            &policy,
            6,
            batch_cap,
        )
        .expect("parallel batch must return cleanly without panicking");
        assert_eq!(results.len(), 6);

        let mut total_ok_bytes: usize = 0;
        let mut limit_errors: usize = 0;
        for res in results {
            match res {
                Ok(out) => {
                    total_ok_bytes = total_ok_bytes
                        .saturating_add(out.stdout.0.len())
                        .saturating_add(out.stderr.0.len());
                }
                Err(ProcError::OutputLimit(msg)) => {
                    assert!(
                        msg.contains("Exec-Proc-Batch cumulative output exceeded"),
                        "unexpected OutputLimit message: {}",
                        msg
                    );
                    limit_errors += 1;
                }
                Err(other) => panic!("expected Ok or OutputLimit, got {:?}", other),
            }
        }
        assert!(
            total_ok_bytes <= batch_cap,
            "cumulative captured bytes {} exceeded batch cap {}",
            total_ok_bytes,
            batch_cap
        );
        assert!(
            limit_errors >= 4,
            "expected at least 4 of 6 parallel 20 KiB workers to hit 32 KiB live cap, got {}",
            limit_errors
        );

        // Exact-fit parallel batch: 4 workers x 4 KiB = 16 KiB succeeds cleanly.
        let emit_4k = concat!(
            "a='0123456789abcdef';",
            "a=\"$a$a$a$a$a$a$a$a\";",
            "a=\"$a$a$a$a$a$a$a$a\";",
            "printf '%s%s%s%s' \"$a\" \"$a\" \"$a\" \"$a\""
        );
        let exact_reqs: Vec<ExecProc> = (0..4)
            .map(|_| ExecProc {
                argv: vec![
                    "/bin/sh".to_string(),
                    "-c".to_string(),
                    emit_4k.to_string(),
                ],
                cwd: None,
                stdin: crate::kernel::ProcStdin::Bytes(crate::common::Bytes(Vec::new())),
                env: None,
                timeout_ms: Some(10_000),
            })
            .collect();
        let exact_results = exec_proc_batch_with_policy_and_cap(
            ExecBatchConfig {
                kind: ExecBatchKind::Legacy,
                max_parallel: 4,
                fail_fast: false,
            },
            &exact_reqs,
            None,
            &policy,
            4,
            16 * 1024,
        )
        .expect("exact-fit parallel batch must succeed");
        assert_eq!(exact_results.len(), 4);
        let exact_total: usize = exact_results
            .into_iter()
            .map(|r| {
                let out = r.expect("exact-fit item must succeed");
                out.stdout.0.len() + out.stderr.0.len()
            })
            .sum();
        assert_eq!(exact_total, 16 * 1024);

        // Overflow-safe deadline arithmetic in `exec_interactive_with_policy`.
        let max_policy = ExecPolicy {
            timeout: Some(std::time::Duration::MAX),
            ..policy
        };
        let code = exec_interactive_with_policy(
            ExecInteractive {
                argv: vec!["/bin/sh".to_string(), "-c".to_string(), "exit 0".to_string()],
                cwd: None,
                env: None,
            },
            None,
            &max_policy,
        )
        .expect("Duration::MAX timeout in exec_interactive must not panic");
        assert_eq!(code, 0);
    }
}
