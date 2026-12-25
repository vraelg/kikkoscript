use std::path::PathBuf;

use crate::{
    compat::*,
    kernel::{Exec, ExecInteractive, ExecProc, ExecShell, ProcError, ProcOutput},
};

use super::{Host, SANDBOX_MAX_READ_BYTES};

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
    /// Rejects explicit `req.cwd = Some(...)` overrides while permitting ambient
    /// `req.cwd = None` execution.
    AmbientOnly,
    /// Both `req.cwd = Some(...)` and ambient `req.cwd = None` (`current_dir()`)
    /// must resolve inside one of the configured canonical root directories
    /// (empty roots fails closed).
    Roots(Vec<PathBuf>),
}

#[derive(Debug, Clone)]
pub(super) struct ExecPolicy {
    timeout: Option<std::time::Duration>,
    env: ExecEnvPolicy,
    cwd: ExecCwdPolicy,
    max_output_bytes: usize,
}

impl Default for ExecPolicy {
    fn default() -> Self {
        Self {
            timeout: None,
            env: ExecEnvPolicy::Clear,
            cwd: ExecCwdPolicy::Unrestricted,
            max_output_bytes: SANDBOX_MAX_READ_BYTES,
        }
    }
}

/// Returns `true` for dynamic-linker, shell-startup, or runtime code-injection
/// environment variable names that scripts must never supply via `Exec-Proc`.
pub(crate) fn is_forbidden_exec_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    upper.starts_with("LD_")
        || upper.starts_with("DYLD_")
        || upper.starts_with("BASH_FUNC_")
        || upper.starts_with("XDG_")
        || upper.starts_with("GIT_")
        || upper.starts_with("CARGO_")
        || upper.starts_with("SSL_CERT_")
        || upper.starts_with("NIX_")
        || matches!(
            upper.as_str(),
            "PATH"
                | "HOME"
                | "BASH_ENV"
                | "ENV"
                | "IFS"
                | "PROMPT_COMMAND"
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
                | "RESOLV_HOST_CONF"
                | "RES_OPTIONS"
                | "OPENSSL_CONF"
                | "JAVA_TOOL_OPTIONS"
                | "_JAVA_OPTIONS"
                | "RUSTC_WRAPPER"
                | "MAKEFLAGS"
                | "ZDOTDIR"
                | "SSH_ASKPASS"
                | "HTTP_PROXY"
                | "HTTPS_PROXY"
                | "ALL_PROXY"
                | "NO_PROXY"
                | "LESSOPEN"
                | "LESSCLOSE"
        )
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

/// Resolves a bare executable name strictly against absolute host `PATH`
/// directories prior to `Command::env_clear()`, failing closed with zero libc
/// `execvp` fallback if the program is not found.
pub(crate) fn resolve_exec_program(prog: &str) -> Result<PathBuf, ProcError> {
    if !prog.chars().any(std::path::is_separator) {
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
    cwd: Option<&str>,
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
    match (&policy.cwd, cwd) {
        (ExecCwdPolicy::Unrestricted, Some(cwd_str)) => {
            let canon_cwd = crate::kernel::validate_exec_cwd(cwd_str, op, None)?;
            c.current_dir(&canon_cwd);
        }
        (ExecCwdPolicy::Unrestricted, None) => {}
        (ExecCwdPolicy::AmbientOnly, Some(_)) => {
            return Err(ProcError::Denied(format!(
                "{} explicit cwd overrides are forbidden by host policy",
                op
            )));
        }
        (ExecCwdPolicy::AmbientOnly, None) => {}
        (ExecCwdPolicy::Roots(roots), Some(cwd_str)) => {
            let canon_cwd = crate::kernel::validate_exec_cwd(cwd_str, op, Some(roots.as_slice()))?;
            c.current_dir(&canon_cwd);
        }
        (ExecCwdPolicy::Roots(roots), None) => {
            let canon_ambient = crate::kernel::validate_ambient_exec_cwd(op, roots.as_slice())?;
            c.current_dir(&canon_ambient);
        }
    }
    if let Some(explicit_env) = env {
        match &policy.env {
            ExecEnvPolicy::Clear => {
                return Err(ProcError::Denied(format!(
                    "{} script env overrides require host `with_exec_env_allowlist` (default policy is `Clear`)",
                    op
                )));
            }
            ExecEnvPolicy::ExplicitMap(_) => {
                return Err(ProcError::Denied(format!(
                    "{} script env overrides are forbidden when host locks an explicit env map",
                    op
                )));
            }
            ExecEnvPolicy::AllowKeys(allowed) => {
                for k in explicit_env.keys() {
                    if !allowed.contains(k) {
                        return Err(ProcError::Denied(format!(
                            "{} env key '{}' is not in host allowlist",
                            op, k
                        )));
                    }
                }
            }
            ExecEnvPolicy::Inherit => {}
        }
        crate::kernel::validate_exec_env_entries(explicit_env, op)?;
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

fn exec_proc_with_policy(
    req: ExecProc,
    allowlist: Option<&BTreeSet<String>>,
    policy: &ExecPolicy,
) -> Result<ProcOutput, ProcError> {
    let (prog, mut c) = build_exec_command(
        "Exec-Proc",
        &req.argv,
        req.cwd.as_deref(),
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
        req.stdin.0.as_slice(),
        policy.max_output_bytes,
        effective_timeout,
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
        req.cwd.as_deref(),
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
    let status = if let Some(timeout) = policy.timeout {
        let deadline = std::time::Instant::now() + timeout;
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
    /// Explicitly forbids `Exec-Shell`, failing closed even if
    /// another builder previously enabled shell execution.
    pub fn forbid_shell(self) -> Self {
        self.on_builtin_effect::<ExecShell, String, _>(
            crate::common::effect::EXEC_SHELL_EFFECT_ID,
            |_| Err("Exec-Shell is explicitly forbidden by host policy".to_string()),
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
    /// (both explicit `req.cwd = Some(...)` and ambient `req.cwd = None`) to
    /// directories strictly within `allowed_roots`. Passing an empty iterator
    /// fails closed for all executions.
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

    /// Rejects explicit `req.cwd = Some(...)` overrides in `Exec-Proc` and
    /// `Exec-Interactive` while permitting ambient `req.cwd = None` execution
    /// (useful for CLI runners granting `--allow-exec` without `--ro-dir`/`--rw-dir`).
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
    pub fn with_shell(self) -> Self {
        use std::process::Command;

        let pol_shell = Arc::clone(&self.exec_policy);
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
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

    /// Grants structured shell-free subprocess execution (`Exec` and `Exec-Proc`)
    /// strictly restricted to executable names in `allowed_programs` (zero
    /// `/bin/sh -c`; explicitly revokes `Exec-Shell` via
    /// [`Host::forbid_shell`]). `Exec-Interactive` requires explicit
    /// opt-in via [`Host::with_exec_interactive_allowlist`].
    ///
    /// Environments are cleared (`env_clear`) by default and script `env`
    /// overrides require explicit [`Host::with_exec_env_allowlist`].
    pub fn with_exec_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let allow: BTreeSet<String> = allowed_programs.into_iter().map(Into::into).collect();
        self.with_exec_allowlist_set(allow)
    }

    fn with_exec_allowlist_set(mut self, allow: BTreeSet<String>) -> Self {
        use std::process::Command;

        // Revoke any unrestricted `Exec-Interactive` handler installed by a
        // prior `with_shell()` so interactive execution always requires
        // explicit opt-in via `with_exec_interactive_allowlist`.
        self.handlers.named.remove("Exec-Interactive");
        self.effect_sigs.remove("Exec-Interactive");
        let allow_proc = allow.clone();
        let pol_exec = Arc::clone(&self.exec_policy);
        let pol_proc = Arc::clone(&self.exec_policy);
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
                    Ok(exec_proc_with_policy(req, Some(&allow_proc), &policy))
                },
            )
    }

    /// Explicitly grants interactive stdio-inheriting `Exec-Interactive`
    /// execution strictly restricted to executable names in `allowed_programs`,
    /// honoring host `exec_policy` (`timeout`, `env`, and `allowed_cwd_roots`).
    pub fn with_exec_interactive_allowlist<I, S>(self, allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let allow_inter: BTreeSet<String> =
            allowed_programs.into_iter().map(Into::into).collect();
        self.with_exec_interactive_allowlist_set(allow_inter)
    }

    fn with_exec_interactive_allowlist_set(self, allow_inter: BTreeSet<String>) -> Self {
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
