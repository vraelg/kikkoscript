use std::{
    fs,
    path::{Path, PathBuf},
};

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
pub(super) struct ExecPolicy {
    timeout: Option<std::time::Duration>,
    env: ExecEnvPolicy,
    /// Optional set of canonical root directories that `Exec-Proc` `cwd` is
    /// confined within (`None` = unrestricted real non-symlink directories;
    /// `Some(vec)` = must be strictly inside one of the allowed roots).
    allowed_cwd_roots: Option<Vec<PathBuf>>,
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
        || matches!(
            upper.as_str(),
            "PATH"
                | "HOME"
                | "BASH_ENV"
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

/// Resolves a bare executable name against the host process `PATH` prior to
/// `Command::env_clear()`, so allowlisted programs work on NixOS and hermetic
/// sandboxes (where binaries live outside `/usr/bin`) without leaking the
/// host `PATH` into the child or allowing guest `env` overrides to hijack
/// binary lookup.
pub(crate) fn resolve_exec_program(prog: &str) -> PathBuf {
    if !prog.contains('/') && !prog.contains('\\') {
        if let Some(resolved) = crate::host_os::os_which(prog) {
            return PathBuf::from(resolved);
        }
    }
    PathBuf::from(prog)
}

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
            ExecEnvPolicy::Clear => {
                return Err(ProcError::Denied(
                    "Exec-Proc script env overrides require host `with_exec_env_allowlist` (default policy is `Clear`)"
                        .to_string(),
                ));
            }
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
            ExecEnvPolicy::Inherit => {}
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
            ExecEnvPolicy::Clear => {
                return Err(ProcError::Denied(
                    "Exec-Interactive script env overrides require host `with_exec_env_allowlist` (default policy is `Clear`)"
                        .to_string(),
                ));
            }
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
            ExecEnvPolicy::Inherit => {}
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
    pub fn with_forbid_shell(self) -> Self {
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

    /// Confines `Exec-Proc` working directory (`cwd`) requests to directories
    /// strictly within `allowed_roots`. Passing an empty iterator forbids all
    /// explicit `cwd` overrides.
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
                apply_exec_env(&mut c, &policy.env, true);
                crate::kernel::run_command_bounded_with_timeout(
                    &mut c,
                    &format!("Exec-Shell `{}`", cmd),
                    SANDBOX_MAX_READ_BYTES,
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
                let mut c = Command::new(resolve_exec_program(prog));
                c.args(args);
                apply_exec_env(&mut c, &policy.env, false);
                crate::kernel::run_command_bounded_with_timeout(
                    &mut c,
                    &format!("Exec `{}`", prog),
                    SANDBOX_MAX_READ_BYTES,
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
    /// [`Host::with_forbid_shell`]). `Exec-Interactive` requires explicit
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
        self.with_forbid_shell()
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
                    let mut c = Command::new(resolve_exec_program(prog));
                    c.args(args);
                    apply_exec_env(&mut c, &policy.env, false);
                    crate::kernel::run_command_bounded_with_timeout(
                        &mut c,
                        &format!("Exec `{}`", prog),
                        SANDBOX_MAX_READ_BYTES,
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
