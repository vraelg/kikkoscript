use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, IsTerminal as _, Read as _},
    path::{Component, Path, PathBuf},
};

use kikkoscript::{
    host::{current_os_all_uids, validate_temp_base_dir, Host, HostError, SANDBOX_MAX_READ_BYTES},
    Data, Edition, Module, ModuleCache, SANDBOX_MAX_FRAMES, SANDBOX_MEMORY_BUDGET,
};

use crate::{
    cache::PersistentCache,
    cli::{
        validate_cli_exec_program, validate_env_key, validate_exec_env_key, RunOpts,
        MAX_CLI_IO_BYTES,
    },
    deps::{self, KeyBasePolicy, ResolveOptions},
    manifest::{select_run_target, TargetKind, WorkspaceContext},
};

/// Default VM instruction step budget when `kk run --sandbox` is active.
pub(crate) const CLI_SANDBOX_STEPS: usize = 5_000_000;

/// Maximum password length in bytes for interactive TTY `Read-Password` prompts
/// (matching `kikkoscript::host_os::MAX_PASSWORD_BYTES`).
pub(crate) const CLI_MAX_PASSWORD_BYTES: usize = 4096;

/// `io::Read` + `io::BufRead` adapter over `std::io::stdin()` that locks the
/// global stdin mutex strictly for each individual OS read and drops it
/// immediately afterward.
///
/// Avoiding a held `StdinLock` across VM execution prevents deadlocks with
/// `PosixTermDriver`'s `kk-term-stdin` reader thread and stdio-inheriting
/// `Exec-Interactive` child processes.
pub(crate) struct PerCallStdin {
    buf: Vec<u8>,
    pos: usize,
    filled: usize,
}

impl PerCallStdin {
    pub(crate) fn new() -> Self {
        Self {
            buf: Vec::new(),
            pos: 0,
            filled: 0,
        }
    }
}

impl io::Read for PerCallStdin {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if self.pos < self.filled {
            let avail = &self.buf[self.pos..self.filled];
            let n = avail.len().min(out.len());
            out[..n].copy_from_slice(&avail[..n]);
            self.pos += n;
            if self.pos == self.filled {
                self.pos = 0;
                self.filled = 0;
            }
            return Ok(n);
        }
        io::stdin().read(out)
    }
}

impl io::BufRead for PerCallStdin {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.pos >= self.filled {
            let mut stdin = io::stdin();
            // Read 1 byte per syscall on interactive TTYs so `Read-Line` stops
            // at the exact `\n` without trapping unread type-ahead bytes inside
            // `PerCallStdin::buf` where `PosixTermDriver` (which shares
            // `std::io::stdin()`) or an `Exec-Interactive` child could not read
            // them.
            let chunk_len = if stdin.is_terminal() { 1 } else { 8192 };
            if self.buf.len() < chunk_len {
                self.buf.resize(chunk_len, 0);
            }
            self.pos = 0;
            self.filled = 0;
            let n = stdin.read(&mut self.buf[..chunk_len])?;
            self.filled = n;
        }
        Ok(&self.buf[self.pos..self.filled])
    }

    fn consume(&mut self, amt: usize) {
        self.pos = self.pos.saturating_add(amt).min(self.filled);
        if self.pos == self.filled {
            self.pos = 0;
            self.filled = 0;
        }
    }
}

/// Result of executing a script or package via [`run_with_streams`].
#[derive(Debug, PartialEq)]
pub enum RunOutcome {
    Value(Data),
    Exit(i32),
}

/// Fail-closed `--forbid-root` check rejecting real, effective, saved-set-UID,
/// or filesystem-UID 0, or any failure to inspect the current process UIDs.
pub(crate) fn enforce_forbid_root(uids_res: Result<[i64; 4], String>) -> Result<(), String> {
    let uids = uids_res.map_err(|err| {
        format!(
            "Unable to verify non-root identity for `--forbid-root`: {}",
            err
        )
    })?;
    if uids.contains(&0) {
        return Err(
            "Refusing to execute as root (real, effective, saved, or filesystem UID is 0 under `--forbid-root`)"
                .to_string(),
        );
    }
    Ok(())
}

/// Validates that a CLI capability directory argument is non-empty, contains no
/// NUL bytes or `..` parent traversal segments, introduces no intermediate or
/// leaf symlinks in relative paths, and points to a real directory (never a
/// leaf symlink), then canonicalizes the validated root anchor once.
///
/// Legitimate OS or mount ancestor symlinks above the current working directory
/// or above absolute paths (such as `/tmp -> /private/tmp` or `/var/run -> /run`)
/// are tolerated while `JailedDirCap` rejects every symlink beneath the canonical
/// root.
pub(crate) fn validate_cli_dir(flag: &str, dir: &Path) -> Result<PathBuf, String> {
    validate_cli_dir_with_cwd(flag, dir, None)
}

fn validate_cli_dir_with_cwd(
    flag: &str,
    dir: &Path,
    cwd_override: Option<&Path>,
) -> Result<PathBuf, String> {
    if dir.as_os_str().is_empty() {
        return Err(format!(
            "Invalid directory '' for `{}`: path cannot be empty",
            flag
        ));
    }
    if dir.as_os_str().to_string_lossy().as_bytes().contains(&0) {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path contains NUL byte",
            dir.display(),
            flag
        ));
    }
    for comp in dir.components() {
        if matches!(comp, Component::ParentDir) {
            return Err(format!(
                "Invalid directory '{}' for `{}`: parent directory traversal (`..`) is forbidden",
                dir.display(),
                flag
            ));
        }
    }
    let clean_dir = crate::manifest::strip_trailing_slashes(dir);
    let check_target = if !clean_dir.is_absolute() {
        let cwd = match cwd_override {
            Some(p) => p.to_path_buf(),
            None => std::env::current_dir().map_err(|err| {
                format!(
                    "Invalid directory '{}' for `{}`: unable to resolve current working directory: {}",
                    dir.display(),
                    flag,
                    err
                )
            })?,
        };
        crate::manifest::verify_relative_path_no_symlinks(&cwd, &clean_dir).map_err(|err| {
            format!(
                "Invalid directory '{}' for `{}`: {}",
                dir.display(),
                flag,
                err
            )
        })?
    } else {
        clean_dir.clone()
    };
    let lmeta = fs::symlink_metadata(&check_target).map_err(|err| {
        format!(
            "Invalid directory '{}' for `{}`: {}",
            dir.display(),
            flag,
            err
        )
    })?;
    if lmeta.file_type().is_symlink() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path cannot be a symlink",
            dir.display(),
            flag
        ));
    }
    if !lmeta.is_dir() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: path is not a directory",
            dir.display(),
            flag
        ));
    }
    let canon = fs::canonicalize(&check_target).map_err(|err| {
        format!(
            "Invalid directory '{}' for `{}`: unable to canonicalize: {}",
            dir.display(),
            flag,
            err
        )
    })?;
    let canon_meta = fs::symlink_metadata(&canon).map_err(|err| {
        format!(
            "Invalid directory '{}' for `{}`: canonical target unavailable: {}",
            dir.display(),
            flag,
            err
        )
    })?;
    if canon_meta.file_type().is_symlink() || !canon_meta.is_dir() {
        return Err(format!(
            "Invalid directory '{}' for `{}`: canonical target is not a directory",
            dir.display(),
            flag
        ));
    }
    Ok(canon)
}

pub fn run(opts: RunOpts) -> Result<i32, String> {
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let mut stdin_reader = PerCallStdin::new();
    let allow_posix_read_password = opts.allow_stdin && !opts.sandbox;
    let stdin_opt: Option<&mut dyn io::BufRead> = if opts.allow_stdin {
        Some(&mut stdin_reader)
    } else {
        None
    };
    match run_with_streams_inner(
        opts,
        &mut stdout,
        &mut stderr,
        stdin_opt,
        allow_posix_read_password,
    )? {
        RunOutcome::Value(result) => {
            if result != Data::Unit {
                println!("{}", result);
            }
            Ok(0)
        }
        RunOutcome::Exit(code) => Ok(code),
    }
}

#[cfg(test)]
pub fn run_with_writer(opts: RunOpts, writer: &mut dyn io::Write) -> Result<Data, String> {
    let mut stderr = Vec::new();
    match run_with_streams(opts, writer, &mut stderr, None)? {
        RunOutcome::Value(val) => Ok(val),
        RunOutcome::Exit(0) => Ok(Data::Unit),
        RunOutcome::Exit(code) => Err(format!("Process exited with status {}", code)),
    }
}

#[cfg(test)]
pub fn run_with_streams<'a>(
    opts: RunOpts,
    writer: &'a mut dyn io::Write,
    err_writer: &'a mut dyn io::Write,
    stdin_reader: Option<&'a mut dyn io::BufRead>,
) -> Result<RunOutcome, String> {
    run_with_streams_inner(opts, writer, err_writer, stdin_reader, false)
}

fn run_with_streams_inner<'a>(
    opts: RunOpts,
    writer: &'a mut dyn io::Write,
    err_writer: &'a mut dyn io::Write,
    stdin_reader: Option<&'a mut dyn io::BufRead>,
    allow_posix_read_password: bool,
) -> Result<RunOutcome, String> {
    if opts.forbid_root {
        enforce_forbid_root(current_os_all_uids().map_err(|e| e.to_string()))?;
    }

    if opts.sandbox {
        for (conflict, flag) in [
            (opts.allow_shell, "--allow-shell"),
            (!opts.allow_exec.is_empty(), "--allow-exec"),
            (
                !opts.allow_exec_interactive.is_empty(),
                "--allow-exec-interactive",
            ),
            (!opts.allow_exec_env.is_empty(), "--allow-exec-env"),
            (
                !opts.allow_exec_env_override.is_empty(),
                "--allow-exec-env-override",
            ),
            (!opts.rw_dirs.is_empty(), "--rw-dir"),
            (opts.allow_mktemp.is_some(), "--allow-mktemp"),
            (!opts.allow_tcp.is_empty(), "--allow-tcp"),
            (!opts.allow_env.is_empty(), "--allow-env"),
            (opts.allow_term, "--allow-term"),
            (opts.allow_csprng, "--allow-csprng"),
            (opts.allow_uid, "--allow-uid"),
            (opts.allow_pid, "--allow-pid"),
            (opts.allow_cwd, "--allow-cwd"),
            (opts.allow_which, "--allow-which"),
            (opts.allow_clock, "--allow-clock"),
            (opts.allow_par, "--allow-par"),
            (opts.max_par_threads.is_some(), "--max-par-threads"),
            (opts.exec_timeout_ms.is_some(), "--exec-timeout-ms"),
            (opts.cache_dir.is_some(), "--cache-dir"),
        ] {
            if conflict {
                return Err(format!(
                    "Cannot combine `--sandbox` with `{}` on `kk run`",
                    flag
                ));
            }
        }
    }

    if opts.no_cache && opts.cache_dir.is_some() {
        return Err("Cannot combine `--cache-dir` with `--no-cache` on `kk run`".to_string());
    }
    if !opts.sandbox && !opts.no_cache {
        crate::cache::resolve_explicit_key_base(opts.cache_dir.as_deref(), true)?;
    }

    for prog in &opts.allow_exec {
        validate_cli_exec_program(prog)?;
    }
    for prog in &opts.allow_exec_interactive {
        validate_cli_exec_program(prog)?;
    }
    for key in &opts.allow_exec_env {
        validate_exec_env_key(key)?;
    }
    for key in &opts.allow_exec_env_override {
        validate_exec_env_key(key)?;
    }
    for key in &opts.allow_env {
        validate_env_key(key)?;
    }

    let max_io_bytes = match opts.max_io_bytes {
        Some(bytes) => {
            if bytes == 0 || bytes > MAX_CLI_IO_BYTES {
                return Err(format!(
                    "`--max-io-bytes` must be between 1 and {} bytes",
                    MAX_CLI_IO_BYTES
                ));
            }
            if opts.sandbox {
                bytes.min(SANDBOX_MAX_READ_BYTES)
            } else {
                bytes
            }
        }
        None => SANDBOX_MAX_READ_BYTES,
    };

    let mut host = if opts.sandbox {
        Host::sandbox(CLI_SANDBOX_STEPS).with_macros(false)
    } else {
        Host::new()
    };
    if let Some(budget) = opts.step_budget {
        let effective = if opts.sandbox {
            budget.min(CLI_SANDBOX_STEPS)
        } else {
            budget
        };
        host = host.with_step_budget(effective);
    }
    if let Some(mem) = opts.memory_budget {
        let effective = if opts.sandbox {
            mem.min(SANDBOX_MEMORY_BUDGET)
        } else {
            mem
        };
        host = host.with_memory_budget(effective);
    }
    if let Some(frames) = opts.max_frames {
        let effective = if opts.sandbox {
            frames.min(SANDBOX_MAX_FRAMES)
        } else {
            frames
        };
        host = host.with_max_frames(effective);
    }
    host = host
        .with_stdout(writer)
        .with_stderr(err_writer)
        .with_real_tty()
        .with_exit()
        .with_args(opts.script_args.iter().cloned());

    if let Some(reader) = stdin_reader {
        host = host.with_stdin_max_bytes(reader, max_io_bytes);
        if allow_posix_read_password && !opts.sandbox {
            host = host.with_posix_read_password_max_bytes(
                max_io_bytes.min(CLI_MAX_PASSWORD_BYTES),
            );
        }
    }
    if opts.allow_term {
        host = host.with_posix_term();
    }
    if !opts.allow_env.is_empty() {
        let mut env_map = BTreeMap::new();
        for key in &opts.allow_env {
            if let Ok(val) = std::env::var(key) {
                env_map.insert(key.clone(), val);
            }
        }
        host = host.with_env_map(env_map);
    }
    if opts.allow_clock {
        host = host.with_clock().with_clock_sleep();
    }
    if opts.allow_pid {
        host = host.with_os_pid();
    }
    if opts.allow_cwd {
        host = host.with_os_cwd();
    }
    if opts.allow_which {
        host = host.with_os_which();
    }
    if let Some(threads) = opts.max_par_threads {
        host = host.with_max_parallel_threads(threads);
    }
    if opts.allow_par {
        host = host.with_par();
    }

    // Validate and register jailed read-only and read-write `Dir-Cap` capabilities
    // for typed lookup via `std.os.dir-cap` (`effect Dir-Lookup`).
    let mut bound_names: BTreeSet<String> = BTreeSet::new();
    let mut allowed_cwd_roots: Vec<PathBuf> = Vec::new();
    for (opt_name, dir_path) in &opts.ro_dirs {
        let canon_dir = validate_cli_dir("--ro-dir", dir_path)?;
        let binding = opt_name.clone().unwrap_or_else(|| "ro-dir".to_string());
        if !bound_names.insert(binding.clone()) {
            return Err(format!(
                "Duplicate directory capability name `{}` (use `--ro-dir NAME=PATH` for distinct bindings)",
                binding
            ));
        }
        allowed_cwd_roots.push(canon_dir.clone());
        host = host.with_ro_dir_max_bytes(binding, &canon_dir, max_io_bytes);
    }
    for (opt_name, dir_path) in &opts.rw_dirs {
        let canon_dir = validate_cli_dir("--rw-dir", dir_path)?;
        let binding = opt_name.clone().unwrap_or_else(|| "rw-dir".to_string());
        if !bound_names.insert(binding.clone()) {
            return Err(format!(
                "Duplicate directory capability name `{}` (use `--rw-dir NAME=PATH` for distinct bindings)",
                binding
            ));
        }
        allowed_cwd_roots.push(canon_dir.clone());
        host = host.with_rw_dir_max_bytes(binding, &canon_dir, max_io_bytes, max_io_bytes);
    }

    if opts.allow_csprng {
        host = host.with_csprng();
    }
    if opts.allow_uid {
        host = host.with_os_uid();
    }
    if opts.max_io_bytes.is_some() {
        host = host.with_max_hash_bytes(max_io_bytes);
    }
    if let Some(ref mktemp_base) = opts.allow_mktemp {
        let canon_mktemp = validate_cli_dir("--allow-mktemp", mktemp_base)?;
        let canon_mktemp = validate_temp_base_dir(&canon_mktemp).map_err(|err| {
            format!(
                "Invalid directory '{}' for `--allow-mktemp`: {}",
                mktemp_base.display(),
                err
            )
        })?;
        host = host.with_mktemp_dir_max_bytes(&canon_mktemp, max_io_bytes);
    }

    // Configure subprocess policy (default-deny; `--allow-exec` allows only
    // shell-free allowlisted programs, confining cwd to granted dir capability
    // roots when present or forbidding explicit cwd overrides otherwise).
    host = host.with_exec_max_output_bytes(max_io_bytes);
    if let Some(ms) = opts.exec_timeout_ms {
        host = host.with_exec_timeout(std::time::Duration::from_millis(ms));
    }
    if !opts.allow_exec_env.is_empty() {
        host = host.with_exec_env_allowlist(opts.allow_exec_env.iter().cloned());
    }
    if !opts.allow_exec_env_override.is_empty() {
        host = host.with_exec_guest_env_allowlist(&opts.allow_exec_env_override);
    }
    const EXEC_DISABLED_MSG: &str =
        "Subprocess effect `Exec` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)";
    const EXEC_PROC_DISABLED_MSG: &str =
        "Subprocess effect `Exec-Proc` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` or `--allow-shell`)";
    const EXEC_INTERACTIVE_DISABLED_MSG: &str =
        "Subprocess effect `Exec-Interactive` is disabled by default in `kk run` (re-run with `--allow-exec-interactive=PROG` or `--allow-shell`)";
    const EXEC_SHELL_DISABLED_MSG: &str =
        "Subprocess effect `Exec-Shell` is disabled by default in `kk run` (re-run with `--allow-exec=PROG` for shell-free execution or `--allow-shell` for shell execution)";

    if opts.allow_shell {
        host = host.with_shell();
    } else if !opts.allow_exec.is_empty() || !opts.allow_exec_interactive.is_empty() {
        if allowed_cwd_roots.is_empty() {
            host = host.forbid_exec_explicit_cwd();
        } else {
            host = host.with_exec_cwd_roots(allowed_cwd_roots);
        }
        if !opts.allow_exec.is_empty() {
            host = host.with_exec_proc_allowlist(opts.allow_exec.iter().cloned());
        } else {
            host = host
                .forbid_exec_with_message(EXEC_DISABLED_MSG)
                .forbid_exec_proc_with_message(EXEC_PROC_DISABLED_MSG);
        }
        if !opts.allow_exec_interactive.is_empty() {
            host = host.with_exec_interactive_allowlist(opts.allow_exec_interactive.iter().cloned());
        } else {
            host = host.forbid_exec_interactive_with_message(EXEC_INTERACTIVE_DISABLED_MSG);
        }
        if opts.forbid_shell {
            host = host.forbid_shell();
        } else {
            host = host.forbid_shell_with_message(EXEC_SHELL_DISABLED_MSG);
        }
    } else if opts.forbid_shell {
        host = host
            .forbid_shell()
            .forbid_exec_with_message(EXEC_DISABLED_MSG)
            .forbid_exec_proc_with_message(EXEC_PROC_DISABLED_MSG)
            .forbid_exec_interactive_with_message(EXEC_INTERACTIVE_DISABLED_MSG);
    } else {
        host = host
            .forbid_shell_with_message(EXEC_SHELL_DISABLED_MSG)
            .forbid_exec_with_message(EXEC_DISABLED_MSG)
            .forbid_exec_proc_with_message(EXEC_PROC_DISABLED_MSG)
            .forbid_exec_interactive_with_message(EXEC_INTERACTIVE_DISABLED_MSG);
    }

    if opts.forbid_net {
        host = host.forbid_net();
    } else if !opts.allow_tcp.is_empty() {
        host = host.with_tcp_host_port_allowlist(opts.allow_tcp.iter().cloned());
    }

    let key_base_policy = if opts.sandbox || opts.no_cache {
        KeyBasePolicy::BestEffortEnv
    } else {
        KeyBasePolicy::Strict
    };
    let is_file = crate::manifest::classify_cli_target_path(&opts.path)?;
    let allow_fetch = !opts.sandbox && !opts.forbid_net && !opts.offline;
    let eval_res = if is_file {
        if opts.package.is_some() || opts.bin.is_some() || opts.example.is_some() {
            return Err(
                "`-p` / `--bin` / `--example` can only be used when running an Umibudo package or workspace"
                    .to_string(),
            );
        }
        let is_kkb_ext = opts
            .path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("kkb"));
        let raw = crate::manifest::read_regular_nofollow_bounded(
            &opts.path,
            kikkoscript::common::bytecode::MAX_BYTECODE_BYTES,
        )?;
        let has_magic =
            raw.len() >= 4 && kikkoscript::common::bytecode::has_bytecode_magic(&raw[..4]);
        if is_kkb_ext || has_magic {
            let bc = if opts.sandbox {
                kikkoscript::HostBytecode::from_bytes_untrusted(&raw)
                    .map_err(|e| e.to_string())?
            } else {
                kikkoscript::HostBytecode::from_bytes(&raw).map_err(|e| e.to_string())?
            };
            host.run_bytecode(bc)
        } else {
            let contents = String::from_utf8(raw).map_err(|_| {
                format!(
                    "Source file '{}' is not valid UTF-8",
                    opts.path.display()
                )
            })?;
            let display_path = opts.path.display().to_string();
            let source = kikkoscript::common::Source::named(&contents, &display_path);
            if let Some(pkg_ctx) = crate::doc::discover_single_file_package_context(
                &opts.path,
                &source,
                None,
                None,
                "kk run",
                allow_fetch,
                opts.locked,
                false,
                opts.cache_dir.as_deref(),
                key_base_policy,
                opts.sandbox,
            )? {
                host = host.with_edition(pkg_ctx.edition);
                if !pkg_ctx.siblings.is_empty() {
                    let cache = if opts.sandbox {
                        None
                    } else {
                        crate::cache::resolve_persistent_cache(
                            opts.cache_dir.as_deref(),
                            opts.no_cache,
                            &pkg_ctx.ws_ctx.lock_root,
                        )?
                    };
                    let module = Module::from_parts(source, pkg_ctx.siblings);
                    run_module_with_optional_cache(
                        &mut host,
                        &module,
                        pkg_ctx.edition,
                        &opts,
                        cache.as_ref(),
                    )
                } else {
                    host.eval_source(source)
                }
            } else {
                host.eval_source(source)
            }
        }
    } else {
        let ws_ctx = WorkspaceContext::discover(&opts.path)?;
        let member = ws_ctx.select_single_package(opts.package.as_deref(), "kk run")?;
        let target = select_run_target(
            &member.root,
            &member.manifest,
            opts.bin.as_deref(),
            opts.example.as_deref(),
        )?;
        let edition = match member.manifest.pkg()?.edition.as_deref() {
            Some(ed) => Edition::parse(ed).map_err(|e| e.to_string())?,
            None => Edition::default(),
        };
        host = host.with_edition(edition);
        let cache = if opts.sandbox {
            None
        } else {
            crate::cache::resolve_persistent_cache(
                opts.cache_dir.as_deref(),
                opts.no_cache,
                &ws_ctx.lock_root,
            )?
        };
        let resolve_opts = ResolveOptions {
            lock_root: ws_ctx.lock_root.clone(),
            allow_fetch,
            locked: opts.locked,
            verify_lock_if_present: true,
            include_dev: target.kind == TargetKind::Example,
            cache_dir: opts.cache_dir.clone(),
            key_base_policy,
        };
        let module = deps::load_target_module(&ws_ctx, &member, Some(&target), &resolve_opts)?;
        run_module_with_optional_cache(&mut host, &module, edition, &opts, cache.as_ref())
    };

    match eval_res {
        Ok(val) => Ok(RunOutcome::Value(val)),
        Err(HostError::Exit(code)) => Ok(RunOutcome::Exit(code)),
        Err(e) => Err(e.to_string()),
    }
}

fn run_module_with_optional_cache(
    host: &mut Host<'_>,
    module: &Module,
    edition: Edition,
    opts: &RunOpts,
    cache: Option<&PersistentCache>,
) -> Result<Data, HostError> {
    if let Some(cache) = cache {
        // Key persistent bytecode cache by module tree, edition, macro policy,
        // registered effect handlers, and explicit forbid flags (directory
        // capabilities are acquired dynamically via `Dir-Lookup` so the same
        // `.kkb` works across `--ro-dir`/`--rw-dir` bindings).
        let mut fp = String::from("run:");
        if opts.forbid_shell {
            fp.push_str("forbid_shell;");
        }
        if opts.forbid_net {
            fp.push_str("forbid_net;");
        }
        for eff in host.registered_effect_names() {
            fp.push_str("eff=");
            fp.push_str(&eff);
            fp.push(';');
        }
        let key = PersistentCache::compute_module_tree_key(module, edition, true, fp.as_bytes());
        if let Some(cached_bc) = cache.load_bytecode(key, false) {
            return host.run_bytecode(cached_bc);
        }
        let mut mod_cache = ModuleCache::new();
        match host.compile_module_bytecode_with_cache(module, &mut mod_cache) {
            Ok(bc) => {
                let _ = cache.store_bytecode(key, &bc);
                host.run_bytecode(bc)
            }
            Err(err) => Err(err),
        }
    } else {
        let mut mod_cache = ModuleCache::new();
        match host.compile_module_bytecode_with_cache(module, &mut mod_cache) {
            Ok(bc) => host.run_bytecode(bc),
            Err(err) => Err(err),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        path::{Path, PathBuf},
        sync::atomic::{AtomicUsize, Ordering},
    };

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "kk_cli_run_{}_{}_{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn find_program(names: &[&str]) -> Option<String> {
        for candidate in names {
            if Path::new(candidate).exists() {
                return Some((*candidate).to_string());
            }
        }
        if let Ok(path_var) = std::env::var("PATH") {
            for dir in std::env::split_paths(&path_var) {
                for candidate in names {
                    let p = dir.join(candidate);
                    if p.is_file() {
                        return Some(p.to_string_lossy().into_owned());
                    }
                }
            }
        }
        None
    }

    #[cfg(unix)]
    #[test]
    fn cli_run_enforces_confinement_flags_end_to_end() {
        let cat_bin = find_program(&["cat", "/bin/cat", "/usr/bin/cat"]).expect("cat binary");
        let base = temp_dir("confinement");
        let repo = base.join("repo");
        let out = base.join("out");
        let tmp_base = base.join("tmp");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(&out).unwrap();
        fs::create_dir_all(&tmp_base).unwrap();
        fs::write(repo.join("input.bin"), [0xffu8, 0x00, 0x42]).unwrap();

        let script_path = base.join("kikko-plan.kk");
        fs::write(
            &script_path,
            format!(
                r#"
use std.os.{{
    uid, dir-cap, dir-caps, dir-path, dir-read-bytes, csprng-bytes,
    exec-proc, default-write-opts, dir-write-bytes-opts, mktemp-dir, dir-lstat, default-proc
}}

uid-ok = match (uid ()) do
    Ok u -> u.uid >= 0
    Err _ -> false
end
caps-ok = dir-caps () == ["out", "repo"]
repo = ok-unwrap (dir-cap "repo")
out = ok-unwrap (dir-cap "out")
repo-dir = ok-unwrap (dir-path repo)
raw = match (dir-read-bytes repo "input.bin") do
    Ok b -> b
    Err _ -> bytes-empty ()
end
rand = match (csprng-bytes 4) do
    Ok b -> bytes-to-hex b
    Err _ -> ""
end
cat-hash = match (exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat}"], cwd = Some (Cwd-Path repo-dir), stdin = Stdin-Bytes raw }})) do
    Ok p -> sha256-hex p.stdout
    Err _ -> ""
end
wrote = match (dir-write-bytes-opts (Write-Opts {{ ..default-write-opts, mode = Some 420 }}) out "digest.txt" (bytes-from-str cat-hash)) do
    Ok () -> true
    Err _ -> false
end
staged = match (mktemp-dir "stage") do
    Ok s -> match (dir-lstat s.dir ".") do
        Ok st -> st.mode == 448
        Err _ -> false
    end
    Err _ -> false
end
(uid-ok and caps-ok, str-len rand, wrote and staged, cat-hash == sha256-hex raw)
"#,
                cat = cat_bin
            ),
        )
        .unwrap();

        let opts = RunOpts {
            path: script_path.clone(),
            sandbox: false,
            allow_shell: false,
            forbid_root: true,
            forbid_shell: true,
            forbid_net: true,
            allow_exec: vec![cat_bin.clone()],
            ro_dirs: vec![(Some("repo".to_string()), repo.clone())],
            rw_dirs: vec![(Some("out".to_string()), out.clone())],
            allow_csprng: true,
            allow_uid: true,
            allow_mktemp: Some(tmp_base.clone()),
            ..RunOpts::default()
        };

        let mut sink = Vec::new();
        let res = run_with_writer(opts, &mut sink).expect("confined run succeeds");
        assert_eq!(
            res,
            Data::tuple(vec![
                Data::Boolean(true),
                Data::Integer(8),
                Data::Boolean(true),
                Data::Boolean(true),
            ])
        );
        assert!(out.join("digest.txt").is_file());

        // `--allow-exec` without `--ro-dir`/`--rw-dir` permits ambient `cwd = None`
        // while still forbidding explicit `cwd = Some (Cwd-Path "/")` via `forbid_exec_explicit_cwd`.
        let ambient_script = base.join("ambient_exec.kk");
        fs::write(
            &ambient_script,
            format!(
                r#"
use std.os.{{ exec-proc, default-proc }}
raw = bytes-from-str "ok"
ambient-ok = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat}"], stdin = Stdin-Bytes raw }}) do
    | Ok p -> p.exit-code == 0 and bytes-to-str p.stdout == Ok "ok"
    | Err _ -> false
end
explicit-denied = match exec-proc (Proc-Req {{ ..default-proc, argv = ["{cat}"], cwd = Some (Cwd-Path "/"), stdin = Stdin-Bytes raw }}) do
    | Err (Proc-Denied _) -> true
    | _ -> false
end
(ambient-ok, explicit-denied)
"#,
                cat = cat_bin
            ),
        )
        .unwrap();
        let ambient_res = run_with_writer(
            RunOpts {
                path: ambient_script,
                forbid_shell: true,
                allow_exec: vec![cat_bin.clone()],
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect("ambient exec without dir roots must succeed");
        assert_eq!(
            ambient_res,
            Data::tuple(vec![Data::Boolean(true), Data::Boolean(true)])
        );

        // `--max-io-bytes` enforces byte cap across dir reads, mktemp writes, stdin, and exec output.
        let io_cap_script = base.join("io_cap.kk");
        fs::write(repo.join("big.bin"), b"0123456789abcdef").unwrap();
        fs::write(
            &io_cap_script,
            format!(
                r#"
use std.io.{{ read-stdin-bytes }}
use std.os.{{ dir-cap, dir-path, dir-read-bytes, dir-write-bytes, mktemp-dir, exec-proc, default-proc }}

repo = ok-unwrap (dir-cap "repo")
repo-dir = ok-unwrap (dir-path repo)
dir-capped = is-err (dir-read-bytes repo "big.bin")
mk-capped = match mktemp-dir "cap" do
    | Ok s -> is-err (dir-write-bytes s.dir "big.bin" (bytes-from-str "0123456789abcdef"))
    | Err _ -> false
end
exec-capped = match exec-proc (Proc-Req {{
    ..default-proc,
    argv = ["{cat}"],
    cwd = Some (Cwd-Path repo-dir),
    stdin = Stdin-Bytes (bytes-from-str "0123456789abcdef"),
}}) do
    | Err (Proc-Output-Limit _) -> true
    | _ -> false
end
stdin-ok = match read-stdin-bytes () do
    | Ok b -> bytes-len b == 4
    | Err _ -> false
end
(dir-capped, mk-capped, exec-capped, stdin-ok)
"#,
                cat = cat_bin
            ),
        )
        .unwrap();
        let mut io_out = Vec::new();
        let mut io_err = Vec::new();
        let mut small_in = io::Cursor::new(b"1234".to_vec());
        let cap_outcome = run_with_streams(
            RunOpts {
                path: io_cap_script,
                allow_stdin: true,
                allow_exec: vec![cat_bin.clone()],
                ro_dirs: vec![(Some("repo".to_string()), repo.clone())],
                allow_mktemp: Some(tmp_base.clone()),
                max_io_bytes: Some(8),
                ..RunOpts::default()
            },
            &mut io_out,
            &mut io_err,
            Some(&mut small_in),
        )
        .expect("max-io-bytes probe must run");
        assert_eq!(
            cap_outcome,
            RunOutcome::Value(Data::tuple(vec![
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
                Data::Boolean(true),
            ]))
        );

        // Exec-Shell must fail closed when `--forbid-shell` / `--allow-exec` is active.
        let shell_script = base.join("try-shell.kk");
        fs::write(&shell_script, "use std.os.{ exec-shell }\nexec-shell \"echo nope\"\n").unwrap();
        let err = run_with_writer(
            RunOpts {
                path: shell_script,
                forbid_shell: true,
                allow_exec: vec![cat_bin],
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("Exec-Shell must be forbidden");
        assert!(
            err.contains("Exec-Shell is explicitly forbidden"),
            "unexpected error: {}",
            err
        );

        // Network must fail closed when `--forbid-net` is active.
        let net_script = base.join("try-net.kk");
        fs::write(
            &net_script,
            "use std.net.{ tcp-open }\ntcp-open \"127.0.0.1\" 80",
        )
        .unwrap();
        let net_err = run_with_writer(
            RunOpts {
                path: net_script,
                forbid_net: true,
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("Tcp-Open must be forbidden");
        assert!(
            net_err.contains("Network access (Tcp-Open) is explicitly forbidden"),
            "unexpected error: {}",
            net_err
        );

        // Duplicate unnamed `--ro-dir` must be rejected clearly.
        let dup_err = run_with_writer(
            RunOpts {
                path: script_path,
                ro_dirs: vec![(None, repo.clone()), (None, out.clone())],
                ..RunOpts::default()
            },
            &mut sink,
        )
        .expect_err("duplicate unnamed ro-dir must fail");
        assert!(dup_err.contains("Duplicate directory capability name"));

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn forbid_root_rejects_uid0_euid0_suid0_fsuid0_and_uid_lookup_errors() {
        assert!(enforce_forbid_root(Ok([0, 0, 0, 0])).is_err());
        assert!(enforce_forbid_root(Ok([0, 1000, 1000, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 0, 1000, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 0, 1000])).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 1000, 0])).is_err());
        assert!(enforce_forbid_root(Err("procfs unavailable".to_string())).is_err());
        assert!(enforce_forbid_root(Ok([1000, 1000, 1000, 1000])).is_ok());
    }

    #[cfg(unix)]
    #[test]
    fn cli_run_supports_wave6_flags_args_exit_code_and_symlink_dir_rejection() {
        use std::os::unix::fs::symlink;

        let base = temp_dir("wave6");
        let real_dir = base.join("real");
        let nested_dir = real_dir.join("sub");
        fs::create_dir_all(&nested_dir).unwrap();
        let sym_dir = base.join("sym");
        symlink(&real_dir, &sym_dir).unwrap();
        let reg_file = real_dir.join("file.txt");
        fs::write(&reg_file, "x").unwrap();

        // Direct leaf symlink (with or without trailing slash), `..` traversal,
        // empty/NUL paths, and non-directories must be rejected by `validate_cli_dir`.
        assert!(validate_cli_dir("--ro-dir", &sym_dir).is_err());
        assert!(validate_cli_dir("--ro-dir", Path::new(&format!("{}/", sym_dir.display()))).is_err());
        assert!(validate_cli_dir("--ro-dir", &nested_dir.join("..")).is_err());
        assert!(validate_cli_dir("--ro-dir", Path::new("")).is_err());
        assert!(validate_cli_dir("--ro-dir", Path::new("/tmp\0bad")).is_err());
        assert!(validate_cli_dir("--ro-dir", &reg_file).is_err());
        // Legitimate OS/mount ancestor symlinks above a real leaf directory are
        // tolerated on absolute paths and canonicalized once so `JailedDirCap`
        // pins the canonical root.
        let expected_canon = fs::canonicalize(&nested_dir).unwrap();
        assert_eq!(
            validate_cli_dir("--ro-dir", &sym_dir.join("sub")).unwrap(),
            expected_canon
        );
        assert_eq!(
            validate_cli_dir("--ro-dir", &nested_dir).unwrap(),
            expected_canon
        );
        // Relative intermediate symlinks MUST be rejected while relative paths
        // rooted under an OS/mount symlink ancestor above CWD succeed cleanly.
        assert!(
            validate_cli_dir_with_cwd("--ro-dir", Path::new("sym/sub"), Some(&base)).is_err(),
            "relative intermediate symlink must be rejected"
        );
        assert!(
            validate_cli_dir_with_cwd("--ro-dir", Path::new("sym"), Some(&base)).is_err(),
            "relative leaf symlink must be rejected"
        );
        assert_eq!(
            validate_cli_dir_with_cwd("--ro-dir", Path::new("real/sub"), Some(&base)).unwrap(),
            expected_canon
        );
        let sym_mount = base.join("sym_mount");
        symlink(&real_dir, &sym_mount).unwrap();
        assert_eq!(
            validate_cli_dir_with_cwd("--ro-dir", Path::new("sub"), Some(&sym_mount)).unwrap(),
            expected_canon
        );

        // End-to-end test of script args, allow-clock, allow-pid, allow-cwd, allow-which,
        // allow-stdin, stderr, and clean `Exit(42)` propagation with `defer` cleanup.
        let script = base.join("cli_app.kk");
        fs::write(
            &script,
            r#"#!/usr/bin/env kk run
use std.io.{ println, eprintln, read-line, exit }
use std.os.{ args, pid, cwd, which, clock-now }

defer (eprintln "cleanup-ran")
line = option-or "" (read-line ())
a = args ()
ok = pid () > 0 and is-ok (cwd ()) and is-some (which "sh") and clock-now () > 1700000000000
println "${line}:${str-join "," a}:${ok}"
exit 42
"#,
        )
        .unwrap();

        let opts = RunOpts {
            path: script,
            allow_clock: true,
            allow_pid: true,
            allow_cwd: true,
            allow_which: true,
            allow_stdin: true,
            step_budget: Some(1_000_000),
            script_args: vec!["--mode".to_string(), "fast".to_string()],
            ..RunOpts::default()
        };
        let mut out = Vec::new();
        let mut err_out = Vec::new();
        let mut input = io::Cursor::new(b"hello-stdin\n".to_vec());
        let outcome = run_with_streams(opts, &mut out, &mut err_out, Some(&mut input))
            .expect("script must exit cleanly with status 42");
        assert_eq!(outcome, RunOutcome::Exit(42));
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "hello-stdin:--mode,fast:true\n"
        );
        assert_eq!(String::from_utf8(err_out).unwrap(), "cleanup-ran\n");

        // `run_with_streams` rejects combining `--sandbox` with `--cache-dir`.
        let sb_cache_err = run_with_streams(
            RunOpts {
                path: base.join("cli_app.kk"),
                sandbox: true,
                cache_dir: Some(base.clone()),
                ..RunOpts::default()
            },
            &mut Vec::new(),
            &mut Vec::new(),
            None,
        )
        .expect_err("run_with_streams must reject --sandbox with --cache-dir");
        assert!(
            sb_cache_err.contains("Cannot combine `--sandbox` with `--cache-dir`"),
            "unexpected error: {}",
            sb_cache_err
        );

        let _ = fs::remove_dir_all(&base);
    }
}
