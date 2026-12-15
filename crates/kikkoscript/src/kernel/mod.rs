//! Core algebraic effects and reusable host handlers for KikkoScript.

use alloc::{collections::BTreeMap, string::String, vec::Vec};
#[cfg(feature = "std")]
use alloc::format;
#[cfg(feature = "std")]
use std::io;

use kikkoscript_derive::{Effect, Inject};

use crate::common::data::{Bytes, Data, UserDataHandle};
#[cfg(feature = "std")]
use crate::common::effect::Effect as RaisedEffect;

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Write(pub Data);

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Show(pub Data);

#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Choice {
    pub cond: bool,
    pub then: Data,
    pub other: Data,
}

/// Structured logging host capability (`effect Log`; accepts either
/// `Log { level: "info", message: "..." }` or `Log ("info", "...")`).
#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Log {
    pub level: String,
    pub message: String,
}

/// Sandboxed environment lookup host capability (`effect Read-Env`).
/// Hosts explicitly decide which keys (if any) are visible; the VM itself
/// never reads ambient process environment variables.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-Env")]
pub struct ReadEnv(pub String);

/// Sandboxed file read host capability (`effect Read-File`).
/// Hosts explicitly enforce path allowlists / root jails; the VM itself has
/// zero direct filesystem access.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-File")]
pub struct ReadFile(pub String);

/// Deterministic, non-cryptographic seedable PRNG host capability (`effect Random`;
/// invoked as `Random ()` -> `Int`). Configured via `Host::with_seed` (SplitMix64;
/// never use for secrets, tokens, or nonces).
#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Random(pub ());

/// Capability-gated wall-clock epoch time effect (`effect Clock-Now`; invoked as
/// `Clock-Now ()` -> `Int` milliseconds since Unix epoch). Configured via
/// `Host::with_clock` or deterministic `Host::with_fixed_clock`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Clock-Now")]
pub struct ClockNow(pub ());

/// Capability-gated monotonic elapsed clock effect (`effect Clock-Monotonic`;
/// invoked as `Clock-Monotonic ()` -> `Int` monotonic milliseconds since host
/// clock initialization). Configured via `Host::with_clock` or
/// `Host::with_fixed_clock`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Clock-Monotonic")]
pub struct ClockMonotonic(pub ());

/// Capability-gated non-blocking TCP connect effect (`effect Tcp-Open`).
/// Configured via `Host::with_tcp_allowlist`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Open")]
pub struct TcpOpen {
    pub host: String,
    pub port: i64,
}

/// Capability-gated non-blocking TCP write effect (`effect Tcp-Write`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Write")]
pub struct TcpWrite {
    pub handle: UserDataHandle,
    pub data: String,
}

/// Capability-gated non-blocking TCP read effect (`effect Tcp-Try-Read`).
/// Returns `Tcp-Would-Block ()`, `Tcp-Data String`, `Tcp-Eof ()`, or `Tcp-Err String`
/// so cooperative tasks inside `std.concurrency.scope` can `yield s` on `WouldBlock`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Try-Read")]
pub struct TcpTryRead {
    pub handle: UserDataHandle,
    pub max_bytes: i64,
}

/// Capability-gated TCP socket close effect (`effect Tcp-Close`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Tcp-Close")]
pub struct TcpClose(pub UserDataHandle);

/// Capability-gated shell command effect (`effect Exec-Shell`), targeted by
/// Raku-inspired `qx{...}` and `qqx{...}` syntax sugar.
/// Core KikkoScript stays `#![no_std]` and zero-ambient-capability; hosts
/// explicitly opt in via `Host::with_shell()` or mock via `handle`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Exec-Shell")]
pub struct ExecShell(pub String);

/// Capability-gated structured argv subprocess effect (`effect Exec`; takes
/// `[program, arg1, arg2, ...]`, bypassing `/bin/sh` completely).
#[derive(Effect, Debug, Clone, PartialEq)]
pub struct Exec(pub Vec<String>);

/// Structured shell-free subprocess invocation (`effect Exec-Proc`; bypasses
/// `/bin/sh -c` completely with explicit `argv`, optional `cwd`, raw `Bytes`
/// `stdin`, and explicit clean `env`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Exec-Proc")]
pub struct ExecProc {
    pub argv: Vec<String>,
    pub cwd: Option<String>,
    pub stdin: Bytes,
    pub env: Option<BTreeMap<String, String>>,
}

/// Captured structured output returned as `Ok Proc-Output` by `Exec-Proc`
/// (including non-zero exit codes so callers can inspect `exit-code` directly).
#[derive(Inject, Debug, Clone, PartialEq)]
pub struct ProcOutput {
    pub stdout: Bytes,
    pub stderr: Bytes,
    pub exit_code: i64,
}

/// Structured failure ADT returned as `Err Proc-Error` by `Exec-Proc`.
#[derive(Inject, Debug, Clone, PartialEq)]
pub enum ProcError {
    #[inject(name = "Proc-Denied")]
    Denied(String),
    #[inject(name = "Proc-Spawn-Failed")]
    SpawnFailed(String),
    #[inject(name = "Proc-Timeout")]
    Timeout(String),
    #[inject(name = "Proc-Output-Limit")]
    OutputLimit(String),
    #[inject(name = "Proc-Io-Error")]
    IoError(String),
}

/// Sandboxed raw binary file read capability (`effect Read-Bytes`; returns
/// `Result Bytes String` without rejecting non-UTF-8 files).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-Bytes")]
pub struct ReadBytes(pub String);

/// Exact POSIX filesystem entry kind returned by `Fs-Lstat` and `Dir-Lstat`
/// without following symlinks.
#[derive(Inject, Debug, Clone, PartialEq, Eq)]
pub enum FsEntryKind {
    #[inject(name = "Fs-File")]
    File,
    #[inject(name = "Fs-Dir")]
    Dir,
    #[inject(name = "Fs-Symlink")]
    Symlink,
    #[inject(name = "Fs-Fifo")]
    Fifo,
    #[inject(name = "Fs-Socket")]
    Socket,
    #[inject(name = "Fs-Char-Dev")]
    CharDev,
    #[inject(name = "Fs-Block-Dev")]
    BlockDev,
    #[inject(name = "Fs-Other")]
    Other,
}

/// Metadata record returned by `Fs-Lstat` and `Dir-Lstat` without following symlinks.
#[derive(Inject, Debug, Clone, PartialEq, Eq)]
pub struct FsStat {
    pub kind: FsEntryKind,
    pub mode: i64,
    pub size: i64,
}

/// Sandboxed `lstat` capability (`effect Fs-Lstat`; inspects entry type and
/// mode bits inside a jailed read root without following the final symlink).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Fs-Lstat")]
pub struct FsLstat(pub String);

/// Cryptographically secure OS random bytes capability (`effect Csprng-Bytes`;
/// `Int -> Result Bytes String`, strictly separate from SplitMix64 `Random`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Csprng-Bytes")]
pub struct CsprngBytes(pub i64);

/// Real and effective POSIX user IDs returned by `Os-Uid`.
#[derive(Inject, Debug, Clone, PartialEq, Eq)]
pub struct OsUidInfo {
    pub uid: i64,
    pub euid: i64,
}

/// Fork-free process user ID inspection capability (`effect Os-Uid`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Uid")]
pub struct OsUid(pub ());

/// Fork-free process umask inspection capability (`effect Os-Umask`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Umask")]
pub struct OsUmask(pub ());

/// Atomic `0o700` temporary directory creation capability (`effect Fs-Mktemp-Dir`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Fs-Mktemp-Dir")]
pub struct FsMktempDir(pub String);

/// Return payload of `Fs-Mktemp-Dir`: created absolute path paired with a
/// jailed read-write `Dir-Cap` handle.
#[derive(Inject, Debug, Clone, PartialEq)]
pub struct MktempDirResult {
    pub path: String,
    pub dir: UserDataHandle,
}

/// Jailed directory capability (`Dir-Cap`): read UTF-8 file inside `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Read-File")]
pub struct DirReadFile {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): read raw `Bytes` file inside `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Read-Bytes")]
pub struct DirReadBytes {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): atomically write `Bytes` inside writable `dir`
/// with optional explicit POSIX mode (`None` defaults to `0o600`; `Some m` accepts `0..=0o777`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Write-Bytes")]
pub struct DirWriteBytes {
    pub dir: UserDataHandle,
    pub path: String,
    pub data: Bytes,
    pub mode: Option<i64>,
}

/// Jailed directory capability (`Dir-Cap`): `lstat` entry inside `dir` without following symlinks.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Lstat")]
pub struct DirLstat {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): sorted directory listing inside `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-List")]
pub struct DirList {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): atomic-mode `mkdir` inside writable `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Mkdir")]
pub struct DirMkdir {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}

/// Jailed directory capability (`Dir-Cap`): `chmod` non-symlink entry inside writable `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Chmod")]
pub struct DirChmod {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}

/// Jailed directory capability (`Dir-Cap`): remove a single file, symlink, or empty dir inside writable `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Remove")]
pub struct DirRemove {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Capability-gated host-backed data-parallel map effect (`effect Par-Map`),
/// backing `std.par.{ par-map, par-filter, par-flat-map }`.
///
/// Sealed by default in `Host::sandbox` and `Host::new`; hosts opt in via
/// `Host::with_par()` (and optionally cap worker threads via
/// `Host::with_max_parallel_threads(n)`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Par-Map")]
pub struct ParMap(pub (Data, alloc::vec::Vec<Data>));

/// Maximum stdout/stderr bytes buffered from a subprocess before aborting
/// cleanly to prevent host OOM on runaway commands.
#[cfg(feature = "std")]
pub const MAX_EXEC_OUTPUT_BYTES: usize = 4 * 1024 * 1024;

/// Runs `cmd` with piped stdout/stderr drained concurrently (avoiding POSIX
/// pipe-buffer deadlocks when a child fills stderr before closing stdout) and
/// capped at `max_bytes` each so runaway subprocesses cannot exhaust host memory.
#[cfg(feature = "std")]
pub(crate) fn run_command_bounded(
    cmd: &mut std::process::Command,
    label: &str,
    max_bytes: usize,
) -> Result<String, String> {
    run_command_bounded_with_timeout(cmd, label, max_bytes, None)
}

/// Like [`run_command_bounded`], additionally enforcing an optional wall-clock
/// `timeout` (killing the child promptly if it exceeds the deadline).
#[cfg(feature = "std")]
pub(crate) fn run_command_bounded_with_timeout(
    cmd: &mut std::process::Command,
    label: &str,
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
) -> Result<String, String> {
    use std::io::Read;
    use std::process::Stdio;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, Instant};

    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd
        .spawn()
        .map_err(|err| format!("{} failed to spawn: {}", label, err))?;

    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let limit = max_bytes as u64;
    let truncated_flag = AtomicBool::new(false);
    let mut timed_out = false;
    let mut exit_status = None;

    // Drain stdout and stderr concurrently on dedicated scoped reader threads
    // while the calling thread supervises timeout and truncation kills.
    let (out_res, err_res) = std::thread::scope(|s| {
        let trunc_out = &truncated_flag;
        let out_handle = s.spawn(move || -> Result<(Vec<u8>, bool), io::Error> {
            let mut out_buf = Vec::new();
            let mut truncated = false;
            if let Some(p) = stdout_pipe {
                let mut take = p.take(limit.saturating_add(1));
                take.read_to_end(&mut out_buf)?;
                if out_buf.len() as u64 > limit {
                    truncated = true;
                    trunc_out.store(true, Ordering::Release);
                }
            }
            Ok((out_buf, truncated))
        });

        let trunc_err = &truncated_flag;
        let err_handle = s.spawn(move || -> Result<(Vec<u8>, bool), io::Error> {
            let mut err_buf = Vec::new();
            let mut truncated = false;
            if let Some(p) = stderr_pipe {
                let mut take = p.take(limit.saturating_add(1));
                take.read_to_end(&mut err_buf)?;
                if err_buf.len() as u64 > limit {
                    truncated = true;
                    trunc_err.store(true, Ordering::Release);
                }
            }
            Ok((err_buf, truncated))
        });

        if let Some(dur) = timeout {
            let deadline = Instant::now() + dur;
            loop {
                if truncated_flag.load(Ordering::Acquire) {
                    let _ = child.kill();
                    break;
                }
                match child.try_wait() {
                    Ok(Some(status)) => {
                        exit_status = Some(status);
                        break;
                    }
                    Ok(None) => {
                        let now = Instant::now();
                        if now >= deadline {
                            timed_out = true;
                            let _ = child.kill();
                            break;
                        }
                        let rem = deadline.saturating_duration_since(now);
                        std::thread::sleep(rem.min(Duration::from_millis(5)));
                    }
                    Err(_) => break,
                }
            }
        } else {
            // Even without a timeout, wait for exit or kill promptly on truncation.
            loop {
                if truncated_flag.load(Ordering::Acquire) {
                    let _ = child.kill();
                    break;
                }
                match child.try_wait() {
                    Ok(Some(status)) => {
                        exit_status = Some(status);
                        break;
                    }
                    Ok(None) => std::thread::sleep(Duration::from_millis(2)),
                    Err(_) => break,
                }
            }
        }

        let out_res = match out_handle.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other("stdout reader thread panicked")),
        };
        let err_res = match err_handle.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other("stderr reader thread panicked")),
        };
        (out_res, err_res)
    });

    if timed_out {
        let _ = child.wait();
        let ms = timeout.map(|d| d.as_millis()).unwrap_or(0);
        return Err(format!("{} timed out after {} ms", label, ms));
    }

    let (out_buf, out_trunc) =
        out_res.map_err(|e| format!("{} stdout read error: {}", label, e))?;
    let (err_buf, err_trunc) =
        err_res.map_err(|e| format!("{} stderr read error: {}", label, e))?;

    if out_trunc || err_trunc {
        let _ = child.kill();
        let _ = child.wait();
        return Err(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        ));
    }

    let status = match exit_status {
        Some(st) => st,
        None => child
            .wait()
            .map_err(|err| format!("{} wait error: {}", label, err))?,
    };
    if status.success() {
        Ok(String::from_utf8_lossy(&out_buf).into_owned())
    } else {
        let code = status.code().unwrap_or(-1);
        let stderr = String::from_utf8_lossy(&err_buf).into_owned();
        Err(format!(
            "{} exited with status {}: {}",
            label,
            code,
            stderr.trim()
        ))
    }
}

/// Runs a structured shell-free subprocess (`Exec-Proc`) with concurrent
/// deadlock-free `stdin` piping, bounded `stdout`/`stderr` raw byte capture,
/// and optional wall-clock timeout. Non-zero exit codes are returned in
/// `Ok(ProcOutput { stdout, stderr, exit_code })`.
#[cfg(feature = "std")]
pub(crate) fn run_proc_bounded_with_timeout(
    cmd: &mut std::process::Command,
    label: &str,
    stdin_bytes: &[u8],
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
) -> Result<ProcOutput, ProcError> {
    use std::io::{Read, Write};
    use std::process::Stdio;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::{Duration, Instant};

    cmd.stdin(if stdin_bytes.is_empty() {
        Stdio::null()
    } else {
        Stdio::piped()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());

    let mut child = cmd
        .spawn()
        .map_err(|err| ProcError::SpawnFailed(format!("{} failed to spawn: {}", label, err)))?;

    let stdin_pipe = child.stdin.take();
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let limit = max_bytes as u64;
    let truncated_flag = AtomicBool::new(false);
    let mut timed_out = false;
    let mut exit_status = None;

    let (in_res, out_res, err_res) = std::thread::scope(|s| {
        let in_handle = s.spawn(move || -> Result<(), io::Error> {
            if let Some(mut p) = stdin_pipe {
                match p.write_all(stdin_bytes) {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::BrokenPipe => {}
                    Err(e) => return Err(e),
                }
                let _ = p.flush();
                drop(p);
            }
            Ok(())
        });

        let trunc_out = &truncated_flag;
        let out_handle = s.spawn(move || -> Result<(Vec<u8>, bool), io::Error> {
            let mut out_buf = Vec::new();
            let mut truncated = false;
            if let Some(p) = stdout_pipe {
                let mut take = p.take(limit.saturating_add(1));
                take.read_to_end(&mut out_buf)?;
                if out_buf.len() as u64 > limit {
                    truncated = true;
                    trunc_out.store(true, Ordering::Release);
                }
            }
            Ok((out_buf, truncated))
        });

        let trunc_err = &truncated_flag;
        let err_handle = s.spawn(move || -> Result<(Vec<u8>, bool), io::Error> {
            let mut err_buf = Vec::new();
            let mut truncated = false;
            if let Some(p) = stderr_pipe {
                let mut take = p.take(limit.saturating_add(1));
                take.read_to_end(&mut err_buf)?;
                if err_buf.len() as u64 > limit {
                    truncated = true;
                    trunc_err.store(true, Ordering::Release);
                }
            }
            Ok((err_buf, truncated))
        });

        if let Some(dur) = timeout {
            let deadline = Instant::now() + dur;
            loop {
                if truncated_flag.load(Ordering::Acquire) {
                    let _ = child.kill();
                    break;
                }
                match child.try_wait() {
                    Ok(Some(status)) => {
                        exit_status = Some(status);
                        break;
                    }
                    Ok(None) => {
                        let now = Instant::now();
                        if now >= deadline {
                            timed_out = true;
                            let _ = child.kill();
                            break;
                        }
                        let rem = deadline.saturating_duration_since(now);
                        std::thread::sleep(rem.min(Duration::from_millis(5)));
                    }
                    Err(_) => break,
                }
            }
        } else {
            loop {
                if truncated_flag.load(Ordering::Acquire) {
                    let _ = child.kill();
                    break;
                }
                match child.try_wait() {
                    Ok(Some(status)) => {
                        exit_status = Some(status);
                        break;
                    }
                    Ok(None) => std::thread::sleep(Duration::from_millis(2)),
                    Err(_) => break,
                }
            }
        }

        let in_res = match in_handle.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other("stdin writer thread panicked")),
        };
        let out_res = match out_handle.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other("stdout reader thread panicked")),
        };
        let err_res = match err_handle.join() {
            Ok(r) => r,
            Err(_) => Err(io::Error::other("stderr reader thread panicked")),
        };
        (in_res, out_res, err_res)
    });

    if timed_out {
        let _ = child.wait();
        let ms = timeout.map(|d| d.as_millis()).unwrap_or(0);
        return Err(ProcError::Timeout(format!(
            "{} timed out after {} ms",
            label, ms
        )));
    }

    in_res.map_err(|e| ProcError::IoError(format!("{} stdin write error: {}", label, e)))?;
    let (out_buf, out_trunc) =
        out_res.map_err(|e| ProcError::IoError(format!("{} stdout read error: {}", label, e)))?;
    let (err_buf, err_trunc) =
        err_res.map_err(|e| ProcError::IoError(format!("{} stderr read error: {}", label, e)))?;

    if out_trunc || err_trunc {
        let _ = child.kill();
        let _ = child.wait();
        return Err(ProcError::OutputLimit(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        )));
    }

    let status = match exit_status {
        Some(st) => st,
        None => child
            .wait()
            .map_err(|err| ProcError::IoError(format!("{} wait error: {}", label, err)))?,
    };
    let exit_code = status.code().unwrap_or(-1) as i64;
    Ok(ProcOutput {
        stdout: Bytes(out_buf),
        stderr: Bytes(err_buf),
        exit_code,
    })
}

/// Handles `Exec-Shell` (via `/bin/sh -c`), `Exec` (direct argv, zero shell),
/// and `Exec-Proc` (backtick / structured shell-free subprocesses) when a `std`
/// host or CLI session explicitly grants subprocess capability.
#[cfg(feature = "std")]
pub fn handle_shell(effect: &mut RaisedEffect) -> Option<Result<Data, String>> {
    use crate::common::Inject as _;
    use std::process::Command;

    if let Some(ExecShell(cmd)) = effect.matches::<ExecShell>() {
        let mut c = Command::new("/bin/sh");
        c.arg("-c").arg(&cmd);
        return Some(
            run_command_bounded(&mut c, &format!("Exec-Shell `{}`", cmd), MAX_EXEC_OUTPUT_BYTES)
                .map(Data::string),
        );
    }

    if let Some(Exec(argv)) = effect.matches::<Exec>() {
        let Some((prog, args)) = argv.split_first() else {
            return Some(Err("Exec expects a non-empty argv list `[program, ...]`".to_string()));
        };
        let mut c = Command::new(prog);
        c.args(args);
        return Some(
            run_command_bounded(&mut c, &format!("Exec `{}`", prog), MAX_EXEC_OUTPUT_BYTES)
                .map(Data::string),
        );
    }

    if let Some(req) =
        effect.matches_builtin::<ExecProc>(crate::common::effect::EXEC_PROC_EFFECT_ID)
    {
        let res = match req.argv.split_first() {
            None => Err(ProcError::Denied(
                "Exec-Proc expects a non-empty argv list `[program, ...]`".to_string(),
            )),
            Some((prog, args)) => {
                if prog.is_empty() || prog.contains('\0') {
                    Err(ProcError::Denied(
                        "Exec-Proc program name cannot be empty or contain NUL".to_string(),
                    ))
                } else {
                    let mut c = Command::new(prog);
                    c.args(args);
                    if let Some(ref cwd) = req.cwd {
                        c.current_dir(cwd);
                    }
                    if let Some(ref env_map) = req.env {
                        c.env_clear();
                        for (k, v) in env_map {
                            c.env(k, v);
                        }
                    }
                    run_proc_bounded_with_timeout(
                        &mut c,
                        &format!("Exec-Proc `{}`", prog),
                        &req.stdin.0,
                        MAX_EXEC_OUTPUT_BYTES,
                        None,
                    )
                }
            }
        };
        return Some(Ok(Result::<ProcOutput, ProcError>::serialize(res)));
    }

    None
}

/// Handles the standard kernel effects (`Write`, `Show`, `Choice`), writing
/// `Write` payloads to `writer`. Returns `None` if `effect` is not one of the
/// standard kernel effects so a host can chain its own custom handlers.
#[cfg(feature = "std")]
pub fn handle_io(effect: &mut RaisedEffect, writer: &mut dyn io::Write) -> Option<Result<Data, String>> {
    if let Some(Write(data)) = effect.matches::<Write>() {
        return Some(match data.format_bounded(MAX_EXEC_OUTPUT_BYTES) {
            Ok(rendered) => writer
                .write_all(rendered.as_bytes())
                .map(|()| Data::Unit)
                .map_err(|e| format!("Write effect IO error: {}", e)),
            Err(()) => Err(format!(
                "Write effect output exceeded maximum limit of {} bytes",
                MAX_EXEC_OUTPUT_BYTES
            )),
        });
    }

    if let Some(Show(data)) = effect.matches::<Show>() {
        return Some(match data.format_bounded(MAX_EXEC_OUTPUT_BYTES) {
            Ok(rendered) => Ok(Data::string(rendered)),
            Err(()) => Err(format!(
                "Show effect output exceeded maximum limit of {} bytes",
                MAX_EXEC_OUTPUT_BYTES
            )),
        });
    }

    if let Some(Choice { cond, then, other }) = effect.matches::<Choice>() {
        return Some(Ok(if cond { then } else { other }));
    }

    if effect.is_warning() {
        return Some(Ok(Data::Unit));
    }

    None
}
