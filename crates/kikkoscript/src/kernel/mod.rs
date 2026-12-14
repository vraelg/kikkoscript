//! Core algebraic effects and reusable host handlers for KikkoScript.

use alloc::string::String;
#[cfg(feature = "std")]
use alloc::format;
#[cfg(feature = "std")]
use std::io;

use kikkoscript_derive::Effect;

use crate::common::data::{Data, UserDataHandle};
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
pub struct Exec(pub alloc::vec::Vec<String>);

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

/// Handles `Exec-Shell` (via `/bin/sh -c`) and `Exec` (direct argv, zero shell)
/// when a `std` host or CLI script explicitly grants subprocess capability.
#[cfg(feature = "std")]
pub fn handle_shell(effect: &mut RaisedEffect) -> Option<Result<Data, String>> {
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
