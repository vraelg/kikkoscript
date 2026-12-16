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

/// Capability-gated shell command effect (`effect Exec-Shell`), invoked
/// explicitly via `std.os.exec-shell` (shell-free backticks target `Exec-Proc`).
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
    pub timeout_ms: Option<i64>,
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
    pub uid: i64,
    pub gid: i64,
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

/// Jailed directory capability (`Dir-Cap`): returns the canonical root path string of `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Path-Query")]
pub struct DirPathQuery(pub UserDataHandle);

/// Jailed directory capability (`Dir-Cap`): recursively creates directories inside writable `dir`
/// with an atomic POSIX mode (`0..=0o777`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Mkdir-All")]
pub struct DirMkdirAll {
    pub dir: UserDataHandle,
    pub path: String,
    pub mode: i64,
}

/// Jailed directory capability (`Dir-Cap`): recursively removes an entry inside writable `dir`
/// without following symlinks (never removes capability root).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Remove-All")]
pub struct DirRemoveAll {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): creates a symlink inside writable `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Symlink")]
pub struct DirSymlink {
    pub dir: UserDataHandle,
    pub target: String,
    pub link_path: String,
}

/// Jailed directory capability (`Dir-Cap`): reads the raw symlink target inside `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Readlink")]
pub struct DirReadlink {
    pub dir: UserDataHandle,
    pub path: String,
}

/// Jailed directory capability (`Dir-Cap`): atomically renames `from` to `to` within the same writable `dir`.
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Dir-Rename")]
pub struct DirRename {
    pub dir: UserDataHandle,
    pub from: String,
    pub to: String,
}

/// Process argument vector capability (`effect Os-Args`; `() -> [String]`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Args")]
pub struct OsArgs(pub ());

/// Capability-gated bounded wall-clock sleep (`effect Clock-Sleep`; `Int -> ()` milliseconds).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Clock-Sleep")]
pub struct ClockSleep(pub i64);

/// Current process ID inspection capability (`effect Os-Pid`; `() -> Int`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Pid")]
pub struct OsPid(pub ());

/// Current working directory query capability (`effect Os-Cwd`; `() -> Result String String`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Cwd")]
pub struct OsCwd(pub ());

/// Executable `PATH` lookup capability (`effect Os-Which`; `String -> Option String`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Os-Which")]
pub struct OsWhich(pub String);

/// Interactive stdio-inheriting shell-free subprocess execution (`effect Exec-Interactive`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Exec-Interactive")]
pub struct ExecInteractive {
    pub argv: Vec<String>,
    pub cwd: Option<String>,
    pub env: Option<BTreeMap<String, String>>,
}

/// Standard error write effect (`effect Write-Err`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Write-Err")]
pub struct WriteErr(pub Data);

/// Flush stdout/stderr streams (`effect Flush`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Flush")]
pub struct Flush(pub ());

/// Read a single UTF-8 line from stdin (`effect Read-Line`; `() -> Option String`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-Line")]
pub struct ReadLine(pub ());

/// Read entire UTF-8 stdin up to configured byte limit (`effect Read-Stdin`; `() -> Result String String`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-Stdin")]
pub struct ReadStdin(pub ());

/// Read entire raw stdin bytes up to configured byte limit (`effect Read-Stdin-Bytes`; `() -> Result Bytes String`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Read-Stdin-Bytes")]
pub struct ReadStdinBytes(pub ());

/// Inspect whether `:stdin`, `:stdout`, or `:stderr` is attached to a TTY (`effect Is-Tty`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Is-Tty")]
pub struct IsTty(pub Data);

/// Clean process termination effect unwinding all active `defer` blocks LIFO (`effect Exit`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Exit")]
pub struct Exit(pub i64);

/// Terminal raw-mode enter effect (`effect Term-Enter-Raw`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Enter-Raw")]
pub struct TermEnterRaw(pub ());

/// Terminal raw-mode exit effect (`effect Term-Exit-Raw`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Exit-Raw")]
pub struct TermExitRaw(pub ());

/// Terminal alternate-screen enter effect (`effect Term-Enter-Alt`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Enter-Alt")]
pub struct TermEnterAlt(pub ());

/// Terminal alternate-screen exit effect (`effect Term-Exit-Alt`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Exit-Alt")]
pub struct TermExitAlt(pub ());

/// Hide terminal cursor (`effect Term-Hide-Cursor`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Hide-Cursor")]
pub struct TermHideCursor(pub ());

/// Show terminal cursor (`effect Term-Show-Cursor`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Show-Cursor")]
pub struct TermShowCursor(pub ());

/// Query terminal dimensions `(cols, rows)` (`effect Term-Size`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Size")]
pub struct TermSize(pub ());

/// Write raw ANSI frame buffer to terminal and flush (`effect Term-Write`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Write")]
pub struct TermWrite(pub String);

/// Read next terminal event with millisecond timeout (`effect Term-Read-Event`).
#[derive(Effect, Debug, Clone, PartialEq)]
#[effect(name = "Term-Read-Event")]
pub struct TermReadEvent(pub i64);

/// Decoded terminal keyboard input key matching `std.term.Term-Key`.
#[derive(Inject, Debug, Clone, PartialEq, Eq)]
pub enum TermKey {
    #[inject(name = "Key-Char")]
    Char(String),
    #[inject(name = "Key-Enter")]
    Enter,
    #[inject(name = "Key-Esc")]
    Esc,
    #[inject(name = "Key-Tab")]
    Tab,
    #[inject(name = "Key-Backtab")]
    Backtab,
    #[inject(name = "Key-Backspace")]
    Backspace,
    #[inject(name = "Key-Delete")]
    Delete,
    #[inject(name = "Key-Up")]
    Up,
    #[inject(name = "Key-Down")]
    Down,
    #[inject(name = "Key-Left")]
    Left,
    #[inject(name = "Key-Right")]
    Right,
    #[inject(name = "Key-Home")]
    Home,
    #[inject(name = "Key-End")]
    End,
    #[inject(name = "Key-Page-Up")]
    PageUp,
    #[inject(name = "Key-Page-Down")]
    PageDown,
    #[inject(name = "Key-Ctrl")]
    Ctrl(String),
    #[inject(name = "Key-Alt")]
    Alt(String),
    #[inject(name = "Key-F")]
    F(i64),
    #[inject(name = "Key-Unknown")]
    Unknown(String),
}

/// Decoded terminal event matching `std.term.Term-Event`.
#[derive(Inject, Debug, Clone, PartialEq, Eq)]
pub enum TermEvent {
    #[inject(name = "Ev-Key")]
    Key(TermKey),
    #[inject(name = "Ev-Resize")]
    Resize(i64, i64),
    #[inject(name = "Ev-Timeout")]
    Timeout,
    #[inject(name = "Ev-Eof")]
    Eof,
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

/// RAII guard killing and reaping a spawned child on early return or panic.
#[cfg(feature = "std")]
struct ChildGuard(Option<std::process::Child>);

#[cfg(feature = "std")]
impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

/// Runs `cmd` capturing `stdout` and `stderr` concurrently on detached threads
/// with strict `max_bytes` output bounds, optional wall-clock timeout, RAII
/// child cleanup, and bounded reader drain (preventing hangs when a killed
/// subprocess leaves a grandchild holding stdout/stderr open).
#[cfg(feature = "std")]
pub(crate) fn run_command_bounded_with_timeout(
    cmd: &mut std::process::Command,
    label: &str,
    max_bytes: usize,
    timeout: Option<std::time::Duration>,
) -> Result<String, String> {
    use std::io::Read;
    use std::process::Stdio;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc,
    };
    use std::time::{Duration, Instant};

    const DRAIN_GRACE: Duration = Duration::from_millis(200);

    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let child = cmd
        .spawn()
        .map_err(|err| format!("{} failed to spawn: {}", label, err))?;
    let mut guard = ChildGuard(Some(child));

    let stdout_pipe = guard.0.as_mut().unwrap().stdout.take();
    let stderr_pipe = guard.0.as_mut().unwrap().stderr.take();
    let limit = max_bytes as u64;
    let truncated_flag = Arc::new(AtomicBool::new(false));
    let mut timed_out = false;
    let mut exit_status = None;

    let (out_tx, out_rx) = mpsc::channel();
    let trunc_out = Arc::clone(&truncated_flag);
    std::thread::spawn(move || {
        let res = (|| -> Result<(Vec<u8>, bool), io::Error> {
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
        })();
        let _ = out_tx.send(res);
    });

    let (err_tx, err_rx) = mpsc::channel();
    let trunc_err = Arc::clone(&truncated_flag);
    std::thread::spawn(move || {
        let res = (|| -> Result<(Vec<u8>, bool), io::Error> {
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
        })();
        let _ = err_tx.send(res);
    });

    let deadline = timeout.map(|d| Instant::now() + d);
    loop {
        if truncated_flag.load(Ordering::Acquire) {
            if let Some(ref mut ch) = guard.0 {
                let _ = ch.kill();
                let _ = ch.wait();
            }
            guard.0 = None;
            break;
        }
        match guard.0.as_mut().unwrap().try_wait() {
            Ok(Some(status)) => {
                exit_status = Some(status);
                guard.0 = None;
                break;
            }
            Ok(None) => {
                if let Some(dl) = deadline {
                    let now = Instant::now();
                    if now >= dl {
                        timed_out = true;
                        if let Some(ref mut ch) = guard.0 {
                            let _ = ch.kill();
                            let _ = ch.wait();
                        }
                        guard.0 = None;
                        break;
                    }
                    let rem = dl.saturating_duration_since(now);
                    std::thread::sleep(rem.min(Duration::from_millis(5)));
                } else {
                    std::thread::sleep(Duration::from_millis(2));
                }
            }
            Err(err) => {
                drop(guard);
                return Err(format!("{} wait error: {}", label, err));
            }
        }
    }

    if timed_out {
        let _ = out_rx.recv_timeout(DRAIN_GRACE);
        let _ = err_rx.recv_timeout(DRAIN_GRACE);
        let ms = timeout.map(|d| d.as_millis()).unwrap_or(0);
        return Err(format!("{} timed out after {} ms", label, ms));
    }

    if truncated_flag.load(Ordering::Acquire) {
        let _ = out_rx.recv_timeout(DRAIN_GRACE);
        let _ = err_rx.recv_timeout(DRAIN_GRACE);
        return Err(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        ));
    }

    let (out_buf, out_trunc) = match out_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| format!("{} stdout read error: {}", label, e))?,
        Err(_) => (Vec::new(), false),
    };
    let (err_buf, err_trunc) = match err_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| format!("{} stderr read error: {}", label, e))?,
        Err(_) => (Vec::new(), false),
    };

    if out_trunc || err_trunc {
        return Err(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        ));
    }

    let status = exit_status.ok_or_else(|| format!("{} exited unexpectedly", label))?;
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
/// RAII child cleanup, bounded pipe-drain joins, and optional wall-clock
/// timeout. Non-zero exit codes are returned in `Ok(ProcOutput { ... })`.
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
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc,
    };
    use std::time::{Duration, Instant};

    const DRAIN_GRACE: Duration = Duration::from_millis(200);

    cmd.stdin(if stdin_bytes.is_empty() {
        Stdio::null()
    } else {
        Stdio::piped()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());

    let child = cmd
        .spawn()
        .map_err(|err| ProcError::SpawnFailed(format!("{} failed to spawn: {}", label, err)))?;
    let mut guard = ChildGuard(Some(child));

    let stdin_pipe = guard.0.as_mut().unwrap().stdin.take();
    let stdout_pipe = guard.0.as_mut().unwrap().stdout.take();
    let stderr_pipe = guard.0.as_mut().unwrap().stderr.take();
    let limit = max_bytes as u64;
    let truncated_flag = Arc::new(AtomicBool::new(false));
    let mut timed_out = false;
    let mut exit_status = None;

    let stdin_owned = stdin_bytes.to_vec();
    let (in_tx, in_rx) = mpsc::channel();
    std::thread::spawn(move || {
        let res = (|| -> Result<(), io::Error> {
            if let Some(mut p) = stdin_pipe {
                match p.write_all(&stdin_owned) {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::BrokenPipe => {}
                    Err(e) => return Err(e),
                }
                let _ = p.flush();
                drop(p);
            }
            Ok(())
        })();
        let _ = in_tx.send(res);
    });

    let (out_tx, out_rx) = mpsc::channel();
    let trunc_out = Arc::clone(&truncated_flag);
    std::thread::spawn(move || {
        let res = (|| -> Result<(Vec<u8>, bool), io::Error> {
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
        })();
        let _ = out_tx.send(res);
    });

    let (err_tx, err_rx) = mpsc::channel();
    let trunc_err = Arc::clone(&truncated_flag);
    std::thread::spawn(move || {
        let res = (|| -> Result<(Vec<u8>, bool), io::Error> {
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
        })();
        let _ = err_tx.send(res);
    });

    let deadline = timeout.map(|d| Instant::now() + d);
    loop {
        if truncated_flag.load(Ordering::Acquire) {
            if let Some(ref mut ch) = guard.0 {
                let _ = ch.kill();
                let _ = ch.wait();
            }
            guard.0 = None;
            break;
        }
        match guard.0.as_mut().unwrap().try_wait() {
            Ok(Some(status)) => {
                exit_status = Some(status);
                guard.0 = None;
                break;
            }
            Ok(None) => {
                if let Some(dl) = deadline {
                    let now = Instant::now();
                    if now >= dl {
                        timed_out = true;
                        if let Some(ref mut ch) = guard.0 {
                            let _ = ch.kill();
                            let _ = ch.wait();
                        }
                        guard.0 = None;
                        break;
                    }
                    let rem = dl.saturating_duration_since(now);
                    std::thread::sleep(rem.min(Duration::from_millis(5)));
                } else {
                    std::thread::sleep(Duration::from_millis(2));
                }
            }
            Err(err) => {
                drop(guard);
                return Err(ProcError::IoError(format!("{} wait error: {}", label, err)));
            }
        }
    }

    if timed_out {
        let _ = in_rx.recv_timeout(DRAIN_GRACE);
        let _ = out_rx.recv_timeout(DRAIN_GRACE);
        let _ = err_rx.recv_timeout(DRAIN_GRACE);
        let ms = timeout.map(|d| d.as_millis()).unwrap_or(0);
        return Err(ProcError::Timeout(format!(
            "{} timed out after {} ms",
            label, ms
        )));
    }

    if truncated_flag.load(Ordering::Acquire) {
        let _ = in_rx.recv_timeout(DRAIN_GRACE);
        let _ = out_rx.recv_timeout(DRAIN_GRACE);
        let _ = err_rx.recv_timeout(DRAIN_GRACE);
        return Err(ProcError::OutputLimit(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        )));
    }

    if let Ok(in_res) = in_rx.recv_timeout(Duration::from_secs(2)) {
        in_res.map_err(|e| ProcError::IoError(format!("{} stdin write error: {}", label, e)))?;
    }
    let (out_buf, out_trunc) = match out_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| ProcError::IoError(format!("{} stdout read error: {}", label, e)))?,
        Err(_) => (Vec::new(), false),
    };
    let (err_buf, err_trunc) = match err_rx.recv_timeout(Duration::from_secs(2)) {
        Ok(r) => r.map_err(|e| ProcError::IoError(format!("{} stderr read error: {}", label, e)))?,
        Err(_) => (Vec::new(), false),
    };

    if out_trunc || err_trunc {
        return Err(ProcError::OutputLimit(format!(
            "{} output exceeded maximum limit of {} bytes",
            label, max_bytes
        )));
    }

    let status =
        exit_status.ok_or_else(|| ProcError::IoError(format!("{} exited unexpectedly", label)))?;
    let exit_code = status.code().unwrap_or(-1) as i64;
    Ok(ProcOutput {
        stdout: Bytes(out_buf),
        stderr: Bytes(err_buf),
        exit_code,
    })
}

/// Handles authenticated built-in `Exec-Shell` (via `/bin/sh -c`), `Exec`
/// (direct argv, zero shell), and `Exec-Proc` (backtick / structured shell-free
/// subprocesses) when a `std` host or CLI session explicitly grants subprocess
/// capability.
///
/// Security notes:
/// - All handlers require authenticated reserved built-in [`EffectId`]s
///   (`EXEC_SHELL_EFFECT_ID`, `EXEC_EFFECT_ID`, `EXEC_PROC_EFFECT_ID`).
/// - Child environments are cleared (`env_clear`), NUL bytes and symlinked
///   `cwd` values are rejected, forbidden env keys (`is_forbidden_exec_env_key`)
///   are denied, and a default 30-second timeout applies.
/// - Because this crate enforces `#![forbid(unsafe_code)]`, `Child::kill()`
///   terminates only the direct child PID; detached grandchild processes holding
///   inherited stdio descriptors are not killed across process groups.
#[cfg(feature = "std")]
pub fn handle_shell(effect: &mut RaisedEffect) -> Option<Result<Data, String>> {
    use crate::common::effect as eff_ids;
    use crate::common::Inject as _;
    use std::{fs, path::Path, process::Command, time::Duration};

    const DEFAULT_SHELL_TIMEOUT: Duration = Duration::from_secs(30);
    const MAX_GUEST_TIMEOUT_MS: u64 = 600_000;

    if let Some(ExecShell(cmd)) = effect.matches_builtin::<ExecShell>(eff_ids::EXEC_SHELL_EFFECT_ID)
    {
        if cmd.bytes().any(|b| b == 0) {
            return Some(Err("Exec-Shell command contains NUL byte".to_string()));
        }
        let mut c = Command::new("/bin/sh");
        c.arg("-c").arg(&cmd);
        c.env_clear();
        if let Some(path) = std::env::var_os("PATH") {
            c.env("PATH", path);
        }
        return Some(
            run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec-Shell `{}`", cmd),
                MAX_EXEC_OUTPUT_BYTES,
                Some(DEFAULT_SHELL_TIMEOUT),
            )
            .map(Data::string),
        );
    }

    if let Some(Exec(argv)) = effect.matches_builtin::<Exec>(eff_ids::EXEC_EFFECT_ID) {
        let Some((prog, args)) = argv.split_first() else {
            return Some(Err(
                "Exec expects a non-empty argv list `[program, ...]`".to_string(),
            ));
        };
        if argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
            return Some(Err("Exec argv contains NUL byte".to_string()));
        }
        let mut c = Command::new(prog);
        c.args(args);
        c.env_clear();
        return Some(
            run_command_bounded_with_timeout(
                &mut c,
                &format!("Exec `{}`", prog),
                MAX_EXEC_OUTPUT_BYTES,
                Some(DEFAULT_SHELL_TIMEOUT),
            )
            .map(Data::string),
        );
    }

    if let Some(req) = effect.matches_builtin::<ExecProc>(eff_ids::EXEC_PROC_EFFECT_ID) {
        let res = (|| -> Result<ProcOutput, ProcError> {
            let Some((prog, args)) = req.argv.split_first() else {
                return Err(ProcError::Denied(
                    "Exec-Proc expects a non-empty argv list `[program, ...]`".to_string(),
                ));
            };
            if prog.is_empty() || req.argv.iter().any(|a| a.bytes().any(|b| b == 0)) {
                return Err(ProcError::Denied(
                    "Exec-Proc argv cannot be empty or contain NUL bytes".to_string(),
                ));
            }
            let mut c = Command::new(prog);
            c.args(args);
            if let Some(ref cwd) = req.cwd {
                if cwd.bytes().any(|b| b == 0) {
                    return Err(ProcError::Denied(
                        "Exec-Proc cwd contains NUL byte".to_string(),
                    ));
                }
                let cwd_path = Path::new(cwd);
                let lmeta = fs::symlink_metadata(cwd_path).map_err(|err| {
                    ProcError::SpawnFailed(format!("Exec-Proc cwd '{}' unavailable: {}", cwd, err))
                })?;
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
                c.current_dir(canon_cwd);
            }
            c.env_clear();
            if let Some(ref env_map) = req.env {
                for (k, v) in env_map {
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
                    if crate::host::is_forbidden_exec_env_key(k) {
                        return Err(ProcError::Denied(format!(
                            "Exec-Proc env key '{}' is forbidden by security policy",
                            k
                        )));
                    }
                    c.env(k, v);
                }
            }
            let effective_timeout = match req.timeout_ms {
                Some(ms) if ms <= 0 => {
                    return Err(ProcError::Denied(
                        "Exec-Proc timeout-ms must be positive".to_string(),
                    ));
                }
                Some(ms) => Some(
                    Duration::from_millis((ms as u64).min(MAX_GUEST_TIMEOUT_MS))
                        .min(DEFAULT_SHELL_TIMEOUT),
                ),
                None => Some(DEFAULT_SHELL_TIMEOUT),
            };
            run_proc_bounded_with_timeout(
                &mut c,
                &format!("Exec-Proc `{}`", prog),
                &req.stdin.0,
                MAX_EXEC_OUTPUT_BYTES,
                effective_timeout,
            )
        })();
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
